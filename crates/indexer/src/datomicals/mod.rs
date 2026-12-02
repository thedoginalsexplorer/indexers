//! Datomicals: the Atomicals protocol ported to Dogecoin (github.com/jonheaven/datomicals, spec
//! v1.0). Objects are minted with a P2SH commit/reveal, sit on ordinary outputs and move when
//! those outputs are spent: NFTs, DARC-20 tokens (`ft`, `dft`/`dmt`, perpetual bitwork), realms,
//! subrealms, containers and their items, `mod` state, events and seals.
//!
//! A background task follows the main index block by block from the mainnet activation height
//! (6,479,550) in the order of spec §18: the commit index of recent P2SH outputs (§4.3), the input-0
//! envelope with its continuations (§4.4), mints and names (§9, §10), state ops (§12), transfers
//! (§11), `0xD3` payments (§10.5) and the block fingerprint (§13). Everything a block changes is
//! written in one batch with its undo record and the next height, so a crash never leaves half a
//! block and a reorg puts back exactly what the block changed. The rules live in `rules.rs` (a port
//! of the reference `datomicals.py`) and `cbor.rs` (the §5.1 profile); this file is the port of the
//! reference ledger (`ledger.py`) plus the indexes the explorer reads.

pub mod cbor;
pub mod rules;

#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, HashMap, VecDeque};
use std::time::{Duration, Instant};

use anyhow::{Context, Result};
use dogeord_core::Config;
use serde::{Deserialize, Serialize};
use serde_json::{Value as Json, json};
use tokio::time::sleep;
use tracing::{info, warn};

use crate::insc_index as ii;
use crate::store::{self, Batch, Tree};
use crate::{RpcBlock, indexer_rpc_client};
use cbor::Value;
use rules::{CommitKey, Held, Id36, TxOut, compact_id, parse_compact_id};

/// Mainnet activation (spec §2).
pub const ACTIVATION: u64 = rules::ACTIVATION_HEIGHT;
const STATE_KEY: &[u8] = b"datom_state_v1";
/// The rules this index was built with. Raising it clears the Datomicals trees and replays from
/// activation.
const RULES: u64 = 2; // 2: spec 1.0 (jonheaven/datomicals d6362cb)
const RULES_KEY: &[u8] = b"datom_rules";
/// Undo records and block hashes kept for reorgs.
const KEEP: u64 = 200;
/// P2SH outputs kept in the commit index. Rule 5 of §4.3 only needs 1000 blocks; the margin keeps
/// the rows a reorg of up to `KEEP` blocks replays against.
const COMMIT_KEEP: u64 = rules::GENERAL_REVEAL_WINDOW + KEEP + 100;

// ---------------------------------------------------------------------------
// Blocks as the ledger reads them

#[derive(Debug, Clone)]
pub struct DIn {
  /// Spent outpoint (display txid, vout); none for a coinbase input.
  pub prev: Option<(String, u32)>,
  pub script_sig: Vec<u8>,
}

#[derive(Debug, Clone)]
pub struct DOut {
  pub value: u64,
  pub script: Vec<u8>,
  pub address: Option<String>,
}

#[derive(Debug, Clone)]
pub struct DTx {
  pub txid: String,
  pub inputs: Vec<DIn>,
  pub outputs: Vec<DOut>,
}

#[derive(Debug, Clone)]
pub struct DBlock {
  pub height: u64,
  pub hash: String,
  pub time: u64,
  pub txs: Vec<DTx>,
}

fn dblock(height: u64, b: &RpcBlock) -> Result<DBlock> {
  let mut txs = Vec::with_capacity(b.tx.len());
  for tx in &b.tx {
    let inputs = tx
      .vin
      .iter()
      .map(|v| DIn {
        prev: v.txid.clone().zip(v.vout),
        script_sig: v.script_sig.as_ref().and_then(|s| hex::decode(&s.hex).ok()).unwrap_or_default(),
      })
      .collect();
    let mut outputs = Vec::with_capacity(tx.vout.len());
    for o in &tx.vout {
      outputs.push(DOut {
        value: crate::to_satoshis(o.value)?,
        script: hex::decode(o.script_pub_key.hex.as_deref().unwrap_or("")).unwrap_or_default(),
        address: crate::vout_address(o),
      });
    }
    txs.push(DTx { txid: tx.txid.clone(), inputs, outputs });
  }
  Ok(DBlock { height, hash: b.hash.clone(), time: b.time.unwrap_or(0), txs })
}

// ---------------------------------------------------------------------------
// Stored records

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Sealed {
  pub height: u64,
  pub txid: String,
}

/// A `dft` deploy's parameters (§9.4, §8.4).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Dft {
  pub mint_amount: u64,
  pub mint_height: u64,
  pub max_mints: u64,
  pub mint_bitworkc: Option<String>,
  pub mint_bitworkr: Option<String>,
  /// "fixed" or "perpetual".
  pub mode: String,
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub bv: Option<String>,
  #[serde(default)]
  pub bci: u64,
  #[serde(default)]
  pub bri: u64,
  #[serde(default)]
  pub bcs: u64,
  #[serde(default)]
  pub brs: u64,
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub maxg: Option<u64>,
  /// None when unbounded (perpetual without `maxg`).
  pub max_supply: Option<String>,
}

/// An atomical (§6, §9).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AtomRec {
  pub id: String,
  pub number: u64,
  /// "NFT" or "FT".
  #[serde(rename = "type")]
  pub kind: String,
  /// realm, subrealm, container, dmitem, decentralized, direct, or none.
  pub subtype: Option<String>,
  /// The minting op: nft, ft or dft.
  pub op: String,
  pub name: Option<String>,
  /// For a subrealm or container item: the parent's compact id.
  pub parent: Option<String>,
  pub commit_txid: String,
  pub commit_vout: u32,
  pub commit_height: u64,
  pub commit_tx_index: u32,
  pub reveal_txid: String,
  pub reveal_height: u64,
  pub reveal_tx_index: u32,
  pub time: u64,
  pub immutable: bool,
  pub sealed: Option<Sealed>,
  pub bitworkc: Option<String>,
  pub bitworkr: Option<String>,
  pub dft: Option<Dft>,
  /// Units a direct `ft` minted (all on output 0).
  pub supply: Option<String>,
  pub payload_len: usize,
  /// Where output 0 paid at the mint.
  pub minter: Option<String>,
  /// A subname's claim: "parent", "bitwork" or "payment".
  #[serde(default, skip_serializing_if = "Option::is_none")]
  pub claim: Option<String>,
}

impl AtomRec {
  fn nft(&self) -> bool {
    self.kind == "NFT"
  }
}

/// A rule of a realm's `subrealms` or a container's `dmint` (§10.6), validated.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Rule {
  pub p: String,
  /// Required outputs: script hex, koinu or units, and the token (compact id) when units.
  pub o: Vec<(String, String, Option<String>)>,
  pub bitworkc: Option<String>,
  pub bitworkr: Option<String>,
}

/// A subrealm or container item candidate (§10.4).
#[derive(Debug, Clone, Serialize, Deserialize)]
struct SubCand {
  id: String,
  /// "parent" or "bitwork" when the claim counts as paid already; none when it needs a payment.
  init: Option<String>,
  rule: Option<Rule>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Payment {
  pub height: u64,
  pub txid: String,
}

/// Atomicals on one output.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
struct UtxoRec {
  value: u64,
  script: String,
  address: Option<String>,
  /// (compact id, nft, units)
  atoms: Vec<(String, bool, String)>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct MintResult {
  pub ok: bool,
  pub op: String,
  pub id: Option<String>,
  pub number: Option<u64>,
  pub units: Option<String>,
  /// For a `dmt`: the mint's place among the token's mints (0 = first).
  pub mint_index: Option<u64>,
  pub reason: Option<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct Moved {
  /// Input index (for what came in) or output index (for what went out).
  pub n: u32,
  pub id: String,
  pub units: String,
  pub address: Option<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct Units {
  pub id: String,
  pub units: String,
}

/// Everything the index did with one transaction (§14 `/tx/:txid`).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct TxRecord {
  pub txid: String,
  pub height: u64,
  pub tx_index: u32,
  pub time: u64,
  /// The recognised input-0 op (envelope and payload valid).
  pub op: Option<String>,
  /// A recognised envelope whose payload broke §5.
  pub payload_error: Option<String>,
  /// The commit outpoint and its height.
  pub commit: Option<String>,
  pub commit_height: Option<u64>,
  pub continuations: u32,
  pub payload_len: u32,
  pub mint: Option<MintResult>,
  pub inputs: Vec<Moved>,
  pub outputs: Vec<Moved>,
  pub burned: Vec<Units>,
  pub sealed: Vec<String>,
  /// NFTs this `mod` updated.
  pub updated: Vec<String>,
  /// Atomicals this `evt` logged an event on.
  pub events: Vec<String>,
  /// The id a `dat` stored data under.
  pub dat: Option<String>,
  /// Candidates this transaction paid for (§10.5).
  pub payments: Vec<String>,
  /// Whether it went into the block fingerprint (§13).
  pub fingerprinted: bool,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
struct State {
  next_height: u64,
  hashes: VecDeque<(u64, String)>,
}

// ---------------------------------------------------------------------------
// Trees and keys

const T_ATOM: u8 = 0;
const T_DATA: u8 = 1;
const T_UTXO: u8 = 2;
const T_TX: u8 = 3;
const T_IDX: u8 = 4;
const TREE_NAMES: [&str; 5] = ["datom_atom", "datom_data", "datom_utxo", "datom_tx", "datom_idx"];

struct Trees {
  meta: Tree,
  t: Vec<Tree>,
  undo: Tree,
  /// §4.3 commit index: outpoint (internal txid ‖ LE vout) -> height ‖ tx index ‖ hash160.
  commit: Tree,
  /// height ‖ outpoint, to drop old rows and to undo a block's rows.
  commit_h: Tree,
}

impl Trees {
  fn open(db: &store::Db) -> Result<Self> {
    Ok(Self {
      meta: db.open_tree("meta")?,
      t: TREE_NAMES.iter().map(|n| db.open_tree(n)).collect::<Result<_>>()?,
      undo: db.open_tree("datom_undo")?,
      commit: db.open_tree("datom_commit")?,
      commit_h: db.open_tree("datom_commit_h")?,
    })
  }
}

fn be8(n: u64) -> [u8; 8] {
  n.to_be_bytes()
}

fn hk(h: u64, ti: u32) -> [u8; 12] {
  ii::seq_key(h, ti)
}

fn cat(parts: &[&[u8]]) -> Vec<u8> {
  parts.concat()
}

const K_NEXT: &[u8] = b"N";
fn k_num(n: u64) -> Vec<u8> {
  cat(&[b"#", &be8(n)])
}
/// Name kinds: ticker, realm, container; subname kinds: subrealm, dmitem.
fn kind_byte(kind: &str) -> u8 {
  match kind {
    "ticker" => b't',
    "realm" => b'r',
    "container" => b'c',
    "subrealm" => b'p',
    _ => b'd',
  }
}
fn k_name_prefix(kind: &str, name: &str) -> Vec<u8> {
  cat(&[b"n", &[kind_byte(kind)], name.as_bytes(), &[0]])
}
fn commit_key_bytes(k: CommitKey) -> Vec<u8> {
  cat(&[&be8(k.0), &k.1.to_be_bytes(), &k.2.to_be_bytes()])
}
fn commit_key_of(b: &[u8]) -> CommitKey {
  let n = b.len();
  (
    u64::from_be_bytes(b[n - 16..n - 8].try_into().unwrap()),
    u32::from_be_bytes(b[n - 8..n - 4].try_into().unwrap()),
    u32::from_be_bytes(b[n - 4..].try_into().unwrap()),
  )
}
fn k_sub_prefix(kind: &str, parent: &Id36, name: &str) -> Vec<u8> {
  cat(&[b"s", &[kind_byte(kind)], parent, name.as_bytes(), &[0]])
}
fn k_pay(id: &Id36) -> Vec<u8> {
  cat(&[b"p", id])
}
fn k_count(id: &Id36) -> Vec<u8> {
  cat(&[b"c", id])
}
fn k_loc(id: &Id36, outpoint: &str) -> Vec<u8> {
  cat(&[b"l", id, outpoint.as_bytes()])
}
fn k_holder(id: &Id36, who: &str) -> Vec<u8> {
  cat(&[b"H", id, who.as_bytes()])
}
fn k_holders(id: &Id36) -> Vec<u8> {
  cat(&[b"h", id])
}
fn k_circ(id: &Id36) -> Vec<u8> {
  cat(&[b"u", id])
}
fn k_addr_out(who: &str, outpoint: &str) -> Vec<u8> {
  cat(&[b"o", who.as_bytes(), &[0], outpoint.as_bytes()])
}
fn k_act(h: u64, ti: u32) -> Vec<u8> {
  cat(&[b"t", &hk(h, ti)])
}
fn k_atom_act(id: &Id36, h: u64, ti: u32) -> Vec<u8> {
  cat(&[b"k", id, &hk(h, ti)])
}
fn k_addr_act(who: &str, h: u64, ti: u32) -> Vec<u8> {
  cat(&[b"w", who.as_bytes(), &[0], &hk(h, ti)])
}
fn k_fp(h: u64) -> Vec<u8> {
  cat(&[b"f", &be8(h)])
}
fn k_dat(id: &Id36) -> Vec<u8> {
  cat(&[b"D", id])
}
fn d_payload(id: &Id36) -> Vec<u8> {
  cat(&[b"a", id])
}
fn d_dat(id: &Id36) -> Vec<u8> {
  cat(&[b"d", id])
}
fn d_mod(id: &Id36, h: u64, ti: u32) -> Vec<u8> {
  cat(&[b"m", id, &hk(h, ti)])
}
fn d_evt(id: &Id36, h: u64, ti: u32) -> Vec<u8> {
  cat(&[b"e", id, &hk(h, ti)])
}

fn outpoint_str(txid: &str, vout: u32) -> String {
  format!("{txid}:{vout}")
}

/// Who holds an output: its address, or `script:<hex>` for a script with none.
fn holder_label(address: &Option<String>, script: &[u8]) -> String {
  address.clone().unwrap_or_else(|| format!("script:{}", hex::encode(script)))
}

fn u128_of(b: &[u8]) -> u128 {
  b.get(..16).map(|x| u128::from_be_bytes(x.try_into().unwrap())).unwrap_or(0)
}

fn u64_of(b: &[u8]) -> u64 {
  b.get(..8).map(|x| u64::from_be_bytes(x.try_into().unwrap())).unwrap_or(0)
}

fn id_of(s: &str) -> Result<Id36> {
  parse_compact_id(s).with_context(|| format!("stored id {s} is not a compact id"))
}

// ---------------------------------------------------------------------------
// Reads over committed state, or over a block in progress

trait Kv {
  fn get(&self, tree: u8, key: &[u8]) -> Result<Option<Vec<u8>>>;
  /// Every row under `prefix`, in key order.
  fn scan(&self, tree: u8, prefix: &[u8]) -> Result<Vec<(Vec<u8>, Vec<u8>)>>;
}

impl Kv for Trees {
  fn get(&self, tree: u8, key: &[u8]) -> Result<Option<Vec<u8>>> {
    Ok(self.t[tree as usize].get(key)?.map(|v| v.to_vec()))
  }
  fn scan(&self, tree: u8, prefix: &[u8]) -> Result<Vec<(Vec<u8>, Vec<u8>)>> {
    let mut out = Vec::new();
    self.t[tree as usize].for_each_prefix(prefix, |k, v| {
      out.push((k.to_vec(), v.to_vec()));
      Ok(true)
    })?;
    Ok(out)
  }
}

/// Every write of one block. Reads see the block's own writes; the value from before the block is
/// read when the block commits, for its undo record.
struct Writes<'a> {
  t: &'a Trees,
  pending: BTreeMap<(u8, Vec<u8>), Option<Vec<u8>>>,
}

impl Kv for Writes<'_> {
  fn get(&self, tree: u8, key: &[u8]) -> Result<Option<Vec<u8>>> {
    match self.pending.get(&(tree, key.to_vec())) {
      Some(v) => Ok(v.clone()),
      None => self.t.get(tree, key),
    }
  }
  fn scan(&self, tree: u8, prefix: &[u8]) -> Result<Vec<(Vec<u8>, Vec<u8>)>> {
    let mut m: BTreeMap<Vec<u8>, Vec<u8>> = self.t.scan(tree, prefix)?.into_iter().collect();
    for ((tr, k), v) in self.pending.range((tree, prefix.to_vec())..) {
      if *tr != tree || !k.starts_with(prefix) {
        break;
      }
      match v {
        Some(v) => m.insert(k.clone(), v.clone()),
        None => m.remove(k),
      };
    }
    Ok(m.into_iter().collect())
  }
}

impl<'a> Writes<'a> {
  fn new(t: &'a Trees) -> Self {
    Self { t, pending: BTreeMap::new() }
  }
  fn put(&mut self, tree: u8, key: Vec<u8>, val: Option<Vec<u8>>) {
    self.pending.insert((tree, key), val);
  }
  fn put_json<T: Serialize>(&mut self, tree: u8, key: Vec<u8>, v: &T) -> Result<()> {
    self.put(tree, key, Some(serde_json::to_vec(v)?));
    Ok(())
  }
}

fn get_json<T: for<'de> Deserialize<'de>>(kv: &dyn Kv, tree: u8, key: &[u8]) -> Result<Option<T>> {
  match kv.get(tree, key)? {
    Some(raw) => Ok(Some(serde_json::from_slice(&raw).context("decode datomicals record")?)),
    None => Ok(None),
  }
}

fn atom_get(kv: &dyn Kv, id: &Id36) -> Result<Option<AtomRec>> {
  get_json(kv, T_ATOM, id)
}

fn payload_of(kv: &dyn Kv, id: &Id36) -> Result<Option<Value>> {
  match kv.get(T_DATA, &d_payload(id))? {
    Some(raw) => Ok(rules::decode_payload(&raw).ok()),
    None => Ok(None),
  }
}

/// An NFT's starting state: its payload minus `args` (§9.2).
fn init_of(payload: &Value) -> Value {
  match payload {
    Value::Map(m) => Value::Map(m.iter().filter(|(k, _)| k != "args").cloned().collect()),
    _ => Value::Map(Vec::new()),
  }
}

/// `mod` updates of one atomical in chain order: (height, tx index, payload).
fn mods_of(kv: &dyn Kv, id: &Id36) -> Result<Vec<(u64, u32, Value)>> {
  let mut out = Vec::new();
  for (k, v) in kv.scan(T_DATA, &cat(&[b"m", id]))? {
    let hk = &k[37..];
    let h = u64_of(hk);
    let ti = u32::from_be_bytes(hk[8..12].try_into().unwrap());
    if let Ok(p) = rules::decode_payload(&v) {
      out.push((h, ti, p));
    }
  }
  Ok(out)
}

/// The folded state of `id` after block `height`: init (if revealed by then), then every update up
/// to that block (§12.1).
fn state_at(kv: &dyn Kv, id: &Id36, height: u64) -> Result<Value> {
  let Some(rec) = atom_get(kv, id)? else { return Ok(Value::Map(Vec::new())) };
  let mut ups = Vec::new();
  if rec.reveal_height <= height
    && let Some(p) = payload_of(kv, id)?
  {
    ups.push(init_of(&p));
  }
  ups.extend(mods_of(kv, id)?.into_iter().filter(|(h, _, _)| *h <= height).map(|(_, _, p)| p));
  Ok(rules::fold_state(ups.iter()))
}

fn name_cands(kv: &dyn Kv, kind: &str, name: &str) -> Result<Vec<(CommitKey, Id36)>> {
  kv.scan(T_IDX, &k_name_prefix(kind, name))?
    .into_iter()
    .map(|(k, v)| Ok((commit_key_of(&k), v.as_slice().try_into().context("name candidate id")?)))
    .collect()
}

fn sub_cands(kv: &dyn Kv, kind: &str, parent: &Id36, name: &str) -> Result<Vec<(CommitKey, SubCand)>> {
  kv.scan(T_IDX, &k_sub_prefix(kind, parent, name))?
    .into_iter()
    .map(|(k, v)| Ok((commit_key_of(&k), serde_json::from_slice(&v)?)))
    .collect()
}

fn payment_of(kv: &dyn Kv, id: &Id36) -> Result<Option<Payment>> {
  get_json(kv, T_IDX, &k_pay(id))
}

fn subname_status(kv: &dyn Kv, kind: &str, parent: &Id36, name: &str, height: u64) -> Result<Option<(&'static str, Id36)>> {
  let mut c = Vec::new();
  for (key, cand) in sub_cands(kv, kind, parent, name)? {
    let id = id_of(&cand.id)?;
    let paid = cand.init.is_some() || payment_of(kv, &id)?.is_some_and(|p| p.height <= height);
    c.push((key, id, paid));
  }
  Ok(rules::subname_status(&c, height))
}

fn mint_count(kv: &dyn Kv, id: &Id36) -> Result<u64> {
  Ok(kv.get(T_IDX, &k_count(id))?.map(|v| u64_of(&v)).unwrap_or(0))
}

// ---------------------------------------------------------------------------
// Rules objects (§10.6, §10.7)

fn hex_lower(s: &str) -> bool {
  s.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
}

/// The rule list of a valid rules object, or None (then the parent has no rules).
fn valid_rules(obj: Option<&Value>) -> Option<Vec<Rule>> {
  let obj = obj?;
  if !obj.is_map() {
    return None;
  }
  let Some(Value::Array(rules)) = obj.get("rules") else { return None };
  if !(1..=100).contains(&rules.len()) {
    return None;
  }
  let mut out = Vec::with_capacity(rules.len());
  for r in rules {
    if !r.is_map() {
      return None;
    }
    let p = r.get("p")?.text()?;
    if !rules::valid_rule_pattern(p) {
      return None;
    }
    let mut bw = [None, None];
    for (n, bk) in ["bitworkc", "bitworkr"].iter().enumerate() {
      match r.get(bk) {
        None | Some(Value::Null) => {}
        Some(Value::Text(s)) if s == "any" || rules::parse_bitwork(s).is_some() => bw[n] = Some(s.clone()),
        Some(_) => return None,
      }
    }
    let mut o = Vec::new();
    match r.get("o") {
      None | Some(Value::Null) => {}
      Some(Value::Map(m)) if !m.is_empty() => {
        for (script_hex, req) in m {
          if script_hex.is_empty() || script_hex.len() % 2 != 0 || !hex_lower(script_hex) || !req.is_map() {
            return None;
          }
          let v = req.get("v")?.int()?;
          if v < 0 {
            return None;
          }
          let id = match req.get("id") {
            None | Some(Value::Null) => None,
            Some(x) => {
              let s = x.text()?;
              parse_compact_id(s)?;
              Some(s.to_string())
            }
          };
          o.push((script_hex.clone(), v.to_string(), id));
        }
      }
      Some(_) => return None,
    }
    let [bitworkc, bitworkr] = bw;
    out.push(Rule { p: p.to_string(), o, bitworkc, bitworkr });
  }
  Some(out)
}

struct Dmint {
  mint_height: i128,
  merkle: String,
  immutable: bool,
}

fn valid_dmint(obj: Option<&Value>) -> Option<Dmint> {
  let obj = obj?;
  if obj.get("v")?.text()? != "1" {
    return None;
  }
  let mint_height = obj.get("mint_height")?.int()?;
  if mint_height < 0 {
    return None;
  }
  let merkle = obj.get("merkle")?.text()?;
  if merkle.len() != 64 || !hex_lower(merkle) {
    return None;
  }
  let immutable = match obj.get("immutable") {
    None => false,
    Some(Value::Bool(b)) => *b,
    Some(_) => return None,
  };
  valid_rules(Some(obj))?;
  Some(Dmint { mint_height, merkle: merkle.to_string(), immutable })
}

// ---------------------------------------------------------------------------
// One block (§18)

/// The input-0 envelope with its continuations (§4.3, §4.4).
struct Env {
  op: String,
  payload: Vec<u8>,
  commit_txid: String,
  commit_vout: u32,
  commit_height: u64,
  commit_tx_index: u32,
  continuations: u32,
}

/// A successful mint's placement on output 0.
struct Minted {
  id: Id36,
  units: u128,
}

struct Blk<'a> {
  w: Writes<'a>,
  height: u64,
  time: u64,
  activation: u64,
  /// P2SH outputs of this block (§4.3), before any of its transactions are read.
  commits_here: HashMap<[u8; 36], (u64, u32, [u8; 20])>,
}

fn is_p2sh(s: &[u8]) -> bool {
  s.len() == 23 && s[0] == 0xa9 && s[1] == 20 && s[22] == 0x87
}

fn outpoint36(txid_display: &str, vout: u32) -> Option<[u8; 36]> {
  Some(rules::id36(&rules::internal_of(txid_display)?, vout))
}

fn opt<'v>(args: &'v Value, k: &str) -> Option<&'v Value> {
  args.get(k).filter(|v| !v.falsy())
}

const REQUEST_KEYS: [&str; 5] = ["request_realm", "request_subrealm", "request_container", "request_ticker", "request_dmitem"];

impl<'a> Blk<'a> {
  fn commit_lookup(&self, txid: &str, vout: u32) -> Result<Option<(u64, u32, [u8; 20])>> {
    let Some(op) = outpoint36(txid, vout) else { return Ok(None) };
    if let Some(c) = self.commits_here.get(&op) {
      return Ok(Some(*c));
    }
    Ok(self.w.t.commit.get(op)?.and_then(|v| {
      let v = v.to_vec();
      (v.len() == 32).then(|| (u64_of(&v), u32::from_be_bytes(v[8..12].try_into().unwrap()), v[12..32].try_into().unwrap()))
    }))
  }

  fn read_envelope(&self, tx: &DTx) -> Result<Option<Env>> {
    let Some(in0) = tx.inputs.first() else { return Ok(None) };
    let Some(e0) = rules::parse_envelope(&in0.script_sig) else { return Ok(None) };
    if e0.op == rules::OP_CONTINUATION {
      return Ok(None);
    }
    let Some((ptxid, pvout)) = in0.prev.clone() else { return Ok(None) };
    let Some(c) = self.commit_lookup(&ptxid, pvout)? else { return Ok(None) };
    if c.2 != rules::hash160(&e0.redeem) || c.0 < self.activation || self.height.saturating_sub(c.0) > rules::GENERAL_REVEAL_WINDOW {
      return Ok(None);
    }
    let mut payload: Vec<u8> = e0.chunks.concat();
    let mut continuations = 0;
    for inp in tx.inputs.iter().skip(1).take(rules::MAX_CONTINUATIONS) {
      let Some(ej) = rules::parse_envelope(&inp.script_sig) else { break };
      if ej.op != rules::OP_CONTINUATION {
        break;
      }
      let Some((jt, jv)) = inp.prev.clone() else { break };
      if jt != ptxid {
        break;
      }
      match self.commit_lookup(&jt, jv)? {
        Some(cj) if cj.2 == rules::hash160(&ej.redeem) => {}
        _ => break,
      }
      payload.extend(ej.chunks.concat());
      continuations += 1;
    }
    Ok(Some(Env {
      op: e0.op,
      payload,
      commit_txid: ptxid,
      commit_vout: pvout,
      commit_height: c.0,
      commit_tx_index: c.1,
      continuations,
    }))
  }

  fn next_number(&mut self) -> Result<u64> {
    let n = self.w.get(T_IDX, K_NEXT)?.map(|v| u64_of(&v)).unwrap_or(0);
    self.w.put(T_IDX, K_NEXT.to_vec(), Some(be8(n + 1).to_vec()));
    Ok(n)
  }

  fn holder_add(&mut self, id: &Id36, who: &str, units: i128, outputs: i64) -> Result<()> {
    let key = k_holder(id, who);
    let (old_u, old_o) = match self.w.get(T_IDX, &key)? {
      Some(v) => (u128_of(&v) as i128, u32::from_be_bytes(v[16..20].try_into().unwrap()) as i64),
      None => (0, 0),
    };
    let (nu, no) = (old_u + units, old_o + outputs);
    let had = old_o > 0;
    if no <= 0 {
      self.w.put(T_IDX, key, None);
    } else {
      self.w.put(T_IDX, key, Some(cat(&[&(nu.max(0) as u128).to_be_bytes(), &(no as u32).to_be_bytes()])));
    }
    let delta: i64 = match (had, no > 0) {
      (false, true) => 1,
      (true, false) => -1,
      _ => 0,
    };
    if delta != 0 {
      let hk = k_holders(id);
      let n = self.w.get(T_IDX, &hk)?.map(|v| u64_of(&v)).unwrap_or(0) as i64 + delta;
      self.w.put(T_IDX, hk, (n > 0).then(|| be8(n as u64).to_vec()));
    }
    let ck = k_circ(id);
    let c = self.w.get(T_IDX, &ck)?.map(|v| u128_of(&v)).unwrap_or(0) as i128 + units;
    self.w.put(T_IDX, ck, (c > 0).then(|| (c as u128).to_be_bytes().to_vec()));
    Ok(())
  }

  /// §9, §10: the mint, or why it failed. On success the record, number and name claim are
  /// written.
  #[allow(clippy::too_many_arguments)]
  fn mint(&mut self, op: &str, payload: &Value, env: &Env, tx: &DTx, ti: u32, outs: &[TxOut], held: &BTreeMap<usize, Vec<Held>>, in_value: &BTreeMap<usize, u64>) -> Result<(MintResult, Option<Minted>)> {
    let fail = |reason: &str| -> Result<(MintResult, Option<Minted>)> { Ok((MintResult { ok: false, op: op.to_string(), reason: Some(reason.to_string()), ..Default::default() }, None)) };
    let empty = Value::Map(Vec::new());
    let args = payload.get("args").unwrap_or(&empty);
    let (ch, cti, cv) = (env.commit_height, env.commit_tx_index, env.commit_vout);
    let Some(commit_internal) = rules::internal_of(&env.commit_txid) else { return fail("bad commit txid") };
    let aid = rules::id36(&commit_internal, cv);
    let height = self.height;
    if outs.is_empty() || rules::is_op_return(&outs[0].script) {
      return fail("output 0 missing or OP_RETURN");
    }
    // §9.1 step 3: a set bitwork must be a bitwork string the txid meets
    let bwc = opt(args, "bitworkc");
    let bwr = opt(args, "bitworkr");
    if let Some(b) = bwc
      && !b.text().is_some_and(|s| rules::bitwork_matches(&env.commit_txid, s))
    {
      return fail("bitworkc not met");
    }
    if let Some(b) = bwr
      && !b.text().is_some_and(|s| rules::bitwork_matches(&tx.txid, s))
    {
      return fail("bitworkr not met");
    }
    let (bwc, bwr) = (bwc.and_then(Value::text), bwr.and_then(Value::text));
    let reqs: Vec<&str> = REQUEST_KEYS.iter().copied().filter(|k| opt(args, k).is_some()).collect();
    if reqs.len() > 1 {
      return fail("more than one request_*");
    }
    let req = reqs.first().copied();
    let immutable = args.get("i") == Some(&Value::Bool(true));
    // as upstream: an `i` that is set but not exactly true makes the mint invalid (§9.1)
    if matches!(op, "nft" | "ft" | "dft") && opt(args, "i").is_some() && !immutable {
      return fail("args.i is set but not true");
    }
    if let Some(parents) = opt(args, "parents") {
      let Value::Map(parents) = parents else { return fail("parents not a map") };
      for (pid, minv) in parents {
        let (Some(pid36), Some(minv)) = (parse_compact_id(pid), minv.int()) else { return fail("bad parents entry") };
        if minv < 0 {
          return fail("bad parents entry");
        }
        let holding: Vec<usize> = held.iter().filter(|(_, l)| l.iter().any(|h| h.id == pid36)).map(|(i, _)| *i).collect();
        let total: i128 = holding.iter().map(|i| in_value[i] as i128).sum();
        if holding.is_empty() || total < minv {
          return fail("parent not spent");
        }
      }
    }
    if req.is_some() {
      if height - ch > rules::NAME_WINDOW {
        return fail("name reveal too late");
      }
      if cv != 0 {
        return fail("name commit not at vout 0");
      }
    }
    let need_name_bitwork = || bwc.and_then(rules::parse_bitwork).is_some_and(|(p, _)| p.len() >= rules::NAME_MIN_BITWORKC_PREFIX);
    let key: CommitKey = (ch, cti, cv);
    let mut rec = AtomRec {
      id: compact_id(&aid),
      number: 0,
      kind: "NFT".into(),
      subtype: None,
      op: op.to_string(),
      name: None,
      parent: None,
      commit_txid: env.commit_txid.clone(),
      commit_vout: cv,
      commit_height: ch,
      commit_tx_index: cti,
      reveal_txid: tx.txid.clone(),
      reveal_height: height,
      reveal_tx_index: ti,
      time: self.time,
      immutable,
      sealed: None,
      bitworkc: bwc.map(str::to_string),
      bitworkr: bwr.map(str::to_string),
      dft: None,
      supply: None,
      payload_len: env.payload.len(),
      minter: tx.outputs.first().map(|o| holder_label(&o.address, &o.script)),
      claim: None,
    };
    let mut units: u128 = 0;
    // a name claim: (kind, name); a subname claim: (kind, parent, name, candidate)
    let mut name_claim: Option<(&str, String)> = None;
    let mut sub_claim: Option<(&str, Id36, String, SubCand)> = None;
    match op {
      "nft" if ["request_realm", "request_subrealm", "request_container", "request_dmitem"]
        .iter()
        .any(|k| args.get(k).and_then(Value::text) == Some("")) =>
      {
        return fail("empty request_* name");
      }
      "nft" => match req {
        Some("request_ticker") => return fail("request_ticker on nft"),
        Some(r @ ("request_realm" | "request_container")) => {
          let kind = if r == "request_realm" { "realm" } else { "container" };
          let name = args.get(r).and_then(Value::text).unwrap_or("");
          let ok = if kind == "realm" { rules::valid_realm(name) } else { rules::valid_subname(name) };
          if !ok {
            return fail("invalid name");
          }
          if immutable {
            return fail("immutable name");
          }
          if !need_name_bitwork() {
            return fail("name needs bitworkc >= 4 hex digits");
          }
          if name_cands(&self.w, kind, name)?.iter().any(|(k, _)| *k < key) {
            return fail("earlier commit already claims the name");
          }
          rec.subtype = Some(kind.into());
          rec.name = Some(name.into());
          name_claim = Some((kind, name.to_string()));
        }
        Some(r @ ("request_subrealm" | "request_dmitem")) => {
          let kind = if r == "request_subrealm" { "subrealm" } else { "dmitem" };
          let name = args.get(r).and_then(Value::text).unwrap_or("");
          if !rules::valid_subname(name) {
            return fail("invalid name");
          }
          if kind == "subrealm" && immutable {
            return fail("immutable subrealm");
          }
          let pkey = if kind == "subrealm" { "parent_realm" } else { "parent_container" };
          let parent_s = args.get(pkey).and_then(Value::text).unwrap_or("");
          let Some(parent) = parse_compact_id(parent_s) else { return fail("parent is not an atomical") };
          if atom_get(&self.w, &parent)?.is_none() {
            return fail("parent is not an atomical");
          }
          let claim_type = args.get("claim_type").and_then(Value::text);
          let mut init: Option<String> = None;
          let mut rule: Option<Rule> = None;
          if kind == "subrealm" && claim_type == Some("direct") {
            if !held.values().flatten().any(|h| h.id == parent) {
              return fail("direct claim without the parent on an input");
            }
            init = Some("parent".into());
          } else if kind == "subrealm" && claim_type != Some("rule") {
            return fail("claim_type must be direct or rule");
          } else {
            let rules_list = if kind == "dmitem" {
              let Some(dm) = valid_dmint(state_at(&self.w, &parent, height - 1)?.get("dmint")) else { return fail("container has no valid dmint") };
              if (ch as i128) < dm.mint_height || (height as i128) < dm.mint_height {
                return fail("before container mint_height");
              }
              if dm.immutable && !immutable {
                return fail("container needs immutable items");
              }
              let main = args.get("main").and_then(Value::text).filter(|m| *m != "args");
              let mut blob = main.and_then(|m| payload.get(m));
              if let Some(b @ Value::Map(_)) = blob
                && let Some(d @ Value::Bytes(_)) = b.get("$d")
              {
                blob = Some(d);
              }
              let (Some(main), Some(Value::Bytes(bytes))) = (main, blob) else { return fail("main is not a byte string field") };
              if bytes.is_empty() {
                return fail("main is not a byte string field");
              }
              let Some(proof) = args.get("proof") else { return fail("proof does not reach merkle") };
              if rules::verify_dmitem(&dm.merkle, name, bwc, bwr, main, bytes, proof).is_none() {
                return fail("proof does not reach merkle");
              }
              valid_rules(state_at(&self.w, &parent, ch - rules::RULES_DELAY)?.get("dmint"))
            } else {
              valid_rules(state_at(&self.w, &parent, ch - rules::RULES_DELAY)?.get("subrealms"))
            };
            let Some(rules_list) = rules_list else { return fail("parent has no valid rules") };
            let Some(r) = rules_list.into_iter().find(|r| rules::rule_matches(&r.p, name)) else { return fail("no rule matches") };
            if let Some(rc) = r.bitworkc.as_deref().filter(|s| *s != "any")
              && bwc != Some(rc)
            {
              return fail("rule bitworkc not met");
            }
            if let Some(rr) = r.bitworkr.as_deref().filter(|s| *s != "any")
              && bwr != Some(rr)
            {
              return fail("rule bitworkr not met");
            }
            // a rule with outputs needs a payment (init stays none)
            if r.o.is_empty() && (r.bitworkc.is_some() || r.bitworkr.is_some()) {
              init = Some("bitwork".into());
            } else if r.o.is_empty() {
              return fail("rule has no outputs and no bitwork");
            }
            rule = Some(r);
          }
          if let Some((st, _)) = subname_status(&self.w, kind, &parent, name, height)?
            && (st == "verified" || st == "pending_previous_candidate_payment")
          {
            return fail("name already taken");
          }
          rec.subtype = Some(kind.into());
          rec.name = Some(name.into());
          rec.parent = Some(compact_id(&parent));
          rec.claim = Some(init.clone().unwrap_or_else(|| "payment".into()));
          sub_claim = Some((kind, parent, name.to_string(), SubCand { id: compact_id(&aid), init, rule }));
        }
        _ => {}
      },
      "ft" | "dft" => {
        if req != Some("request_ticker") {
          return fail("ft/dft needs request_ticker and nothing else");
        }
        let name = args.get("request_ticker").and_then(Value::text).unwrap_or("");
        if !rules::valid_ticker(name) {
          return fail("invalid ticker");
        }
        if immutable {
          return fail("immutable ft");
        }
        rec.kind = "FT".into();
        // every ticker claim needs bitworkc, the direct ft too (upstream's is_name_type_require_bitwork)
        if !need_name_bitwork() {
          return fail("name needs bitworkc >= 4 hex digits");
        }
        if op == "dft" {
          let int = |k: &str| args.get(k).and_then(Value::int);
          let ma = match int("mint_amount") {
            Some(v) if (rules::DFT_MINT_AMOUNT_MIN..=rules::DFT_MINT_AMOUNT_MAX).contains(&v) => v,
            _ => return fail("bad mint_amount"),
          };
          let mh = match int("mint_height") {
            Some(v) if (0..=rules::DFT_MINT_HEIGHT_MAX).contains(&v) => v,
            _ => return fail("bad mint_height"),
          };
          let mm = match int("max_mints") {
            Some(v) if (1..=rules::DFT_MAX_MINTS_MAX).contains(&v) => v,
            _ => return fail("bad max_mints"),
          };
          let (mbc, mbr) = (opt(args, "mint_bitworkc"), opt(args, "mint_bitworkr"));
          for b in [mbc, mbr].into_iter().flatten() {
            if b.text().and_then(rules::parse_bitwork).is_none() {
              return fail("bad mint bitwork");
            }
          }
          let mut dft = Dft {
            mint_amount: ma as u64,
            mint_height: mh as u64,
            max_mints: mm as u64,
            mint_bitworkc: mbc.and_then(Value::text).map(str::to_string),
            mint_bitworkr: mbr.and_then(Value::text).map(str::to_string),
            mode: "fixed".into(),
            bv: None,
            bci: 0,
            bri: 0,
            bcs: 64,
            brs: 64,
            maxg: None,
            max_supply: None,
          };
          let md = args.get("md").filter(|v| **v != Value::Null);
          if md.is_some_and(|v| !matches!(v.int(), Some(0 | 1))) {
            return fail("bad md");
          }
          if md.and_then(Value::int) == Some(1) {
            let bv = args.get("bv").and_then(Value::text).unwrap_or("");
            if bv.len() < 4 || bv.len() > 64 || !hex_lower(bv) {
              return fail("bad bv");
            }
            // absent means the default; present but not an integer is invalid
            let int_or = |k: &str, d: i128| match args.get(k) {
              None => Some(d),
              Some(v) => v.int(),
            };
            let (bci, bri) = (int_or("bci", 0), int_or("bri", 0));
            let (Some(bci), Some(bri)) = (bci, bri) else { return fail("bad increment") };
            if !(0..=64).contains(&bci) || !(0..=64).contains(&bri) {
              return fail("bad increment");
            }
            if bci == 0 && bri == 0 {
              return fail("perpetual needs an increment");
            }
            let (bcs, brs) = (int_or("bcs", 64), int_or("brs", 64));
            if bci != 0 && !bcs.is_some_and(|v| (64..=256).contains(&v)) {
              return fail("bad bcs");
            }
            if bri != 0 && !brs.is_some_and(|v| (64..=256).contains(&v)) {
              return fail("bad brs");
            }
            if mbc.is_some() || mbr.is_some() {
              return fail("perpetual with mint bitwork");
            }
            if mm > rules::DFT_PERPETUAL_MAX_MINTS_MAX {
              return fail("perpetual max_mints too high");
            }
            let maxg = match args.get("maxg") {
              None | Some(Value::Null) => None,
              Some(v) => match v.int() {
                Some(g) if (1..=rules::DFT_MAX_MINTS_MAX).contains(&g) => Some(g as u64),
                _ => return fail("bad maxg"),
              },
            };
            dft.mode = "perpetual".into();
            dft.bv = Some(bv.to_string());
            dft.bci = bci as u64;
            dft.bri = bri as u64;
            // an unused start (its increment is 0) is kept at the default
            dft.bcs = if bci != 0 { bcs.unwrap_or(64) as u64 } else { 64 };
            dft.brs = if bri != 0 { brs.unwrap_or(64) as u64 } else { 64 };
            dft.maxg = maxg;
            dft.max_supply = maxg.map(|g| (ma as u128 * g as u128).to_string());
          } else {
            dft.max_supply = Some((ma as u128 * mm as u128).to_string());
          }
          rec.subtype = Some("decentralized".into());
          rec.dft = Some(dft);
        } else {
          rec.subtype = Some("direct".into());
          units = outs[0].value as u128;
          rec.supply = Some(units.to_string());
        }
        if name_cands(&self.w, "ticker", name)?.iter().any(|(k, _)| *k < key) {
          return fail("earlier commit already claims the ticker");
        }
        rec.name = Some(name.into());
        name_claim = Some(("ticker", name.to_string()));
      }
      "dmt" => return self.dmt(args, env, tx, outs),
      _ => return fail("not a mint"),
    }
    // success
    let number = self.next_number()?;
    rec.number = number;
    self.w.put_json(T_ATOM, aid.to_vec(), &rec)?;
    self.w.put(T_DATA, d_payload(&aid), Some(env.payload.clone()));
    self.w.put(T_IDX, k_num(number), Some(aid.to_vec()));
    if let Some((kind, name)) = name_claim {
      self.w.put(T_IDX, cat(&[&k_name_prefix(kind, &name), &commit_key_bytes(key)]), Some(aid.to_vec()));
    }
    if let Some((kind, parent, name, cand)) = sub_claim {
      self.w.put_json(T_IDX, cat(&[&k_sub_prefix(kind, &parent, &name), &commit_key_bytes(key)]), &cand)?;
    }
    let units = if rec.nft() { 1 } else { units };
    Ok((
      MintResult { ok: true, op: op.into(), id: Some(rec.id.clone()), number: Some(number), units: Some(units.to_string()), ..Default::default() },
      (units > 0).then_some(Minted { id: aid, units }),
    ))
  }

  /// §9.5.
  fn dmt(&mut self, args: &Value, env: &Env, tx: &DTx, outs: &[TxOut]) -> Result<(MintResult, Option<Minted>)> {
    let fail = |reason: &str| -> Result<(MintResult, Option<Minted>)> { Ok((MintResult { ok: false, op: "dmt".into(), reason: Some(reason.to_string()), ..Default::default() }, None)) };
    let t = args.get("mint_ticker").and_then(Value::text).unwrap_or("");
    if !rules::valid_ticker(t) {
      return fail("bad mint_ticker");
    }
    let cands = name_cands(&self.w, "ticker", t)?;
    let lead = match rules::name_status(&cands, self.height) {
      Some(("verified", lead)) => lead,
      _ => return fail("ticker not verified or not a dft"),
    };
    let Some(rec) = atom_get(&self.w, &lead)? else { return fail("ticker not verified or not a dft") };
    let Some(dft) = rec.dft.filter(|_| rec.subtype.as_deref() == Some("decentralized")) else {
      return fail("ticker not verified or not a dft");
    };
    if self.height < dft.mint_height || env.commit_height < dft.mint_height {
      return fail("before mint_height");
    }
    if env.commit_vout != 0 {
      return fail("dmt commit not at vout 0");
    }
    let count = mint_count(&self.w, &lead)?;
    let cap = if dft.mode == "perpetual" { dft.maxg } else { Some(dft.max_mints) };
    if cap.is_some_and(|c| count >= c) {
      return fail("fully minted");
    }
    if outs[0].value != dft.mint_amount {
      return fail("output 0 value != mint_amount");
    }
    if dft.mode == "perpetual" {
      let bv = dft.bv.as_deref().unwrap_or("");
      if dft.bci > 0 && !rules::perpetual_txid_ok(&env.commit_txid, bv, count, dft.max_mints, dft.bci, dft.bcs) {
        return fail("perpetual bitworkc not met");
      }
      if dft.bri > 0 && !rules::perpetual_txid_ok(&tx.txid, bv, count, dft.max_mints, dft.bri, dft.brs) {
        return fail("perpetual bitworkr not met");
      }
    } else {
      if let Some(b) = &dft.mint_bitworkc
        && !rules::bitwork_matches(&env.commit_txid, b)
      {
        return fail("mint_bitworkc not met");
      }
      if let Some(b) = &dft.mint_bitworkr
        && !rules::bitwork_matches(&tx.txid, b)
      {
        return fail("mint_bitworkr not met");
      }
    }
    self.w.put(T_IDX, k_count(&lead), Some(be8(count + 1).to_vec()));
    Ok((
      MintResult {
        ok: true,
        op: "dmt".into(),
        id: Some(rec.id.clone()),
        units: Some(dft.mint_amount.to_string()),
        mint_index: Some(count),
        ..Default::default()
      },
      Some(Minted { id: lead, units: dft.mint_amount as u128 }),
    ))
  }

  /// §10.5: the transaction's first payment marker (as upstream, later ones are ignored), paid
  /// by what this transaction's transfer `moved` onto its outputs (not units a `dmt` minted).
  fn payments(&mut self, tx: &DTx, op: Option<&str>, moved: &BTreeMap<usize, BTreeMap<Id36, u128>>) -> Result<Vec<String>> {
    if op == Some("y") {
      return Ok(Vec::new());
    }
    let mut done = Vec::new();
    let first = tx.outputs.iter().find_map(|o| rules::parse_payment_marker(&o.script));
    #[allow(for_loops_over_fallibles)] // one marker at most; `continue` skips it
    for (kind, cid) in first {
      if payment_of(&self.w, &cid)?.is_some() {
        continue;
      }
      let Some(rec) = atom_get(&self.w, &cid)? else { continue };
      if rec.subtype.as_deref() != Some(kind) {
        continue;
      }
      let (Some(parent), Some(name)) = (rec.parent.as_deref().and_then(parse_compact_id), rec.name.as_deref()) else { continue };
      let id_s = compact_id(&cid);
      let Some((ckey, cand)) = sub_cands(&self.w, kind, &parent, name)?.into_iter().find(|(_, c)| c.id == id_s) else { continue };
      let Some(rule) = cand.rule.as_ref().filter(|r| cand.init.is_none() && !r.o.is_empty()) else { continue };
      if self.height > ckey.0 + rules::SUBNAME_PAYMENT_WINDOW {
        continue;
      }
      let ok = rule.o.iter().all(|(script_hex, need, tok)| {
        let need: u128 = need.parse().unwrap_or(u128::MAX);
        let tok36 = tok.as_deref().and_then(parse_compact_id);
        tx.outputs.iter().enumerate().any(|(i, o2)| {
          if hex::encode(&o2.script) != *script_hex {
            return false;
          }
          let have = match (tok, tok36) {
            (Some(_), Some(t)) => moved.get(&i).and_then(|m| m.get(&t)).copied().unwrap_or(0),
            (Some(_), None) => 0,
            (None, _) => o2.value as u128,
          };
          have >= need
        })
      });
      if ok {
        self.w.put_json(T_IDX, k_pay(&cid), &Payment { height: self.height, txid: tx.txid.clone() })?;
        done.push(id_s);
      }
    }
    Ok(done)
  }

  /// One transaction in the §18 order. Returns its record when it touched Datomicals.
  fn process_tx(&mut self, tx: &DTx, ti: u32) -> Result<Option<TxRecord>> {
    let height = self.height;
    let outs: Vec<TxOut> = tx.outputs.iter().map(|o| TxOut { value: o.value, script: o.script.clone() }).collect();
    let mut rec = TxRecord { txid: tx.txid.clone(), height, tx_index: ti, time: self.time, ..Default::default() };
    // 1. atomicals on the inputs
    let mut held: BTreeMap<usize, Vec<Held>> = BTreeMap::new();
    let mut in_value: BTreeMap<usize, u64> = BTreeMap::new();
    let mut senders: Vec<String> = Vec::new();
    for (i, inp) in tx.inputs.iter().enumerate() {
      let Some((pt, pv)) = &inp.prev else { continue };
      let op = outpoint_str(pt, *pv);
      let Some(u) = get_json::<UtxoRec>(&self.w, T_UTXO, op.as_bytes())? else { continue };
      self.w.put(T_UTXO, op.as_bytes().to_vec(), None);
      let script = hex::decode(&u.script).unwrap_or_default();
      let who = holder_label(&u.address, &script);
      self.w.put(T_IDX, k_addr_out(&who, &op), None);
      let mut list = Vec::new();
      let mut atoms = u.atoms.clone();
      atoms.sort();
      for (cid, nft, units) in &atoms {
        let id = id_of(cid)?;
        let units: u128 = units.parse().context("stored units")?;
        list.push(Held { id, nft: *nft, units });
        self.w.put(T_IDX, k_loc(&id, &op), None);
        self.holder_add(&id, &who, -(units as i128), -1)?;
        rec.inputs.push(Moved { n: i as u32, id: cid.clone(), units: units.to_string(), address: Some(who.clone()) });
      }
      held.insert(i, list);
      in_value.insert(i, u.value);
      if !senders.contains(&who) {
        senders.push(who);
      }
    }
    // 2. envelope and payload
    let env = self.read_envelope(tx)?;
    let mut op: Option<String> = None;
    let mut payload: Option<Value> = None;
    if let Some(e) = &env {
      rec.commit = Some(outpoint_str(&e.commit_txid, e.commit_vout));
      rec.commit_height = Some(e.commit_height);
      rec.continuations = e.continuations;
      rec.payload_len = e.payload.len() as u32;
      match rules::decode_payload(&e.payload) {
        Ok(p) => {
          op = Some(e.op.clone());
          payload = Some(p);
        }
        Err(err) => rec.payload_error = Some(err),
      }
    }
    rec.op = op.clone();
    let recognised = op.is_some();
    // 3. mints
    let mut minted: Option<Minted> = None;
    if let (Some(o @ ("nft" | "ft" | "dft" | "dmt")), Some(p), Some(e)) = (op.as_deref(), &payload, &env) {
      let (res, m) = self.mint(o, p, e, tx, ti, &outs, &held, &in_value)?;
      rec.mint = Some(res);
      minted = m;
    }
    // 4. state ops on the NFTs that move
    let mut moving: Vec<Id36> = held.values().flatten().filter(|h| h.nft).map(|h| h.id).collect();
    moving.sort();
    moving.dedup();
    match (op.as_deref(), &env) {
      (Some("mod"), Some(e)) => {
        for a in &moving {
          let Some(r) = atom_get(&self.w, a)? else { continue };
          if !r.immutable && r.sealed.is_none() {
            self.w.put(T_DATA, d_mod(a, height, ti), Some(e.payload.clone()));
            rec.updated.push(r.id);
          }
        }
      }
      (Some("evt"), Some(e)) => {
        // as upstream: no event on an immutable NFT (the FT's comes after the transfer)
        for a in &moving {
          let Some(r) = atom_get(&self.w, a)? else { continue };
          if !r.immutable {
            self.w.put(T_DATA, d_evt(a, height, ti), Some(e.payload.clone()));
            rec.events.push(r.id);
          }
        }
      }
      (Some("dat"), Some(e)) => {
        if let Some(t) = rules::internal_of(&e.commit_txid) {
          let did = rules::id36(&t, e.commit_vout);
          self.w.put(T_DATA, d_dat(&did), Some(e.payload.clone()));
          self.w.put_json(T_IDX, k_dat(&did), &Payment { height, txid: tx.txid.clone() })?;
          rec.dat = Some(compact_id(&did));
        }
      }
      _ => {}
    }
    // 5. transfers
    let route_op = op.as_deref().filter(|o| matches!(*o, "x" | "y" | "z" | "sl"));
    let route_payload = payload.as_ref().filter(|_| matches!(route_op, Some("y" | "z")));
    let tr = rules::transfer(&held, &outs, route_op, route_payload);
    if let (Some("evt"), Some(e)) = (op.as_deref(), &env) {
      // the first FT: inputs in order, then 36-byte id order (upstream's FIFO list), and only
      // when this transfer puts FT units on an output
      let first_ft = held.values().find_map(|l| l.iter().filter(|h| !h.nft).map(|h| h.id).min());
      let placed = tr.outputs.values().flat_map(|m| m.keys()).any(|a| held.values().flatten().any(|h| h.id == *a && !h.nft));
      if let Some(a) = first_ft.filter(|_| placed) {
        self.w.put(T_DATA, d_evt(&a, height, ti), Some(e.payload.clone()));
        rec.events.push(compact_id(&a));
      }
    }
    // 6. seals
    for a in &tr.sealed {
      if let Some(mut r) = atom_get(&self.w, a)? {
        r.sealed = Some(Sealed { height, txid: tx.txid.clone() });
        rec.sealed.push(r.id.clone());
        self.w.put_json(T_ATOM, a.to_vec(), &r)?;
      }
    }
    // 7. outputs: the transfer, then the mint on output 0 (it replaces same-token units)
    let mut new_atoms = tr.outputs.clone();
    if let Some(m) = &minted {
      new_atoms.entry(0).or_default().insert(m.id, m.units);
    }
    let mut receivers: Vec<String> = Vec::new();
    for (i, m) in &new_atoms {
      let o = &tx.outputs[*i];
      let opk = outpoint_str(&tx.txid, *i as u32);
      let who = holder_label(&o.address, &o.script);
      let mut atoms = Vec::new();
      for (id, units) in m {
        let nft = match atom_get(&self.w, id)? {
          Some(r) => r.nft(),
          None => continue,
        };
        atoms.push((compact_id(id), nft, units.to_string()));
        self.w.put(T_IDX, k_loc(id, &opk), Some(cat(&[&units.to_be_bytes(), who.as_bytes()])));
        self.holder_add(id, &who, *units as i128, 1)?;
        rec.outputs.push(Moved { n: *i as u32, id: compact_id(id), units: units.to_string(), address: Some(who.clone()) });
      }
      self.w.put(T_IDX, k_addr_out(&who, &opk), Some(Vec::new()));
      self.w.put_json(T_UTXO, opk.into_bytes(), &UtxoRec { value: o.value, script: hex::encode(&o.script), address: o.address.clone(), atoms })?;
      if !receivers.contains(&who) {
        receivers.push(who);
      }
    }
    // units the transfer put on output 0 that the mint replaced are burned too (§9.5)
    let mut burned = tr.burned.clone();
    if let Some(m) = &minted
      && let Some(t) = tr.outputs.get(&0).and_then(|o| o.get(&m.id))
    {
      *burned.entry(m.id).or_default() += *t;
    }
    rec.burned = burned.iter().map(|(id, u)| Units { id: compact_id(id), units: u.to_string() }).collect();
    // 8. payments
    let paid = self.payments(tx, op.as_deref(), &tr.outputs)?;
    rec.payments = paid.clone();
    // 9. the fingerprint list
    let touched = recognised || !held.is_empty() || !paid.is_empty();
    rec.fingerprinted = touched;
    if !touched && rec.payload_error.is_none() {
      return Ok(None);
    }
    // indexes for reading
    let mut ids: Vec<Id36> = held.values().flatten().map(|h| h.id).collect();
    ids.extend(new_atoms.values().flat_map(|m| m.keys().copied()));
    ids.extend(burned.keys().copied());
    for s in rec.updated.iter().chain(&rec.events).chain(&rec.payments) {
      ids.push(id_of(s)?);
    }
    if let Some(m) = rec.mint.as_ref().and_then(|m| m.id.as_deref()) {
      ids.push(id_of(m)?);
    }
    ids.sort();
    ids.dedup();
    for id in &ids {
      self.w.put(T_IDX, k_atom_act(id, height, ti), Some(tx.txid.clone().into_bytes()));
    }
    let mut who: Vec<String> = senders;
    who.extend(receivers);
    who.sort();
    who.dedup();
    for a in &who {
      self.w.put(T_IDX, k_addr_act(a, height, ti), Some(tx.txid.clone().into_bytes()));
    }
    self.w.put(T_IDX, k_act(height, ti), Some(tx.txid.clone().into_bytes()));
    self.w.put_json(T_TX, tx.txid.clone().into_bytes(), &rec)?;
    Ok(Some(rec))
  }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FpRec {
  /// Internal byte order hex, as `vectors/ledger.json` prints it.
  pub fingerprint: String,
  pub txids: Vec<String>,
}

/// Reads block `b` into the ledger and commits it with its undo record and state `st` (which
/// already points past it). Returns the number of transactions that touched Datomicals.
fn index_block(t: &Trees, b: &DBlock, activation: u64, st: &State) -> Result<usize> {
  let height = b.height;
  let mut blk = Blk { w: Writes::new(t), height, time: b.time, activation, commits_here: HashMap::new() };
  let mut n = 0;
  if height >= activation {
    // 1. the commit index
    for (ti, tx) in b.txs.iter().enumerate() {
      for (vo, out) in tx.outputs.iter().enumerate() {
        if is_p2sh(&out.script)
          && let Some(op) = outpoint36(&tx.txid, vo as u32)
        {
          blk.commits_here.insert(op, (height, ti as u32, out.script[2..22].try_into().unwrap()));
        }
      }
    }
    // 2. transactions in order
    let mut fp_txids: Vec<String> = Vec::new();
    for (ti, tx) in b.txs.iter().enumerate() {
      if let Some(r) = blk.process_tx(tx, ti as u32)? {
        n += 1;
        if r.fingerprinted {
          fp_txids.push(tx.txid.clone());
        }
      }
    }
    // 3. the fingerprint
    let prev: Option<[u8; 32]> = if height > activation {
      get_json::<FpRec>(&blk.w, T_IDX, &k_fp(height - 1))?.and_then(|f| hex::decode(f.fingerprint).ok()?.try_into().ok())
    } else {
      None
    };
    let bh = rules::internal_of(&b.hash).context("block hash")?;
    let txids: Vec<[u8; 32]> = fp_txids.iter().map(|t| rules::internal_of(t).context("txid")).collect::<Result<_>>()?;
    let fp = rules::block_fingerprint(&bh, prev.as_ref(), &txids);
    blk.w.put_json(T_IDX, k_fp(height), &FpRec { fingerprint: hex::encode(fp), txids: fp_txids })?;
  }
  commit_block(&blk, st)?;
  Ok(n)
}

/// The block's writes, its undo record, its commit-index rows, and the next state, in one batch.
fn commit_block(blk: &Blk, st: &State) -> Result<()> {
  let t = blk.w.t;
  let height = blk.height;
  let mut batch = Batch::default();
  let mut undo: Vec<(u8, Vec<u8>, Option<Vec<u8>>)> = Vec::new();
  for ((tree, key), new) in &blk.w.pending {
    let prev = t.get(*tree, key)?;
    if prev == *new {
      continue;
    }
    undo.push((*tree, key.clone(), prev));
    match new {
      Some(v) => batch.insert(&t.t[*tree as usize], key.clone(), v.clone()),
      None => batch.remove(&t.t[*tree as usize], key.clone()),
    }
  }
  batch.insert(&t.undo, be8(height).to_vec(), bincode::serialize(&undo)?);
  if height >= KEEP {
    batch.remove(&t.undo, be8(height - KEEP).to_vec());
  }
  // the commit index is not in the undo record: a block's rows are found by height
  for (op, (h, ti, hash)) in &blk.commits_here {
    batch.insert(&t.commit, op.to_vec(), cat(&[&be8(*h), &ti.to_be_bytes(), hash]));
    batch.insert(&t.commit_h, cat(&[&be8(*h), op]), Vec::new());
  }
  if height >= COMMIT_KEEP {
    let old = height - COMMIT_KEEP;
    t.commit_h.for_each_prefix(be8(old), |k, _| {
      batch.remove(&t.commit_h, k.to_vec());
      batch.remove(&t.commit, k[8..].to_vec());
      Ok(true)
    })?;
  }
  batch.insert(&t.meta, STATE_KEY.to_vec(), serde_json::to_vec(st)?);
  batch.commit(&t.meta)
}

/// Puts back everything block `height` changed; `st` is the state before it.
fn undo_block(t: &Trees, height: u64, st: &State) -> Result<()> {
  let mut batch = Batch::default();
  if let Some(raw) = t.undo.get(be8(height))? {
    let undo: Vec<(u8, Vec<u8>, Option<Vec<u8>>)> = bincode::deserialize(raw.as_ref())?;
    for (tree, key, prev) in undo.into_iter().rev() {
      match prev {
        Some(v) => batch.insert(&t.t[tree as usize], key, v),
        None => batch.remove(&t.t[tree as usize], key),
      }
    }
  }
  t.commit_h.for_each_prefix(be8(height), |k, _| {
    batch.remove(&t.commit_h, k.to_vec());
    batch.remove(&t.commit, k[8..].to_vec());
    Ok(true)
  })?;
  batch.remove(&t.undo, be8(height).to_vec());
  batch.insert(&t.meta, STATE_KEY.to_vec(), serde_json::to_vec(st)?);
  batch.commit(&t.meta)
}

fn load_state(meta: &Tree) -> Result<State> {
  Ok(match meta.get(STATE_KEY)? {
    Some(raw) => serde_json::from_slice(raw.as_ref()).context("decode datomicals state")?,
    None => State { next_height: ACTIVATION, ..Default::default() },
  })
}

/// Follows the main index, block by block, for good.
pub async fn run_datomicals_index(config: Config) -> Result<()> {
  let db = ii::db_of(&config)?;
  let t = Trees::open(&db)?;
  let client = indexer_rpc_client()?;
  if ii::meta_u64(&t.meta, RULES_KEY)?.unwrap_or(0) < RULES {
    for tree in t.t.iter().chain([&t.undo, &t.commit, &t.commit_h]) {
      tree.delete_range(Vec::new(), vec![0xffu8; 96])?;
    }
    t.meta.remove(STATE_KEY)?;
    t.meta.insert(RULES_KEY, RULES.to_be_bytes())?;
    info!("datomicals: rules are now version {RULES}; reading from activation (block {ACTIVATION})");
  }
  let mut st = load_state(&t.meta)?;
  info!("datomicals: starting at block {}", st.next_height);
  let (mut last_log, mut caught_up) = (Instant::now(), false);
  loop {
    let indexed = ii::meta_u64(&t.meta, b"indexed_height")?.unwrap_or(0);
    if st.next_height > indexed {
      if !caught_up {
        caught_up = true;
        info!("datomicals: caught up at block {indexed}");
      }
      sleep(Duration::from_secs(2)).await;
      continue;
    }
    let h = st.next_height;
    let block = match crate::repair::fetch_block(client, &config, h).await {
      Ok(b) => b,
      Err(e) => {
        warn!("datomicals: block {h}: {e:#}");
        sleep(Duration::from_secs(10)).await;
        continue;
      }
    };
    if let Some((ph, phash)) = st.hashes.back()
      && *ph + 1 == h
      && block.previousblockhash.as_deref() != Some(phash.as_str())
    {
      let back = *ph;
      st.hashes.pop_back();
      st.next_height = back;
      undo_block(&t, back, &st)?;
      warn!("datomicals: reorg, block {back} taken back");
      continue;
    }
    let mut next = st.clone();
    next.hashes.push_back((h, block.hash.clone()));
    while next.hashes.len() > KEEP as usize {
      next.hashes.pop_front();
    }
    next.next_height = h + 1;
    let res = tokio::task::block_in_place(|| index_block(&t, &dblock(h, &block)?, ACTIVATION, &next));
    match res {
      Ok(n) => {
        st = next;
        if n > 0 {
          info!("datomicals: block {h}: {n} transactions");
        }
      }
      Err(e) => {
        warn!("datomicals: block {h} failed, reading it again: {e:#}");
        sleep(Duration::from_secs(10)).await;
        continue;
      }
    }
    caught_up = false;
    if last_log.elapsed() > Duration::from_secs(300) {
      last_log = Instant::now();
      info!("datomicals: at block {h}");
    }
  }
}

// ---------------------------------------------------------------------------
// Reading (the API)

fn read_trees(config: &Config) -> Result<Trees> {
  Trees::open(&ii::db_of(config)?)
}

/// The last block this index has read.
fn tip(t: &Trees) -> Result<u64> {
  Ok(load_state(&t.meta)?.next_height.saturating_sub(1))
}

#[derive(Debug, Clone, Serialize)]
pub struct DatomStatus {
  pub activation: u64,
  pub height: u64,
  pub indexed: u64,
  #[serde(rename = "caughtUp")]
  pub caught_up: bool,
  pub atomicals: u64,
  pub fingerprint: Option<String>,
}

pub fn datom_status(config: &Config) -> Result<DatomStatus> {
  let t = read_trees(config)?;
  let height = tip(&t)?;
  let indexed = ii::meta_u64(&t.meta, b"indexed_height")?.unwrap_or(0);
  let atomicals = t.get(T_IDX, K_NEXT)?.map(|v| u64_of(&v)).unwrap_or(0);
  let fingerprint = get_json::<FpRec>(&t, T_IDX, &k_fp(height))?.map(|f| f.fingerprint);
  Ok(DatomStatus { activation: ACTIVATION, height, indexed, caught_up: height >= indexed && height >= ACTIVATION, atomicals, fingerprint })
}

/// A file field of a payload (§5): its name, content type and bytes.
pub struct FileField {
  pub name: String,
  pub content_type: String,
  pub bytes: Vec<u8>,
}

fn guess_type(name: &str) -> &'static str {
  let ext = name.rsplit('.').next().unwrap_or("").to_ascii_lowercase();
  match ext.as_str() {
    "png" => "image/png",
    "jpg" | "jpeg" => "image/jpeg",
    "gif" => "image/gif",
    "webp" => "image/webp",
    "avif" => "image/avif",
    "svg" => "image/svg+xml",
    "txt" => "text/plain",
    "json" => "application/json",
    "html" | "htm" => "text/html",
    "mp3" => "audio/mpeg",
    "mp4" => "video/mp4",
    _ => "application/octet-stream",
  }
}

fn files_of(payload: &Value) -> Vec<FileField> {
  let mut out = Vec::new();
  for (k, v) in payload.map().into_iter().flatten() {
    if matches!(k.as_str(), "args" | "meta" | "ctx" | "init") {
      continue;
    }
    match v {
      Value::Bytes(b) => out.push(FileField { name: k.clone(), content_type: guess_type(k).into(), bytes: b.clone() }),
      Value::Map(_) => {
        if let Some(Value::Bytes(b)) = v.get("$d") {
          let ct = v.get("$ct").and_then(Value::text).map(str::to_string).unwrap_or_else(|| guess_type(k).into());
          out.push(FileField { name: k.clone(), content_type: ct, bytes: b.clone() });
        }
      }
      _ => {}
    }
  }
  out
}

/// A payload as JSON for display: file bytes are left out (their size and type are listed).
fn payload_json(p: &Value) -> Json {
  match p {
    Value::Map(m) => Json::Object(
      m.iter()
        .map(|(k, v)| {
          let shown = match v {
            Value::Bytes(b) => json!({ "$file": { "size": b.len(), "type": guess_type(k) } }),
            Value::Map(_) if matches!(v.get("$d"), Some(Value::Bytes(_))) => {
              let size = match v.get("$d") {
                Some(Value::Bytes(b)) => b.len(),
                _ => 0,
              };
              json!({ "$file": { "size": size, "type": v.get("$ct").and_then(Value::text).unwrap_or(guess_type(k)) } })
            }
            _ => v.to_json(),
          };
          (k.clone(), shown)
        })
        .collect(),
    ),
    _ => p.to_json(),
  }
}

/// One line of a list.
#[derive(Debug, Clone, Serialize)]
pub struct AtomSummary {
  #[serde(flatten)]
  pub rec: AtomRec,
  /// Name status at the tip: verified, pending, …; none when the atomical claims no name.
  pub status: Option<String>,
  /// Whether this atomical holds its name (the leading candidate).
  pub owns_name: bool,
  pub holders: u64,
  /// Units on unspent outputs.
  pub circulating: String,
  pub mints: Option<u64>,
  /// Bitwork the next `dmt` needs (fixed: the deploy's; perpetual: by the mint count).
  pub mint_bitworkc_now: Option<String>,
  pub mint_bitworkr_now: Option<String>,
  pub meta: Option<Json>,
  pub files: Vec<(String, String, usize)>,
}

fn summary(t: &Trees, rec: AtomRec, height: u64) -> Result<AtomSummary> {
  let id = id_of(&rec.id)?;
  let (mut status, mut owns) = (None, false);
  if let Some(name) = &rec.name {
    let st = match rec.subtype.as_deref() {
      Some(k @ ("subrealm" | "dmitem")) => match rec.parent.as_deref().and_then(parse_compact_id) {
        Some(p) => subname_status(t, k, &p, name, height)?,
        None => None,
      },
      Some("realm") => rules::name_status(&name_cands(t, "realm", name)?, height),
      Some("container") => rules::name_status(&name_cands(t, "container", name)?, height),
      _ if rec.kind == "FT" => rules::name_status(&name_cands(t, "ticker", name)?, height),
      _ => None,
    };
    if let Some((s, lead)) = st {
      owns = lead == id;
      status = Some(if owns { s.to_string() } else { "displaced".to_string() });
    } else {
      status = Some("unclaimed".into());
    }
  }
  let holders = t.get(T_IDX, &k_holders(&id))?.map(|v| u64_of(&v)).unwrap_or(0);
  let circulating = t.get(T_IDX, &k_circ(&id))?.map(|v| u128_of(&v)).unwrap_or(0).to_string();
  let mut mints = None;
  let (mut bc, mut br) = (None, None);
  if let Some(d) = &rec.dft {
    let m = mint_count(t, &id)?;
    mints = Some(m);
    if d.mode == "perpetual" {
      let bv = d.bv.as_deref().unwrap_or("");
      if d.bci > 0 {
        bc = Some(rules::perpetual_expected_bitwork(bv, m, d.max_mints, d.bci, d.bcs));
      }
      if d.bri > 0 {
        br = Some(rules::perpetual_expected_bitwork(bv, m, d.max_mints, d.bri, d.brs));
      }
    } else {
      bc = d.mint_bitworkc.clone();
      br = d.mint_bitworkr.clone();
    }
  }
  let payload = payload_of(t, &id)?;
  let meta = payload.as_ref().and_then(|p| p.get("meta")).map(Value::to_json);
  let files = payload.as_ref().map(files_of).unwrap_or_default().into_iter().map(|f| (f.name, f.content_type, f.bytes.len())).collect();
  Ok(AtomSummary { rec, status, owns_name: owns, holders, circulating, mints, mint_bitworkc_now: bc, mint_bitworkr_now: br, meta, files })
}

/// The id an API path names: a compact id, or an atomical number.
pub fn resolve(config: &Config, s: &str) -> Result<Option<Id36>> {
  if let Some(id) = parse_compact_id(s) {
    return Ok(Some(id));
  }
  if let Ok(n) = s.parse::<u64>() {
    let t = read_trees(config)?;
    return Ok(t.get(T_IDX, &k_num(n))?.and_then(|v| v.try_into().ok()));
  }
  Ok(None)
}

/// Atomicals by number, newest first. `kind`: nft, ft, realm, subrealm, container, dmitem, token
/// (any FT); `q`: part of a name.
pub fn datom_list(config: &Config, kind: Option<&str>, q: Option<&str>, offset: usize, limit: usize) -> Result<(Vec<AtomSummary>, usize)> {
  let t = read_trees(config)?;
  let height = tip(&t)?;
  let q = q.map(|s| s.trim().to_ascii_lowercase()).filter(|s| !s.is_empty());
  let mut hits: Vec<AtomRec> = Vec::new();
  let mut total = 0;
  let mut start = b"#".to_vec();
  start.extend([0xff; 8]);
  let mut err = None;
  t.t[T_IDX as usize].for_each_rev_from(&start, |k, v| {
    if !k.starts_with(b"#") {
      return Ok(false);
    }
    let Ok(id) = <[u8; 36]>::try_from(v) else { return Ok(true) };
    let rec = match atom_get(&t, &id) {
      Ok(Some(r)) => r,
      Ok(None) => return Ok(true),
      Err(e) => {
        err = Some(e);
        return Ok(false);
      }
    };
    let keep = match kind {
      None => true,
      Some("nft") => rec.kind == "NFT",
      Some("ft" | "token") => rec.kind == "FT",
      Some(s) => rec.subtype.as_deref() == Some(s),
    } && q.as_ref().is_none_or(|q| rec.name.as_deref().is_some_and(|n| n.contains(q.as_str())) || rec.id.starts_with(q.as_str()));
    if keep {
      if total >= offset && hits.len() < limit {
        hits.push(rec);
      }
      total += 1;
    }
    Ok(true)
  })?;
  if let Some(e) = err {
    return Err(e);
  }
  let items = hits.into_iter().map(|r| summary(&t, r, height)).collect::<Result<_>>()?;
  Ok((items, total))
}

#[derive(Debug, Clone, Serialize)]
pub struct Location {
  pub outpoint: String,
  pub address: String,
  pub units: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct AtomDetail {
  #[serde(flatten)]
  pub summary: AtomSummary,
  pub height: u64,
  pub state: Json,
  pub payload: Option<Json>,
  pub updates: usize,
  pub events: usize,
  pub payment: Option<Payment>,
  /// For a realm or container: its name's candidates in commit order.
  pub candidates: Vec<Json>,
  /// Where it sits (first 50 outputs).
  pub locations: Vec<Location>,
  pub location_count: usize,
}

pub fn datom_atom(config: &Config, id: Id36) -> Result<Option<AtomDetail>> {
  let t = read_trees(config)?;
  let Some(rec) = atom_get(&t, &id)? else { return Ok(None) };
  let height = tip(&t)?;
  let state = state_at(&t, &id, height)?.to_json();
  let payload = payload_of(&t, &id)?.as_ref().map(payload_json);
  let updates = t.scan(T_DATA, &cat(&[b"m", &id]))?.len();
  let events = t.scan(T_DATA, &cat(&[b"e", &id]))?.len();
  let payment = payment_of(&t, &id)?;
  let mut candidates = Vec::new();
  if let (Some(name), Some(sub)) = (&rec.name, rec.subtype.as_deref()) {
    let kind = if rec.kind == "FT" { "ticker" } else { sub };
    if matches!(kind, "ticker" | "realm" | "container") {
      for (k, cid) in name_cands(&t, kind, name)? {
        candidates.push(json!({ "id": compact_id(&cid), "commit_height": k.0, "commit_tx_index": k.1 }));
      }
    } else if let Some(p) = rec.parent.as_deref().and_then(parse_compact_id) {
      for (k, c) in sub_cands(&t, kind, &p, name)? {
        let paid = c.init.clone().or_else(|| payment_of(&t, &parse_compact_id(&c.id).unwrap_or([0; 36])).ok().flatten().map(|_| "payment".to_string()));
        candidates.push(json!({ "id": c.id, "commit_height": k.0, "commit_tx_index": k.1, "paid": paid, "rule": c.rule }));
      }
    }
  }
  let mut locations = Vec::new();
  let rows = t.scan(T_IDX, &cat(&[b"l", &id]))?;
  for (k, v) in rows.iter().take(50) {
    locations.push(Location {
      outpoint: String::from_utf8_lossy(&k[37..]).into_owned(),
      address: String::from_utf8_lossy(&v[16..]).into_owned(),
      units: u128_of(v).to_string(),
    });
  }
  let summary = summary(&t, rec, height)?;
  Ok(Some(AtomDetail { summary, height, state, payload, updates, events, payment, candidates, locations, location_count: rows.len() }))
}

pub fn datom_file(config: &Config, id: Id36, name: &str) -> Result<Option<FileField>> {
  let t = read_trees(config)?;
  Ok(payload_of(&t, &id)?.map(|p| files_of(&p)).unwrap_or_default().into_iter().find(|f| f.name == name))
}

/// The folded state after block `height` (the tip by default).
pub fn datom_state(config: &Config, id: Id36, height: Option<u64>) -> Result<(Json, u64)> {
  let t = read_trees(config)?;
  let h = height.unwrap_or(tip(&t)?);
  Ok((state_at(&t, &id, h)?.to_json(), h))
}

#[derive(Debug, Clone, Serialize)]
pub struct Logged {
  pub height: u64,
  pub tx_index: u32,
  pub txid: Option<String>,
  pub data: Json,
}

/// `mod` updates (`which` = "m") or events ("e"), oldest first.
pub fn datom_logged(config: &Config, id: Id36, which: u8, offset: usize, limit: usize) -> Result<(Vec<Logged>, usize)> {
  let t = read_trees(config)?;
  let rows = t.scan(T_DATA, &cat(&[&[which], &id[..]]))?;
  let total = rows.len();
  let mut out = Vec::new();
  for (k, v) in rows.into_iter().skip(offset).take(limit) {
    let hk = &k[37..];
    let (h, ti) = (u64_of(hk), u32::from_be_bytes(hk[8..12].try_into().unwrap()));
    let txid = t.get(T_IDX, &k_act(h, ti))?.map(|v| String::from_utf8_lossy(&v).into_owned());
    let data = rules::decode_payload(&v).map(|p| payload_json(&p)).unwrap_or(Json::Null);
    out.push(Logged { height: h, tx_index: ti, txid, data });
  }
  Ok((out, total))
}

#[derive(Debug, Clone, Serialize)]
pub struct Holder {
  pub address: String,
  pub units: String,
  pub outputs: u32,
}

/// Who holds `id`, largest first.
pub fn datom_holders(config: &Config, id: Id36, offset: usize, limit: usize) -> Result<(Vec<Holder>, usize)> {
  let t = read_trees(config)?;
  let mut all: Vec<Holder> = t
    .scan(T_IDX, &k_holder(&id, ""))?
    .into_iter()
    .map(|(k, v)| Holder {
      address: String::from_utf8_lossy(&k[37..]).into_owned(),
      units: u128_of(&v).to_string(),
      outputs: v.get(16..20).map(|b| u32::from_be_bytes(b.try_into().unwrap())).unwrap_or(0),
    })
    .collect();
  all.sort_by(|a, b| b.units.parse::<u128>().unwrap_or(0).cmp(&a.units.parse::<u128>().unwrap_or(0)).then(a.address.cmp(&b.address)));
  let total = all.len();
  Ok((all.into_iter().skip(offset).take(limit).collect(), total))
}

/// Transactions under an index prefix (`prefix` ‖ height ‖ tx index -> txid), newest first.
fn records_rev(t: &Trees, prefix: &[u8], offset: usize, limit: usize) -> Result<(Vec<TxRecord>, usize)> {
  let tree = &t.t[T_IDX as usize];
  let mut total = 0;
  tree.for_each_prefix(prefix, |_, _| {
    total += 1;
    Ok(true)
  })?;
  let mut start = prefix.to_vec();
  start.extend([0xff; 13]);
  let (mut txids, mut seen) = (Vec::new(), 0);
  tree.for_each_rev_from(&start, |k, v| {
    if !k.starts_with(prefix) {
      return Ok(false);
    }
    if seen >= offset {
      txids.push(v.to_vec());
    }
    seen += 1;
    Ok(txids.len() < limit)
  })?;
  let mut out = Vec::new();
  for txid in txids {
    if let Some(r) = get_json::<TxRecord>(t, T_TX, &txid)? {
      out.push(r);
    }
  }
  Ok((out, total))
}

/// Every Datomicals transaction, newest first.
pub fn datom_activity(config: &Config, offset: usize, limit: usize) -> Result<(Vec<TxRecord>, usize)> {
  records_rev(&read_trees(config)?, b"t", offset, limit)
}

pub fn datom_atom_activity(config: &Config, id: Id36, offset: usize, limit: usize) -> Result<(Vec<TxRecord>, usize)> {
  records_rev(&read_trees(config)?, &cat(&[b"k", &id]), offset, limit)
}

pub fn datom_address_activity(config: &Config, address: &str, offset: usize, limit: usize) -> Result<(Vec<TxRecord>, usize)> {
  records_rev(&read_trees(config)?, &cat(&[b"w", address.as_bytes(), &[0]]), offset, limit)
}

/// Names of the atomicals these records mention ({id: {name, type, subtype, number}}), so lists
/// that carry only ids can show `$ticker`, `+realm` and so on.
pub fn datom_names(config: &Config, recs: &[TxRecord]) -> Result<serde_json::Map<String, Json>> {
  let t = read_trees(config)?;
  let mut out = serde_json::Map::new();
  for r in recs {
    let ids = r
      .mint
      .iter()
      .filter_map(|m| m.id.clone())
      .chain(r.inputs.iter().chain(&r.outputs).map(|m| m.id.clone()))
      .chain(r.burned.iter().map(|b| b.id.clone()))
      .chain(r.sealed.iter().chain(&r.updated).chain(&r.events).chain(&r.payments).cloned());
    for s in ids {
      if out.contains_key(&s) {
        continue;
      }
      let Some(id) = parse_compact_id(&s) else { continue };
      if let Some(a) = atom_get(&t, &id)? {
        out.insert(s, json!({ "name": a.name, "type": a.kind, "subtype": a.subtype, "number": a.number }));
      }
    }
  }
  Ok(out)
}

pub fn datom_tx(config: &Config, txid: &str) -> Result<Option<TxRecord>> {
  get_json(&read_trees(config)?, T_TX, txid.as_bytes())
}

#[derive(Debug, Clone, Serialize)]
pub struct OutputAtoms {
  pub outpoint: String,
  pub value: u64,
  pub address: Option<String>,
  pub atomicals: Vec<Json>,
}

fn output_json(t: &Trees, outpoint: &str, u: UtxoRec) -> Result<OutputAtoms> {
  let mut atomicals = Vec::new();
  for (cid, nft, units) in &u.atoms {
    let rec = atom_get(t, &id_of(cid)?)?;
    atomicals.push(json!({
      "id": cid, "type": if *nft { "NFT" } else { "FT" }, "units": units,
      "name": rec.as_ref().and_then(|r| r.name.clone()), "subtype": rec.as_ref().and_then(|r| r.subtype.clone()),
      "number": rec.as_ref().map(|r| r.number),
    }));
  }
  Ok(OutputAtoms { outpoint: outpoint.to_string(), value: u.value, address: u.address, atomicals })
}

/// Atomicals on one output; none when it carries nothing (or is spent).
pub fn datom_utxo(config: &Config, txid: &str, vout: u32) -> Result<Option<OutputAtoms>> {
  let t = read_trees(config)?;
  let op = outpoint_str(txid, vout);
  match get_json::<UtxoRec>(&t, T_UTXO, op.as_bytes())? {
    Some(u) => Ok(Some(output_json(&t, &op, u)?)),
    None => Ok(None),
  }
}

#[derive(Debug, Clone, Serialize)]
pub struct AddressBalance {
  pub id: String,
  #[serde(rename = "type")]
  pub kind: String,
  pub name: Option<String>,
  pub subtype: Option<String>,
  pub number: u64,
  pub units: String,
  pub outputs: u32,
}

/// What an address holds: per atomical, and the outputs that carry them.
pub fn datom_address(config: &Config, address: &str) -> Result<(Vec<AddressBalance>, Vec<OutputAtoms>)> {
  let t = read_trees(config)?;
  let mut outputs = Vec::new();
  let mut bal: BTreeMap<String, (u128, u32)> = BTreeMap::new();
  for (k, _) in t.scan(T_IDX, &cat(&[b"o", address.as_bytes(), &[0]]))? {
    let op = String::from_utf8_lossy(&k[address.len() + 2..]).into_owned();
    let Some(u) = get_json::<UtxoRec>(&t, T_UTXO, op.as_bytes())? else { continue };
    for (cid, _, units) in &u.atoms {
      let e = bal.entry(cid.clone()).or_default();
      e.0 += units.parse::<u128>().unwrap_or(0);
      e.1 += 1;
    }
    outputs.push(output_json(&t, &op, u)?);
  }
  let mut balances = Vec::new();
  for (cid, (units, n)) in bal {
    let Some(rec) = atom_get(&t, &id_of(&cid)?)? else { continue };
    balances.push(AddressBalance { id: cid, kind: rec.kind, name: rec.name, subtype: rec.subtype, number: rec.number, units: units.to_string(), outputs: n });
  }
  Ok((balances, outputs))
}

/// A realm, container or ticker: its status at the tip and every candidate.
pub fn datom_name(config: &Config, kind: &str, name: &str) -> Result<Json> {
  let t = read_trees(config)?;
  let height = tip(&t)?;
  let cands = name_cands(&t, kind, name)?;
  let st = rules::name_status(&cands, height);
  let mut list = Vec::new();
  for (k, id) in &cands {
    let rec = atom_get(&t, id)?;
    list.push(json!({ "id": compact_id(id), "commit_height": k.0, "commit_tx_index": k.1, "reveal_height": rec.as_ref().map(|r| r.reveal_height), "number": rec.as_ref().map(|r| r.number) }));
  }
  let lead = match st {
    Some((_, id)) => atom_get(&t, &id)?.map(|r| summary(&t, r, height)).transpose()?,
    None => None,
  };
  let verified_at = cands.iter().min().map(|(k, _)| k.0 + rules::NAME_WINDOW);
  Ok(json!({
    "kind": kind, "name": name, "height": height,
    "status": st.map(|(s, _)| s), "id": st.map(|(_, id)| compact_id(&id)),
    "verified_at": verified_at, "atomical": lead, "candidates": list,
  }))
}

/// A subrealm (`kind` subrealm, parent a realm name) or container item (dmitem, parent a container
/// name): status, candidates with their payments, and the rule each claim matched.
pub fn datom_subname(config: &Config, kind: &str, parent_kind: &str, parent: &str, name: &str) -> Result<Json> {
  let t = read_trees(config)?;
  let height = tip(&t)?;
  let Some((_, pid)) = rules::name_status(&name_cands(&t, parent_kind, parent)?, height) else {
    return Ok(json!({ "kind": kind, "parent": parent, "name": name, "height": height, "status": null, "error": format!("no {parent_kind} named {parent}") }));
  };
  let st = subname_status(&t, kind, &pid, name, height)?;
  let mut list = Vec::new();
  for (k, c) in sub_cands(&t, kind, &pid, name)? {
    let pay = parse_compact_id(&c.id).map(|i| payment_of(&t, &i)).transpose()?.flatten();
    list.push(json!({ "id": c.id, "commit_height": k.0, "commit_tx_index": k.1, "claim": c.init.clone().unwrap_or_else(|| "payment".into()), "payment": pay, "rule": c.rule }));
  }
  // the rules a new claim would read (the parent's state now)
  let path = if kind == "subrealm" { "subrealms" } else { "dmint" };
  let rules_now = valid_rules(state_at(&t, &pid, height)?.get(path));
  Ok(json!({
    "kind": kind, "parent": parent, "parent_id": compact_id(&pid), "name": name, "height": height,
    "status": st.map(|(s, _)| s), "id": st.map(|(_, id)| compact_id(&id)),
    "candidates": list, "rules": rules_now,
  }))
}

pub fn datom_block(config: &Config, height: u64) -> Result<Option<FpRec>> {
  get_json(&read_trees(config)?, T_IDX, &k_fp(height))
}

/// The data a `dat` stored under `id`.
pub fn datom_dat(config: &Config, id: Id36) -> Result<Option<(Payment, Json)>> {
  let t = read_trees(config)?;
  let Some(p) = get_json::<Payment>(&t, T_IDX, &k_dat(&id))? else { return Ok(None) };
  let data = t.get(T_DATA, &d_dat(&id))?.and_then(|raw| rules::decode_payload(&raw).ok()).map(|v| payload_json(&v)).unwrap_or(Json::Null);
  Ok(Some((p, data)))
}

/// Atomicals on each of these outputs ("txid:vout"), for wallet UTXO lists: (compact id, units).
pub(crate) fn atoms_on(db: &store::Db, outpoints: &[&str]) -> Result<Vec<Vec<(String, String)>>> {
  let tree = db.open_tree("datom_utxo")?;
  tree
    .multi_get(outpoints)?
    .into_iter()
    .map(|hit| match hit {
      Some(raw) => Ok(serde_json::from_slice::<UtxoRec>(raw.as_ref())?.atoms.into_iter().map(|(id, _, u)| (id, u)).collect()),
      None => Ok(Vec::new()),
    })
    .collect()
}
