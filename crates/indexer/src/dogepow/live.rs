//! The live DogePoW index: follows the main index block by block from the launch height, in its own
//! trees, one atomic batch per block with undo kept for the last [`KEEP`] blocks (reorgs).
//!
//! Mainnet launches at block [`MAINNET_LAUNCH`] (SPEC §2, set 2026-12-17); `DOGEPOW_LAUNCH` overrides
//! it (`off` switches the index off).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::time::Duration;

use anyhow::{Context, Result, anyhow};
use dogeord_core::Config;
use serde::Serialize;
use serde_json::{Value, json};
use tokio::time::sleep;
use tracing::{error, info, warn};

use super::core::*;
use super::multi::*;
use crate::insc_index as ii;
use crate::store::{self, Batch, Tree};
use crate::{RpcBlock, indexer_rpc_client};

/// Blocks of undo kept; a reorg deeper than this cannot be taken back automatically.
pub const KEEP: u64 = 30;
const K_COUNTERS: &[u8] = b"counters";
const K_HASHES: &[u8] = b"hashes";
const K_LAUNCH: &[u8] = b"launch";

/// SPEC §2 LAUNCH_HEIGHT on mainnet: the first block that may be an anchor.
pub const MAINNET_LAUNCH: u64 = 6_505_000;

/// The launch height the explorer runs with: [`MAINNET_LAUNCH`], unless `DOGEPOW_LAUNCH` names
/// another block or says `off`.
pub fn launch_height() -> Option<u64> {
  match std::env::var("DOGEPOW_LAUNCH") {
    Ok(v) if v.trim().eq_ignore_ascii_case("off") => None,
    Ok(v) => v.trim().parse().ok(),
    Err(_) => Some(MAINNET_LAUNCH),
  }
}

pub(crate) struct Trees {
  pub bal: Tree,
  pub addr: Tree,
  pub seen: Tree,
  pub ev: Tree,
  pub tx: Tree,
  pub meta: Tree,
  main_meta: Tree,
}

impl Trees {
  pub fn open(db: &store::Db) -> Result<Self> {
    Ok(Trees {
      bal: db.open_tree("dogepow_bal")?,
      addr: db.open_tree("dogepow_addr")?,
      seen: db.open_tree("dogepow_seen")?,
      ev: db.open_tree("dogepow_ev")?,
      tx: db.open_tree("dogepow_tx")?,
      meta: db.open_tree("dogepow_meta")?,
      main_meta: db.open_tree("meta")?,
    })
  }
  fn all(&self) -> [&Tree; 6] {
    [&self.bal, &self.addr, &self.seen, &self.ev, &self.tx, &self.meta]
  }
}

/// Anchor block `h` (its hash, internal byte order, then its time), kept for ANCHOR_WINDOW blocks.
fn anchor_key(h: u64) -> Vec<u8> {
  [b"anchor:".as_slice(), &h.to_be_bytes()].concat()
}

fn undo_key(h: u64) -> Vec<u8> {
  [b"undo:".as_slice(), &h.to_be_bytes()].concat()
}

fn addr_key(address: &str, op: &str) -> Vec<u8> {
  format!("{address}|{op}").into_bytes()
}

fn ev_key(h: u64, i: u32) -> Vec<u8> {
  [h.to_be_bytes().as_slice(), &i.to_be_bytes()].concat()
}

// Additive multi-token key helpers (inside existing dogepow_* trees; zero schema/CF changes).
const K_TOK_COUNT: &[u8] = b"tok_count";

fn tok_meta_key(tid: u64) -> Vec<u8> {
  [b"tok:".as_slice(), &tid.to_be_bytes()].concat()
}
fn tick_meta_key(ticker: &str) -> Vec<u8> {
  format!("tick:{ticker}").into_bytes()
}
fn tok_bal_key(op: &str, tid: u64) -> Vec<u8> {
  [b"t|".as_slice(), op.as_bytes(), b"|".as_slice(), &tid.to_be_bytes()].concat()
}
fn tok_bal_prefix(op: &str) -> Vec<u8> {
  format!("t|{op}|").into_bytes()
}
fn lp_bal_key(op: &str, tid: u64) -> Vec<u8> {
  [b"l|".as_slice(), op.as_bytes(), b"|".as_slice(), &tid.to_be_bytes()].concat()
}
fn lp_bal_prefix(op: &str) -> Vec<u8> {
  format!("l|{op}|").into_bytes()
}
fn tok_addr_key(address: &str, tid: u64, op: &str) -> Vec<u8> {
  [b"t|".as_slice(), address.as_bytes(), b"|".as_slice(), &tid.to_be_bytes(), b"|".as_slice(), op.as_bytes()].concat()
}
fn tok_holder_key(tid: u64, address: &str, op: &str) -> Vec<u8> {
  [b"h|".as_slice(), &tid.to_be_bytes(), b"|".as_slice(), address.as_bytes(), b"|".as_slice(), op.as_bytes()].concat()
}
fn lp_addr_key(address: &str, tid: u64, op: &str) -> Vec<u8> {
  [b"l|".as_slice(), address.as_bytes(), b"|".as_slice(), &tid.to_be_bytes(), b"|".as_slice(), op.as_bytes()].concat()
}
fn tok_seen_key(tid: u64, h: &[u8; 32]) -> Vec<u8> {
  [b"t".as_slice(), &tid.to_be_bytes(), h.as_slice()].concat()
}
fn tok_ev_key(tid: u64, h: u64, i: u32) -> Vec<u8> {
  [b"e|".as_slice(), &tid.to_be_bytes(), &h.to_be_bytes(), &i.to_be_bytes()].concat()
}

fn bal_value(amount: u64, address: &str) -> Vec<u8> {
  [amount.to_be_bytes().as_slice(), address.as_bytes()].concat()
}

fn read_bal(v: &[u8]) -> Option<(u64, String)> {
  Some((u64::from_be_bytes(v.get(..8)?.try_into().ok()?), String::from_utf8_lossy(&v[8..]).into_owned()))
}

/// Recent (height, hash, time), oldest first.
type Hashes = VecDeque<(u64, String, u32)>;

fn load_hashes(t: &Trees) -> Result<Hashes> {
  Ok(match t.meta.get(K_HASHES)? {
    Some(v) => serde_json::from_slice(&v)?,
    None => VecDeque::new(),
  })
}

pub(crate) fn load_counters(t: &Trees) -> Result<Option<Counters>> {
  t.meta.get(K_COUNTERS)?.map(|v| -> Result<Counters> {
    let j: Value = serde_json::from_slice(&v)?;
    Counters::from_json(&j).ok_or_else(|| anyhow!("dogepow: unreadable counters"))
  }).transpose()
}

/// A block's balance changes, kept in memory until the block is written in one batch.
struct StoreLedger<'a> {
  t: &'a Trees,
  bal: HashMap<String, Option<(u64, String)>>,
  /// Address each coin read from the store was indexed under, to drop its holder entry.
  stored_addr: HashMap<String, String>,
  seen_new: HashSet<[u8; 32]>,
  tok_bal: HashMap<(u64, String), Option<(u64, String)>>,
  stored_tok_addr: HashMap<(u64, String), String>,
  lp_bal: HashMap<(u64, String), Option<(u64, String)>>,
  stored_lp_addr: HashMap<(u64, String), String>,
  tok_seen_new: HashSet<(u64, [u8; 32])>,
  tokens: BTreeMap<u64, TokenRecord>,
  tokens_dirty: BTreeSet<u64>,
  tok_count: Option<u64>,
  /// Set by a failed store read; `seen` takes `&self`, hence the cell.
  failed: RefCell<Option<anyhow::Error>>,
}

impl StoreLedger<'_> {
  fn load(&mut self, op: &str) -> Option<(u64, String)> {
    if let Some(v) = self.bal.get(op) {
      return v.clone();
    }
    match self.t.bal.get(op.as_bytes()) {
      Ok(Some(v)) => {
        let r = read_bal(&v);
        if let Some((_, a)) = &r {
          self.stored_addr.insert(op.to_string(), a.clone());
        }
        r
      }
      Ok(None) => None,
      Err(e) => {
        self.failed.borrow_mut().get_or_insert(e);
        None
      }
    }
  }
}

impl Ledger for StoreLedger<'_> {
  fn take(&mut self, op: &str) -> u64 {
    let had = self.load(op);
    if had.is_some() {
      self.bal.insert(op.to_string(), None);
    }
    had.map_or(0, |(a, _)| a)
  }
  fn add(&mut self, op: &str, amount: u64, address: &str) {
    let cur = self.load(op).map_or(0, |(a, _)| a);
    self.bal.insert(op.to_string(), Some((cur + amount, address.to_string())));
  }
  fn seen(&self, h: &[u8; 32]) -> bool {
    if self.seen_new.contains(h) {
      return true;
    }
    match self.t.seen.get(h) {
      Ok(v) => v.is_some(),
      // A failed read must fail the block (it is retried), never pass as "not claimed yet".
      Err(e) => {
        self.failed.borrow_mut().get_or_insert(e);
        true
      }
    }
  }
  fn mark_seen(&mut self, h: [u8; 32]) {
    self.seen_new.insert(h);
  }
}

impl StoreLedger<'_> {
  fn load_tok_bal(&mut self, tid: u64, op: &str) -> Option<(u64, String)> {
    let key = (tid, op.to_string());
    if let Some(v) = self.tok_bal.get(&key) {
      return v.clone();
    }
    match self.t.bal.get(tok_bal_key(op, tid)) {
      Ok(Some(v)) => {
        let r = read_bal(&v);
        if let Some((_, a)) = &r {
          self.stored_tok_addr.insert(key, a.clone());
        }
        r
      }
      Ok(None) => None,
      Err(e) => {
        self.failed.borrow_mut().get_or_insert(e);
        None
      }
    }
  }

  fn load_lp_bal(&mut self, tid: u64, op: &str) -> Option<(u64, String)> {
    let key = (tid, op.to_string());
    if let Some(v) = self.lp_bal.get(&key) {
      return v.clone();
    }
    match self.t.bal.get(lp_bal_key(op, tid)) {
      Ok(Some(v)) => {
        let r = read_bal(&v);
        if let Some((_, a)) = &r {
          self.stored_lp_addr.insert(key, a.clone());
        }
        r
      }
      Ok(None) => None,
      Err(e) => {
        self.failed.borrow_mut().get_or_insert(e);
        None
      }
    }
  }

  fn token_ids_on_outpoint(&mut self, op: &str, lp: bool) -> Vec<u64> {
    let mut ids = BTreeSet::new();
    let map = if lp { &self.lp_bal } else { &self.tok_bal };
    for ((tid, o), v) in map {
      if o == op && v.is_some() {
        ids.insert(*tid);
      }
    }
    let prefix = if lp { lp_bal_prefix(op) } else { tok_bal_prefix(op) };
    let res = self.t.bal.for_each_prefix(&prefix, |k, _| {
      if k.len() == prefix.len() + 8 {
        let tid = u64::from_be_bytes(k[prefix.len()..].try_into().unwrap());
        let key = (tid, op.to_string());
        if !map.contains_key(&key) {
          ids.insert(tid);
        }
      }
      Ok(true)
    });
    if let Err(e) = res {
      self.failed.borrow_mut().get_or_insert(e);
    }
    ids.into_iter().collect()
  }
}

impl MultiLedger for StoreLedger<'_> {
  fn has_any_token_or_lp(&mut self, inputs: &[String]) -> bool {
    for op in inputs {
      if !self.token_ids_on_outpoint(op, false).is_empty() || !self.token_ids_on_outpoint(op, true).is_empty() {
        return true;
      }
    }
    false
  }
  fn take_tokens(&mut self, op: &str) -> Vec<(u64, u64)> {
    let tids = self.token_ids_on_outpoint(op, false);
    let mut out = Vec::new();
    for tid in tids {
      if let Some((amt, _)) = self.load_tok_bal(tid, op) {
        self.tok_bal.insert((tid, op.to_string()), None);
        if amt > 0 {
          out.push((tid, amt));
        }
      }
    }
    out
  }
  fn add_token(&mut self, tid: u64, op: &str, amount: u64, address: &str) {
    if amount == 0 {
      return;
    }
    let cur = self.load_tok_bal(tid, op).map_or(0, |(a, _)| a);
    self.tok_bal.insert((tid, op.to_string()), Some((cur + amount, address.to_string())));
  }
  fn take_lp(&mut self, op: &str) -> Vec<(u64, u64)> {
    let tids = self.token_ids_on_outpoint(op, true);
    let mut out = Vec::new();
    for tid in tids {
      if let Some((amt, _)) = self.load_lp_bal(tid, op) {
        self.lp_bal.insert((tid, op.to_string()), None);
        if amt > 0 {
          out.push((tid, amt));
        }
      }
    }
    out
  }
  fn add_lp(&mut self, tid: u64, op: &str, amount: u64, address: &str) {
    if amount == 0 {
      return;
    }
    let cur = self.load_lp_bal(tid, op).map_or(0, |(a, _)| a);
    self.lp_bal.insert((tid, op.to_string()), Some((cur + amount, address.to_string())));
  }
  fn token_seen(&self, tid: u64, h: &[u8; 32]) -> bool {
    if self.tok_seen_new.contains(&(tid, *h)) {
      return true;
    }
    match self.t.seen.get(tok_seen_key(tid, h)) {
      Ok(v) => v.is_some(),
      Err(e) => {
        self.failed.borrow_mut().get_or_insert(e);
        true
      }
    }
  }
  fn mark_token_seen(&mut self, tid: u64, h: [u8; 32]) {
    self.tok_seen_new.insert((tid, h));
  }
  fn get_token(&mut self, tid: u64) -> Option<TokenRecord> {
    if let Some(t) = self.tokens.get(&tid) {
      return Some(t.clone());
    }
    match self.t.meta.get(tok_meta_key(tid)) {
      Ok(Some(v)) => match serde_json::from_slice::<TokenRecord>(&v) {
        Ok(tok) => {
          self.tokens.insert(tid, tok.clone());
          Some(tok)
        }
        Err(e) => {
          self.failed.borrow_mut().get_or_insert(e.into());
          None
        }
      },
      Ok(None) => None,
      Err(e) => {
        self.failed.borrow_mut().get_or_insert(e);
        None
      }
    }
  }
  fn get_token_by_ticker(&mut self, ticker: &str) -> Option<u64> {
    for tok in self.tokens.values() {
      if tok.ticker == ticker {
        return Some(tok.id);
      }
    }
    match self.t.meta.get(tick_meta_key(ticker)) {
      Ok(Some(v)) if v.len() == 8 => Some(u64::from_be_bytes(v.as_ref().try_into().unwrap())),
      Ok(_) => None,
      Err(e) => {
        self.failed.borrow_mut().get_or_insert(e);
        None
      }
    }
  }
  fn token_count(&mut self) -> u64 {
    if let Some(n) = self.tok_count {
      return n;
    }
    let n = match self.t.meta.get(K_TOK_COUNT) {
      Ok(Some(v)) if v.len() == 8 => u64::from_be_bytes(v.as_ref().try_into().unwrap()),
      Ok(_) => 0,
      Err(e) => {
        self.failed.borrow_mut().get_or_insert(e);
        0
      }
    };
    self.tok_count = Some(n);
    n
  }
  fn put_token(&mut self, tok: TokenRecord) {
    let cur = self.token_count();
    if tok.id > cur {
      self.tok_count = Some(tok.id);
    }
    let tid = tok.id;
    self.tokens.insert(tid, tok);
    self.tokens_dirty.insert(tid);
  }
  fn all_token_ids(&mut self) -> Vec<u64> {
    let n = self.token_count();
    (1..=n).collect()
  }
}

/// The block as the rules read it: every transaction but the coinbase.
fn txs_of(block: &RpcBlock) -> Result<Vec<(String, Vec<String>, Vec<Vec<u8>>, Vec<String>)>> {
  let mut out = Vec::new();
  for tx in &block.tx {
    if tx.vin.first().is_some_and(|v| v.coinbase.is_some()) {
      continue;
    }
    let inputs = tx
      .vin
      .iter()
      .map(|v| Ok(format!("{}:{}", v.txid.as_deref().context("input without txid")?, v.vout.context("input without vout")?)))
      .collect::<Result<Vec<_>>>()?;
    let outputs = tx
      .vout
      .iter()
      .map(|o| hex::decode(o.script_pub_key.hex.as_deref().unwrap_or("")).context("output script"))
      .collect::<Result<Vec<_>>>()?;
    let addresses = tx
      .vout
      .iter()
      .map(|o| o.script_pub_key.addresses.as_ref().and_then(|a| a.first().cloned()).unwrap_or_default())
      .collect();
    out.push((tx.txid.clone(), inputs, outputs, addresses));
  }
  Ok(out)
}

/// Apply block `h` and write it, with its undo, in one batch. Returns the number of events.
pub(crate) fn index_block(t: &Trees, p: &Params, c: &mut Counters, hashes: &mut Hashes, h: u64, block: &RpcBlock) -> Result<usize> {
  let rules = Rules { p };
  let mut next = c.clone();
  let mut hs = hashes.clone();
  hs.push_back((h, block.hash.clone(), block.time.unwrap_or(0) as u32));
  // the last KEEP blocks, for the reorg check; anchors live in the store (a week of them)
  while hs.len() as u64 > KEEP + 1 {
    hs.pop_front();
  }
  let mut this_anchor: [u8; 32] = hex::decode(&block.hash).context("block hash")?.try_into().map_err(|_| anyhow!("block hash"))?;
  this_anchor.reverse();
  // A failed anchor read must fail the block (it is retried), never pass as "anchor outside the window",
  // which would void a valid claim on this node only. A missing anchor (Ok(None)) still means "outside".
  let lookup_failed: RefCell<Option<anyhow::Error>> = RefCell::new(None);
  let lookup = |a: u64| {
    let v = match t.meta.get(anchor_key(a)) {
      Ok(v) => v?,
      Err(e) => {
        lookup_failed.borrow_mut().get_or_insert(e);
        return None;
      }
    };
    Some((v.get(..32)?.try_into().ok()?, u32::from_le_bytes(v.get(32..36)?.try_into().ok()?)))
  };
  let mut ledger = StoreLedger {
    t,
    bal: HashMap::new(),
    stored_addr: HashMap::new(),
    seen_new: HashSet::new(),
    tok_bal: HashMap::new(),
    stored_tok_addr: HashMap::new(),
    lp_bal: HashMap::new(),
    stored_lp_addr: HashMap::new(),
    tok_seen_new: HashSet::new(),
    tokens: BTreeMap::new(),
    tokens_dirty: BTreeSet::new(),
    tok_count: None,
    failed: RefCell::new(None),
  };
  let mut events: Vec<(Option<String>, Value, Vec<u64>)> = Vec::new();
  let mut bs = BlockState::new();
  for (txid, inputs, outputs, addresses) in txs_of(block)? {
    let tx = Tx { txid: &txid, coinbase: false, inputs, outputs, addresses };
    if let Some((ev, touched)) = rules.apply_tx_any(&mut next, &mut ledger, &tx, h, &mut bs, &lookup) {
      events.push((Some(txid.clone()), ev, touched));
    }
  }
  if let Some(ev) = rules.end_block(&mut next, h) {
    events.push((None, ev, Vec::new()));
  }
  for (tid, ev) in rules.end_block_tokens(&mut ledger, h) {
    events.push((None, ev, vec![tid]));
  }
  if let Some(e) = ledger.failed.into_inner() {
    return Err(e);
  }
  if let Some(e) = lookup_failed.borrow_mut().take() {
    return Err(e);
  }

  let mut b = Batch::default();
  for (op, v) in &ledger.bal {
    if let Some(old) = ledger.stored_addr.get(op) {
      b.remove(&t.addr, addr_key(old, op));
    }
    match v {
      Some((amount, address)) => {
        b.insert(&t.bal, op.as_bytes(), bal_value(*amount, address));
        if !address.is_empty() {
          b.insert(&t.addr, addr_key(address, op), amount.to_be_bytes());
        }
      }
      None => b.remove(&t.bal, op.as_bytes()),
    }
  }
  for ((tid, op), v) in &ledger.tok_bal {
    if let Some(old) = ledger.stored_tok_addr.get(&(*tid, op.clone())) {
      if !old.is_empty() {
        b.remove(&t.addr, tok_addr_key(old, *tid, op));
        b.remove(&t.addr, tok_holder_key(*tid, old, op));
      }
    }
    match v {
      Some((amount, address)) => {
        b.insert(&t.bal, tok_bal_key(op, *tid), bal_value(*amount, address));
        if !address.is_empty() {
          b.insert(&t.addr, tok_addr_key(address, *tid, op), amount.to_be_bytes());
          b.insert(&t.addr, tok_holder_key(*tid, address, op), amount.to_be_bytes());
        }
      }
      None => b.remove(&t.bal, tok_bal_key(op, *tid)),
    }
  }
  for ((tid, op), v) in &ledger.lp_bal {
    if let Some(old) = ledger.stored_lp_addr.get(&(*tid, op.clone())) {
      if !old.is_empty() {
        b.remove(&t.addr, lp_addr_key(old, *tid, op));
      }
    }
    match v {
      Some((amount, address)) => {
        b.insert(&t.bal, lp_bal_key(op, *tid), bal_value(*amount, address));
        if !address.is_empty() {
          b.insert(&t.addr, lp_addr_key(address, *tid, op), amount.to_be_bytes());
        }
      }
      None => b.remove(&t.bal, lp_bal_key(op, *tid)),
    }
  }
  for s in &ledger.seen_new {
    b.insert(&t.seen, s.as_slice(), h.to_be_bytes());
  }
  for (tid, s) in &ledger.tok_seen_new {
    b.insert(&t.seen, tok_seen_key(*tid, s), h.to_be_bytes());
  }
  for &tid in &ledger.tokens_dirty {
    if let Some(tok) = ledger.tokens.get(&tid) {
      b.insert(&t.meta, tok_meta_key(tid), serde_json::to_vec(tok)?);
      b.insert(&t.meta, tick_meta_key(&tok.ticker), tid.to_be_bytes());
    }
  }
  if let Some(n) = ledger.tok_count {
    if !ledger.tokens_dirty.is_empty() {
      b.insert(&t.meta, K_TOK_COUNT, n.to_be_bytes());
    }
  }
  for (i, (txid, ev, touched)) in events.iter().enumerate() {
    let k = ev_key(h, i as u32);
    b.insert(&t.ev, k.clone(), serde_json::to_vec(ev)?);
    if let Some(txid) = txid {
      b.insert(&t.tx, txid.as_bytes(), k.clone());
    }
    for &tid in touched {
      b.insert(&t.tx, tok_ev_key(tid, h, i as u32), k.clone());
    }
  }
  b.insert(&t.meta, K_COUNTERS, serde_json::to_vec(&next.to_json())?);
  b.insert(&t.meta, K_HASHES, serde_json::to_vec(&hs)?);
  b.insert(&t.meta, anchor_key(h), [this_anchor.as_slice(), &(block.time.unwrap_or(0) as u32).to_le_bytes()].concat());
  // the next block can anchor no further back than h + 1 - ANCHOR_WINDOW
  if h >= p.anchor_window {
    b.remove(&t.meta, anchor_key(h - p.anchor_window));
  }
  if h >= KEEP {
    b.remove(&t.meta, undo_key(h - KEEP));
  }
  let prev: Vec<(String, Option<String>, Option<String>)> = b
    .previous(&t.meta)?
    .into_iter()
    .map(|(name, k, v)| (name, Some(hex::encode(k)), v.map(hex::encode)))
    .collect();
  b.insert(&t.meta, undo_key(h), serde_json::to_vec(&prev)?);
  b.commit(&t.meta)?;
  *c = next;
  *hashes = hs;
  Ok(events.len())
}

/// Why block `h` can't be taken back: its undo record is gone (only the last [`KEEP`] are kept),
/// or `None` when the undo is stored. A failed store read is returned as the error.
pub(crate) fn undo_missing(t: &Trees, h: u64) -> Result<Option<String>> {
  Ok(match t.meta.get(undo_key(h))? {
    Some(_) => None,
    None => Some(format!(
      "dogepow: no undo for block {h}: the chain reorganized deeper than the {KEEP} blocks of undo kept. The DogePoW index is left as it is and waits; it needs a manual resync from the launch block"
    )),
  })
}

/// Take block `h` back (it must be the last one applied).
pub(crate) fn undo_block(t: &Trees, h: u64) -> Result<()> {
  let raw = t.meta.get(undo_key(h))?.with_context(|| format!("dogepow: no undo for block {h}"))?;
  let prev: Vec<(String, Option<String>, Option<String>)> = serde_json::from_slice(&raw)?;
  let mut b = Batch::default();
  for (name, k, v) in prev {
    let k = hex::decode(k.unwrap_or_default())?;
    b.put_raw(name, k, v.map(hex::decode).transpose()?);
  }
  b.remove(&t.meta, undo_key(h));
  b.commit(&t.meta)
}

fn reset(t: &Trees) -> Result<()> {
  for tree in t.all() {
    let keys: Vec<Vec<u8>> = {
      let mut ks = Vec::new();
      tree.for_each_from(b"", |k, _| {
        ks.push(k.to_vec());
        Ok(true)
      })?;
      ks
    };
    for k in keys {
      tree.remove(k)?;
    }
  }
  Ok(())
}

/// Whether the node's block at `height` is no longer the block this index applied there.
pub(crate) fn tip_replaced(hashes: &Hashes, height: u64, canonical: &str) -> bool {
  matches!(hashes.back(), Some((h, hash, _)) if *h == height && hash != canonical)
}

/// Take block `h` back after a reorg. Returns false, having logged why and waited, when it can't be
/// taken back: a reorg deeper than [`KEEP`] blocks (nothing is changed or reset; the index waits for a
/// manual resync), or a transient store error (tried again). Never ends the index task.
async fn take_back(t: &Trees, h: u64) -> Result<bool> {
  match tokio::task::block_in_place(|| undo_missing(t, h))? {
    Some(why) => {
      error!("{why}");
      sleep(Duration::from_secs(60)).await;
      Ok(false)
    }
    None => match tokio::task::block_in_place(|| undo_block(t, h)) {
      Ok(()) => Ok(true),
      Err(e) => {
        warn!("dogepow: taking block {h} back failed, trying again: {e:#}");
        sleep(Duration::from_secs(10)).await;
        Ok(false)
      }
    },
  }
}

pub async fn run_dogepow_index(config: Config) -> Result<()> {
  let Some(launch) = launch_height() else {
    info!("dogepow: switched off (DOGEPOW_LAUNCH=off), nothing to index");
    loop {
      sleep(Duration::from_secs(3600)).await;
    }
  };
  let p = Params::mainnet(launch);
  let db = ii::db_of(&config)?;
  let t = Trees::open(&db)?;
  if ii::meta_u64(&t.meta, K_LAUNCH)? != Some(launch) {
    reset(&t)?;
    t.meta.insert(K_LAUNCH, launch.to_be_bytes())?;
    info!("dogepow: indexing from launch block {launch}");
  }
  let client = indexer_rpc_client()?;
  let mut c = load_counters(&t)?.unwrap_or_else(|| Counters::new(&p));
  let mut hashes = load_hashes(&t)?;
  loop {
    let indexed = ii::meta_u64(&t.main_meta, b"indexed_height")?.unwrap_or(0);
    let h = c.height + 1;
    if h > indexed {
      // At the tip: the last block applied may itself have been replaced by another block of the
      // same height (a reorg to a chain of the same length), before any block h arrives.
      if let Some((th, _, _)) = hashes.back().cloned()
        && th == c.height
        && th >= launch
      {
        match crate::repair::fetch_block(client, &config, th).await {
          Ok(tip) if tip_replaced(&hashes, th, &tip.hash) => {
            if take_back(&t, th).await? {
              c = load_counters(&t)?.unwrap_or_else(|| Counters::new(&p));
              hashes = load_hashes(&t)?;
              warn!("dogepow: reorg at the tip, block {th} taken back");
              // the new canonical block at th is applied on the next pass (after the main index has it)
            }
            continue;
          }
          Ok(_) => {}
          Err(e) => warn!("dogepow: checking the tip block {th}: {e:#}"),
        }
      }
      sleep(Duration::from_secs(2)).await;
      continue;
    }
    let block = match crate::repair::fetch_block(client, &config, h).await {
      Ok(b) => b,
      Err(e) => {
        warn!("dogepow: block {h}: {e:#}");
        sleep(Duration::from_secs(10)).await;
        continue;
      }
    };
    if let Some((ph, phash, _)) = hashes.back()
      && *ph + 1 == h
      && block.previousblockhash.as_deref() != Some(phash.as_str())
    {
      let back = *ph;
      if take_back(&t, back).await? {
        c = load_counters(&t)?.unwrap_or_else(|| Counters::new(&p));
        hashes = load_hashes(&t)?;
        warn!("dogepow: reorg, block {back} taken back");
      }
      continue;
    }
    match tokio::task::block_in_place(|| index_block(&t, &p, &mut c, &mut hashes, h, &block)) {
      Ok(n) if n > 0 => info!("dogepow: block {h}: {n} events, {} claims so far", c.claims),
      Ok(_) => {}
      Err(e) => {
        warn!("dogepow: block {h} failed, reading it again: {e:#}");
        sleep(Duration::from_secs(10)).await;
      }
    }
  }
}

// ---------------------------------------------------------------------------
// Reading (the API)

#[derive(Debug, Serialize)]
pub struct Status {
  pub launched: bool,
  pub launch: Option<u64>,
  pub height: Option<u64>,
  pub indexed: u64,
  pub claims: u64,
  pub minted: String,
  pub burned: String,
  pub supply: String,
  pub holders: u64,
  pub coins: u64,
  pub epoch: Option<u64>,
  pub next_bits: Option<String>,
  pub next_difficulty: Option<f64>,
  pub reward: Option<String>,
  pub params: Value,
}

fn difficulty_of(bits: u32) -> f64 {
  diff1().to_f64() / bits_to_target(bits).to_f64().max(1.0)
}

fn read_trees(config: &Config) -> Result<Trees> {
  Trees::open(&ii::db_of(config)?)
}

pub fn status(config: &Config) -> Result<Status> {
  let launch = launch_height();
  let t = read_trees(config)?;
  let indexed = ii::meta_u64(&t.main_meta, b"indexed_height")?.unwrap_or(0);
  let params = launch.map(Params::mainnet);
  let c = if launch.is_some() && ii::meta_u64(&t.meta, K_LAUNCH)? == launch { load_counters(&t)? } else { None };
  let (mut coins, mut supply, mut holders, mut last) = (0u64, 0u128, 0u64, String::new());
  t.addr.for_each_from(b"", |k, v| {
    if k.first() == Some(&1) {
      return Ok(true);
    }
    let a = String::from_utf8_lossy(k.split(|b| *b == b'|').next().unwrap_or_default()).into_owned();
    if a != last {
      holders += 1;
      last = a;
    }
    let _ = v;
    Ok(true)
  })?;
  t.bal.for_each_from(b"", |k, v| {
    if k.starts_with(b"t|") || k.starts_with(b"l|") {
      return Ok(true);
    }
    coins += 1;
    supply += read_bal(v).map_or(0, |(a, _)| a as u128);
    Ok(true)
  })?;
  let bits = c.as_ref().and_then(|c| c.target_bits.last().copied()).or(params.as_ref().map(|p| target_to_bits(&p.start_target)));
  Ok(Status {
    // "launched" = a launch height is configured AND the chain has reached it (indexed >= launch).
    // "launch" stays Some(..) whenever DogePoW is switched on, so readers can tell "switched off" apart.
    launched: launch.is_some_and(|l| indexed >= l),
    launch,
    height: c.as_ref().map(|c| c.height).filter(|h| launch.is_some_and(|l| *h >= l)),
    indexed,
    claims: c.as_ref().map_or(0, |c| c.claims),
    minted: c.as_ref().map_or(0, |c| c.minted).to_string(),
    burned: c.as_ref().map_or(0, |c| c.burned).to_string(),
    supply: supply.to_string(),
    holders,
    coins,
    epoch: c.as_ref().zip(params.as_ref()).map(|(c, p)| (c.height + 1).saturating_sub(p.launch) / p.epoch),
    next_bits: bits.map(|b| format!("{b:08x}")),
    next_difficulty: bits.map(difficulty_of),
    reward: c.as_ref().zip(params.as_ref()).map(|(c, p)| Rules { p }.reward(c.claims).to_string()),
    params: json!({
      "epoch": params.as_ref().map_or(0, |p| p.epoch), "blocks_per_claim": params.as_ref().map_or(0, |p| p.blocks_per_claim),
      "max_per_block": params.as_ref().map_or(0, |p| p.max_per_block), "start_difficulty": params.as_ref().map_or(0.0, |p| difficulty_of(target_to_bits(&p.start_target))), "decimals": 8,
      "reward": params.as_ref().map_or(0, |p| p.reward).to_string(), "halving": params.as_ref().map_or(0, |p| p.halving),
      "anchor_window": params.as_ref().map_or(0, |p| p.anchor_window), "time_window": TIME_WINDOW,
    }),
  })
}

/// Target bits a miner must use for an anchor at `height` (None: before launch or not yet known).
pub fn target_for(config: &Config, height: u64) -> Result<Option<String>> {
  let Some(launch) = launch_height() else { return Ok(None) };
  let t = read_trees(config)?;
  let p = Params::mainnet(launch);
  let c = load_counters(&t)?.unwrap_or_else(|| Counters::new(&p));
  Ok(Rules { p: &p }.target_for_anchor(&c, height).map(|t| format!("{:08x}", target_to_bits(&t))))
}

#[derive(Debug, Serialize)]
pub struct Coin {
  pub outpoint: String,
  pub amount: String,
}

pub fn address(config: &Config, address: &str) -> Result<(String, Vec<Coin>)> {
  let t = read_trees(config)?;
  let mut coins = Vec::new();
  let mut total = 0u128;
  t.addr.for_each_prefix(format!("{address}|"), |k, v| {
    let op = String::from_utf8_lossy(&k[address.len() + 1..]).into_owned();
    let a = u64::from_be_bytes(v.try_into().unwrap_or([0; 8]));
    total += a as u128;
    coins.push(Coin { outpoint: op, amount: a.to_string() });
    Ok(true)
  })?;
  Ok((total.to_string(), coins))
}

pub fn output(config: &Config, txid: &str, vout: u32) -> Result<Option<(String, String)>> {
  let t = read_trees(config)?;
  Ok(t.bal.get(format!("{txid}:{vout}"))?.and_then(|v| read_bal(&v)).map(|(a, addr)| (a.to_string(), addr)))
}

/// Events newest first.
pub fn activity(config: &Config, offset: usize, limit: usize, claims_only: bool) -> Result<(Vec<Value>, usize)> {
  let t = read_trees(config)?;
  let (mut out, mut n) = (Vec::new(), 0usize);
  t.ev.for_each_rev_from(b"", |_, v| {
    let ev: Value = serde_json::from_slice(v).unwrap_or(Value::Null);
    if claims_only && ev.get("claim").is_none() {
      return Ok(true);
    }
    if n >= offset && out.len() < limit {
      out.push(ev);
    }
    n += 1;
    Ok(true)
  })?;
  Ok((out, n))
}

/// For each work hash (display hex, as a solution or claim event shows it): the block that claimed it,
/// or None while it is unclaimed (an invalid or voided claim does not use a solution up).
pub fn claimed(config: &Config, hashes: &[String]) -> Result<Vec<Option<u64>>> {
  let t = read_trees(config)?;
  hashes
    .iter()
    .map(|h| {
      let mut k: [u8; 32] = hex::decode(h)?.try_into().map_err(|_| anyhow!("not a work hash"))?;
      k.reverse();
      Ok(t.seen.get(k)?.and_then(|v| v.get(..8).map(|b| u64::from_be_bytes(b.try_into().unwrap()))))
    })
    .collect()
}

pub fn tx(config: &Config, txid: &str) -> Result<Option<Value>> {
  let t = read_trees(config)?;
  let Some(k) = t.tx.get(txid.as_bytes())? else { return Ok(None) };
  Ok(t.ev.get(k)?.and_then(|v| serde_json::from_slice(&v).ok()))
}

/// Holders by balance, largest first.
pub fn holders(config: &Config, limit: usize) -> Result<Vec<(String, String)>> {
  let t = read_trees(config)?;
  let mut by: HashMap<String, u128> = HashMap::new();
  t.addr.for_each_from(b"", |k, v| {
    if k.first() == Some(&1) {
      return Ok(true);
    }
    let a = String::from_utf8_lossy(k.split(|b| *b == b'|').next().unwrap_or_default()).into_owned();
    *by.entry(a).or_default() += u64::from_be_bytes(v.try_into().unwrap_or([0; 8])) as u128;
    Ok(true)
  })?;
  let mut v: Vec<_> = by.into_iter().collect();
  v.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
  v.truncate(limit);
  Ok(v.into_iter().map(|(a, n)| (a, n.to_string())).collect())
}

/// WORK on each outpoint (0 for none): the wallet guard keeps these coins out of plain spends.
#[allow(dead_code)]
pub(crate) fn work_on(db: &store::Db, outpoints: &[&str]) -> Result<Vec<u64>> {
  let tree = db.open_tree("dogepow_bal")?;
  Ok(tree.multi_get(outpoints)?.into_iter().map(|v| v.and_then(|v| read_bal(&v)).map_or(0, |(a, _)| a)).collect())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct OutpointToken {
  pub id: u64,
  pub ticker: Option<String>,
  pub amount: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(crate) struct OutpointAssets {
  pub work: u64,
  pub tokens: Vec<OutpointToken>,
  pub lp: Vec<OutpointToken>,
}

impl OutpointAssets {
  pub(crate) fn is_empty(&self) -> bool {
    self.work == 0 && self.tokens.is_empty() && self.lp.is_empty()
  }
}

/// All DogePoW assets (WORK, deployed tokens, and LP shares) sitting on each outpoint.
/// Used by the wallet UTXO guard so plain DOGE spends never sweep deployed tokens or LP shares.
pub(crate) fn assets_on(db: &store::Db, outpoints: &[&str]) -> Result<Vec<OutpointAssets>> {
  let bal = db.open_tree("dogepow_bal")?;
  let meta = db.open_tree("dogepow_meta")?;
  let work_vals = bal.multi_get(outpoints)?;
  let mut ticker_cache: HashMap<u64, Option<String>> = HashMap::new();
  let mut resolve_ticker = |tid: u64| -> Result<Option<String>> {
    if let Some(t) = ticker_cache.get(&tid) {
      return Ok(t.clone());
    }
    let ticker = match meta.get(tok_meta_key(tid))? {
      Some(v) => serde_json::from_slice::<TokenRecord>(&v).ok().map(|r| r.ticker),
      None => None,
    };
    ticker_cache.insert(tid, ticker.clone());
    Ok(ticker)
  };
  let mut out = Vec::with_capacity(outpoints.len());
  for (op, wv) in outpoints.iter().zip(work_vals) {
    let work = wv.and_then(|v| read_bal(&v)).map_or(0, |(a, _)| a);
    let mut tokens = Vec::new();
    let tp = tok_bal_prefix(op);
    bal.for_each_prefix(&tp, |k, v| {
      if k.len() == tp.len() + 8 {
        let tid = u64::from_be_bytes(k[tp.len()..].try_into().unwrap());
        if let Some((amt, _)) = read_bal(v) {
          if amt > 0 {
            let ticker = resolve_ticker(tid)?;
            tokens.push(OutpointToken { id: tid, ticker, amount: amt });
          }
        }
      }
      Ok(true)
    })?;
    let mut lp = Vec::new();
    let lpref = lp_bal_prefix(op);
    bal.for_each_prefix(&lpref, |k, v| {
      if k.len() == lpref.len() + 8 {
        let tid = u64::from_be_bytes(k[lpref.len()..].try_into().unwrap());
        if let Some((amt, _)) = read_bal(v) {
          if amt > 0 {
            let ticker = resolve_ticker(tid)?;
            lp.push(OutpointToken { id: tid, ticker, amount: amt });
          }
        }
      }
      Ok(true)
    })?;
    out.push(OutpointAssets { work, tokens, lp });
  }
  Ok(out)
}

// ---------------------------------------------------------------------------
// Multi-token API reads

fn load_token(t: &Trees, tid: u64) -> Result<Option<TokenRecord>> {
  Ok(match t.meta.get(tok_meta_key(tid))? {
    Some(v) => Some(serde_json::from_slice(&v)?),
    None => None,
  })
}

fn resolve_token_id(t: &Trees, id_or_ticker: &str) -> Result<Option<u64>> {
  let s = id_or_ticker.trim();
  if s == "0" || s.eq_ignore_ascii_case("WORK") {
    return Ok(Some(0));
  }
  if let Ok(n) = s.parse::<u64>() {
    if n >= 1 && t.meta.get(tok_meta_key(n))?.is_some() {
      return Ok(Some(n));
    }
    return Ok(None);
  }
  let up = s.to_ascii_uppercase();
  Ok(match t.meta.get(tick_meta_key(&up))? {
    Some(v) if v.len() == 8 => Some(u64::from_be_bytes(v.as_ref().try_into().unwrap())),
    _ => None,
  })
}

fn count_token_holders(t: &Trees, tid: u64) -> Result<u64> {
  let prefix = [b"h|".as_slice(), &tid.to_be_bytes(), b"|".as_slice()].concat();
  let mut count = 0u64;
  let mut last = String::new();
  t.addr.for_each_prefix(&prefix, |k, _| {
    let rest = &k[prefix.len()..];
    let a = String::from_utf8_lossy(rest.split(|b| *b == b'|').next().unwrap_or_default()).into_owned();
    if a != last {
      count += 1;
      last = a;
    }
    Ok(true)
  })?;
  Ok(count)
}

fn token_api_json(tok: &TokenRecord, holders: u64) -> Value {
  let bits = tok.target_bits.last().copied().unwrap_or(0);
  let target = bits_to_target(bits);
  let supply = tok.minted.saturating_sub(tok.burned);
  let price_work = if tok.pool_open && tok.pool_token > 0 {
    let w = tok.pool_work as f64 / 1e8;
    let k = tok.pool_token as f64 / 10f64.powi(tok.divisibility as i32);
    if k > 0.0 { Some(w / k) } else { None }
  } else {
    None
  };
  json!({
    "id": tok.id,
    "ticker": tok.ticker,
    "divisibility": tok.divisibility,
    "perClaim": tok.per_claim.to_string(),
    "maxClaims": tok.max_claims,
    "claims": tok.claims,
    "minted": tok.minted.to_string(),
    "burned": tok.burned.to_string(),
    "supply": supply.to_string(),
    "holders": holders,
    "startDifficulty": tok.start_difficulty,
    "difficulty": difficulty_of(bits),
    "targetHex": target.to_hex256(),
    "compactBits": format!("{bits:08x}"),
    "halvingClaims": tok.halving_claims,
    "claimWork": tok.claim_work.to_string(),
    "deployHeight": tok.deploy_height,
    "deployTxid": tok.deploy_txid,
    "deployCost": tok.deploy_cost.to_string(),
    "pool": {
      "open": tok.pool_open,
      "workReserve": tok.pool_work.to_string(),
      "tokenReserve": tok.pool_token.to_string(),
      "lpTotal": tok.lp_total.to_string(),
      "lockedLp": tok.locked_lp.to_string(),
      "mintedToPool": tok.pool_minted.to_string(),
      "feeBps": 100,
      "priceWork": price_work,
    }
  })
}

fn work_api_json(config: &Config) -> Result<Value> {
  let s = status(config)?;
  let bits = s.next_bits.as_deref().and_then(|h| u32::from_str_radix(h, 16).ok()).unwrap_or(0);
  let target = bits_to_target(bits);
  let launch = s.launch.unwrap_or(0);
  let p = Params::mainnet(launch);
  Ok(json!({
    "id": 0,
    "ticker": "WORK",
    "divisibility": 8,
    "perClaim": p.reward.to_string(),
    "maxClaims": 0,
    "claims": s.claims,
    "minted": s.minted,
    "burned": s.burned,
    "supply": s.supply,
    "holders": s.holders,
    "startDifficulty": 1_000_000u64,
    "difficulty": s.next_difficulty.unwrap_or(0.0),
    "targetHex": target.to_hex256(),
    "compactBits": format!("{bits:08x}"),
    "halvingClaims": p.halving,
    "claimWork": "0",
    "deployHeight": launch,
    "deployTxid": Value::Null,
    "deployCost": "0",
    "pool": {
      "open": false,
      "workReserve": "0",
      "tokenReserve": "0",
      "lpTotal": "0",
      "lockedLp": "0",
      "feeBps": 100,
      "priceWork": Value::Null,
    }
  }))
}

pub fn tokens(config: &Config, q: Option<&str>, sort: &str, limit: usize, offset: usize) -> Result<(Vec<Value>, usize)> {
  let t = read_trees(config)?;
  let count = match t.meta.get(K_TOK_COUNT)? {
    Some(v) if v.len() == 8 => u64::from_be_bytes(v.as_ref().try_into().unwrap()),
    _ => 0,
  };
  let q_up = q.map(|s| s.trim().to_ascii_uppercase()).filter(|s| !s.is_empty());
  let mut rows: Vec<(TokenRecord, u64)> = Vec::new();
  for tid in 1..=count {
    let Some(tok) = load_token(&t, tid)? else { continue };
    if let Some(ref pat) = q_up {
      if !tok.ticker.contains(pat.as_str()) && tok.id.to_string() != *pat {
        continue;
      }
    }
    let h = count_token_holders(&t, tid)?;
    rows.push((tok, h));
  }
  match sort {
    "newest" => rows.sort_by(|a, b| b.0.deploy_height.cmp(&a.0.deploy_height).then(b.0.id.cmp(&a.0.id))),
    "oldest" => rows.sort_by(|a, b| a.0.deploy_height.cmp(&b.0.deploy_height).then(a.0.id.cmp(&b.0.id))),
    "claims" => rows.sort_by(|a, b| b.0.claims.cmp(&a.0.claims).then(a.0.id.cmp(&b.0.id))),
    "progress" => rows.sort_by(|a, b| {
      let pa = if a.0.max_claims > 0 { a.0.claims as f64 / a.0.max_claims as f64 } else { 0.0 };
      let pb = if b.0.max_claims > 0 { b.0.claims as f64 / b.0.max_claims as f64 } else { 0.0 };
      pb.partial_cmp(&pa).unwrap_or(std::cmp::Ordering::Equal).then(a.0.id.cmp(&b.0.id))
    }),
    _ => rows.sort_by(|a, b| b.1.cmp(&a.1).then(b.0.claims.cmp(&a.0.claims)).then(a.0.id.cmp(&b.0.id))),
  }
  let total = rows.len();
  let page = rows.into_iter().skip(offset).take(limit).map(|(tok, h)| token_api_json(&tok, h)).collect();
  Ok((page, total))
}

pub fn token(config: &Config, id_or_ticker: &str) -> Result<Option<Value>> {
  let t = read_trees(config)?;
  let Some(tid) = resolve_token_id(&t, id_or_ticker)? else { return Ok(None) };
  if tid == 0 {
    return Ok(Some(work_api_json(config)?));
  }
  let Some(tok) = load_token(&t, tid)? else { return Ok(None) };
  let h = count_token_holders(&t, tid)?;
  Ok(Some(token_api_json(&tok, h)))
}

pub fn token_holders(config: &Config, id_or_ticker: &str, limit: usize, offset: usize) -> Result<Option<(Vec<(String, String)>, usize)>> {
  let t = read_trees(config)?;
  let Some(tid) = resolve_token_id(&t, id_or_ticker)? else { return Ok(None) };
  if tid == 0 {
    let mut by: HashMap<String, u128> = HashMap::new();
    t.addr.for_each_from(b"", |k, v| {
      if k.first() == Some(&1) {
        return Ok(true);
      }
      let a = String::from_utf8_lossy(k.split(|b| *b == b'|').next().unwrap_or_default()).into_owned();
      *by.entry(a).or_default() += u64::from_be_bytes(v.try_into().unwrap_or([0; 8])) as u128;
      Ok(true)
    })?;
    let mut v: Vec<_> = by.into_iter().collect();
    v.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    let total = v.len();
    let page = v.into_iter().skip(offset).take(limit).map(|(a, n)| (a, n.to_string())).collect();
    return Ok(Some((page, total)));
  }
  let prefix = [b"h|".as_slice(), &tid.to_be_bytes(), b"|".as_slice()].concat();
  let mut by: HashMap<String, u128> = HashMap::new();
  t.addr.for_each_prefix(&prefix, |k, v| {
    let rest = &k[prefix.len()..];
    let a = String::from_utf8_lossy(rest.split(|b| *b == b'|').next().unwrap_or_default()).into_owned();
    *by.entry(a).or_default() += u64::from_be_bytes(v.try_into().unwrap_or([0; 8])) as u128;
    Ok(true)
  })?;
  let mut v: Vec<_> = by.into_iter().collect();
  v.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
  let total = v.len();
  let page = v.into_iter().skip(offset).take(limit).map(|(a, n)| (a, n.to_string())).collect();
  Ok(Some((page, total)))
}

pub fn token_activity(config: &Config, id_or_ticker: &str, limit: usize, offset: usize) -> Result<Option<(Vec<Value>, usize)>> {
  let t = read_trees(config)?;
  let Some(tid) = resolve_token_id(&t, id_or_ticker)? else { return Ok(None) };
  if tid == 0 {
    return Ok(Some(activity(config, offset, limit, false)?));
  }
  let prefix = [b"e|".as_slice(), &tid.to_be_bytes()].concat();
  let mut keys: Vec<Vec<u8>> = Vec::new();
  t.tx.for_each_prefix(&prefix, |_, v| {
    keys.push(v.to_vec());
    Ok(true)
  })?;
  keys.reverse();
  let total = keys.len();
  let mut out = Vec::new();
  for k in keys.into_iter().skip(offset).take(limit) {
    if let Some(raw) = t.ev.get(&k)? {
      out.push(serde_json::from_slice(&raw).unwrap_or(Value::Null));
    }
  }
  Ok(Some((out, total)))
}

pub fn token_target(config: &Config, id_or_ticker: &str, height: u64) -> Result<Option<Value>> {
  let Some(launch) = launch_height() else { return Ok(None) };
  let t = read_trees(config)?;
  let Some(tid) = resolve_token_id(&t, id_or_ticker)? else { return Ok(None) };
  let p = Params::mainnet(launch);
  let rules = Rules { p: &p };
  let (ticker, bits, claim_work) = if tid == 0 {
    let c = load_counters(&t)?.unwrap_or_else(|| Counters::new(&p));
    let Some(target) = rules.target_for_anchor(&c, height) else { return Ok(None) };
    ("WORK".to_string(), target_to_bits(&target), 0u64)
  } else {
    let Some(tok) = load_token(&t, tid)? else { return Ok(None) };
    let Some(target) = rules.tok_target_for_anchor(&tok, height) else { return Ok(None) };
    (tok.ticker, target_to_bits(&target), tok.claim_work)
  };
  let target = bits_to_target(bits);
  let (anchor_hash, anchor_time) = match t.meta.get(anchor_key(height))? {
    Some(v) if v.len() >= 36 => {
      let mut h: [u8; 32] = v[..32].try_into().unwrap();
      h.reverse();
      let tm = u32::from_le_bytes(v[32..36].try_into().unwrap());
      (Some(hex::encode(h)), Some(tm))
    }
    _ => (None, None),
  };
  Ok(Some(json!({
    "tokenId": tid,
    "ticker": ticker,
    "height": height,
    "difficulty": difficulty_of(bits),
    "targetHex": target.to_hex256(),
    "compactBits": format!("{bits:08x}"),
    "anchorHeight": height,
    "anchorHash": anchor_hash,
    "anchorTime": anchor_time,
    "claimWork": claim_work.to_string(),
    "claimsInBlock": 0,
    "maxPerBlock": p.max_per_block,
  })))
}

pub fn address_assets(config: &Config, address: &str) -> Result<(Vec<Value>, Vec<Value>)> {
  let t = read_trees(config)?;
  let t_prefix = format!("t|{address}|").into_bytes();
  let mut by_tok: BTreeMap<u64, (u128, Vec<Value>)> = BTreeMap::new();
  t.addr.for_each_prefix(&t_prefix, |k, v| {
    if k.len() >= t_prefix.len() + 8 {
      let tid = u64::from_be_bytes(k[t_prefix.len()..t_prefix.len() + 8].try_into().unwrap());
      let amt = u64::from_be_bytes(v.try_into().unwrap_or([0; 8]));
      if amt > 0 {
        let entry = by_tok.entry(tid).or_insert_with(|| (0, Vec::new()));
        entry.0 += amt as u128;
        if k.len() > t_prefix.len() + 9 && k[t_prefix.len() + 8] == b'|' {
          let op = String::from_utf8_lossy(&k[t_prefix.len() + 9..]).into_owned();
          entry.1.push(json!({ "outpoint": op, "amount": amt.to_string() }));
        }
      }
    }
    Ok(true)
  })?;
  let mut tokens_out = Vec::new();
  for (tid, (bal, coins)) in by_tok {
    if bal == 0 { continue; }
    let tok = load_token(&t, tid)?;
    tokens_out.push(json!({
      "id": tid,
      "ticker": tok.as_ref().map(|x| x.ticker.as_str()).unwrap_or(""),
      "divisibility": tok.as_ref().map(|x| x.divisibility).unwrap_or(0),
      "balance": bal.to_string(),
      "coins": coins,
    }));
  }
  let l_prefix = format!("l|{address}|").into_bytes();
  let mut by_lp: BTreeMap<u64, (u128, Vec<Value>)> = BTreeMap::new();
  t.addr.for_each_prefix(&l_prefix, |k, v| {
    if k.len() >= l_prefix.len() + 8 {
      let tid = u64::from_be_bytes(k[l_prefix.len()..l_prefix.len() + 8].try_into().unwrap());
      let amt = u64::from_be_bytes(v.try_into().unwrap_or([0; 8]));
      if amt > 0 {
        let entry = by_lp.entry(tid).or_insert_with(|| (0, Vec::new()));
        entry.0 += amt as u128;
        if k.len() > l_prefix.len() + 9 && k[l_prefix.len() + 8] == b'|' {
          let op = String::from_utf8_lossy(&k[l_prefix.len() + 9..]).into_owned();
          entry.1.push(json!({ "outpoint": op, "amount": amt.to_string() }));
        }
      }
    }
    Ok(true)
  })?;
  let mut lp_out = Vec::new();
  for (tid, (bal, coins)) in by_lp {
    if bal == 0 { continue; }
    let tok = load_token(&t, tid)?;
    lp_out.push(json!({
      "tokenId": tid,
      "ticker": tok.as_ref().map(|x| x.ticker.as_str()).unwrap_or(""),
      "balance": bal.to_string(),
      "coins": coins,
    }));
  }
  Ok((tokens_out, lp_out))
}

pub fn output_assets(config: &Config, txid: &str, vout: u32) -> Result<(Vec<Value>, Vec<Value>)> {
  let t = read_trees(config)?;
  let op = format!("{txid}:{vout}");
  let tp = tok_bal_prefix(&op);
  let mut tokens_out = Vec::new();
  t.bal.for_each_prefix(&tp, |k, v| {
    if k.len() == tp.len() + 8 {
      let tid = u64::from_be_bytes(k[tp.len()..].try_into().unwrap());
      if let Some((amt, _)) = read_bal(v) {
        if amt > 0 {
          let tok = load_token(&t, tid)?;
          tokens_out.push(json!({
            "id": tid,
            "ticker": tok.as_ref().map(|x| x.ticker.as_str()).unwrap_or(""),
            "divisibility": tok.as_ref().map(|x| x.divisibility).unwrap_or(0),
            "balance": amt.to_string(),
          }));
        }
      }
    }
    Ok(true)
  })?;
  let lp = lp_bal_prefix(&op);
  let mut lp_out = Vec::new();
  t.bal.for_each_prefix(&lp, |k, v| {
    if k.len() == lp.len() + 8 {
      let tid = u64::from_be_bytes(k[lp.len()..].try_into().unwrap());
      if let Some((amt, _)) = read_bal(v) {
        if amt > 0 {
          let tok = load_token(&t, tid)?;
          lp_out.push(json!({
            "tokenId": tid,
            "ticker": tok.as_ref().map(|x| x.ticker.as_str()).unwrap_or(""),
            "balance": amt.to_string(),
          }));
        }
      }
    }
    Ok(true)
  })?;
  Ok((tokens_out, lp_out))
}
