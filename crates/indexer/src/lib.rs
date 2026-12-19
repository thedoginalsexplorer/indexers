mod store;
mod insc_index;
mod dns;
mod handles;
mod ext_pict;
pub mod priority;
mod tap;
mod repair;
mod renumber;
mod drc20_replay;
mod ord_fields;
mod provenance;
pub use provenance::{
  GalleryItem, OrdProperties, PROVENANCE_TABS, ProvenanceEntry, ProvenanceLists, cbor_to_json, decode_properties, listed_inscriptions,
  ord_properties, provenance_lists,
};
pub use ord_fields::{OrdFieldsBackfill, ord_fields_backfill_done, ord_fields_backfill_status, run_ord_fields_backfill};
mod dfeed;
pub mod dalkanes;
pub mod datomicals;
pub mod bones;
pub mod dogepow;
mod dunes;
mod dune_replay;
pub mod bootstrap;

pub use dns::{
  ClaimEntry, DnsConfigView, DnsListed, DnsName, DnsNameView, DnsPage, DnsRecords, DnsRole, DnsStatus, DnsSupply, dns_claims,
  FEATURED_NAMESPACES, dns_featured, dns_get, dns_list, dns_view, dns_names_of, dns_namespaces, dns_primary, dns_role, dns_status, dns_supply, normalize_name,
  run_dns_index,
};

pub use handles::{
  AtOp, HANDLE_MAX_LEN, HandleConfigView, HandleListed, HandlePage, HandleRole, HandleView, HandlesStatus, handle_claims, handle_confusable, handle_get, handle_primary, handle_view,
  EMOJI_BUCKET, EXTENDED_BUCKET, handle_in_spec, handle_is_emoji, handle_role, handles_get_many, handles_list, handles_of, handles_status, normalize_handle, parse_at_op, run_handles_index,
};

pub use repair::{inscription_repair_done, run_inscription_repair};
pub use renumber::{renumber_done, run_renumber};
pub use drc20_replay::{
  drc20_replay_done, drc20_replay_done_cached, drc20_replay_progress, drc20_servable_cached, pause_drc20_replay,
  run_drc20_replay,
};
pub use dune_replay::{DuneReplayStatus, dune_replay_failed, dune_replay_status, dunes_rebuilt, run_dune_replay};
pub use dunes::{Entry as DuneProtocolEntry, dune_entries, dune_entry, dune_holders_built, dune_number, format_id as format_dune_id};
pub use dalkanes::run_dalkanes_index;
pub use datomicals::run_datomicals_index;
pub use bones::run_bones_index;
pub use dogepow::run_dogepow_index;
pub use dfeed::{DfRecord, DfeedStatus, dfeed_by_account, dfeed_by_inscription, dfeed_by_txid, dfeed_pointing_at, dfeed_records, dfeed_status, run_dfeed_index};

pub use tap::{
  TAP_KINDS, TapHolder, TapScope, TapStatus, TapToken, run_tap_sync, tap_account, tap_activity, tap_holders, tap_status, tap_tick_key,
  tap_token, tap_tokens,
};

pub use insc_index::{
  Genesis, InscriptionPage, KIND_NAMES, ListedInscription, NumberingStatus, backfill_inscription_seq, inscription_genesis,
  inscription_id_by_number, inscription_seq_backfill_done, kind_index, kind_names, list_inscriptions, numbering_status,
  kinds_of, run_inscription_numbering,
};

use crate::store::IVec as IVecOwned;

use anyhow::{Context, Result, anyhow, bail};
use once_cell::sync::Lazy;
use rayon::prelude::*;
use reqwest::Client;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use dogeord_core::{Config, StatusResponse};
use std::collections::HashMap;
use std::collections::HashSet;
use std::collections::VecDeque;
use std::collections::hash_map::Entry as HashEntry;
use std::str;
use std::sync::Arc;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};
use std::time::Instant;
use tokio::sync::{RwLock, watch};
use tokio::task::JoinSet;
use tokio::time::{Duration, sleep};
use tracing::{debug, info, warn};

/// Phase timers, to establish which part of the sequential indexing path is
/// actually hot before trying to parallelise anything. Nanoseconds, reset each
/// time they are reported.
/// Bytes written per tree, to find what is actually generating index volume.
static BYTES_PARTIAL_CHAIN: AtomicU64 = AtomicU64::new(0);
static BYTES_CONTENT: AtomicU64 = AtomicU64::new(0);
static BYTES_UNDO: AtomicU64 = AtomicU64::new(0);

/// Time inside the per-input prefix scan of inscriptions_by_outpoint, and how
/// many such scans were issued. Split out of the inputs phase because it is the
/// one operation performed per transaction input that is an iterator seek
/// rather than a point lookup.
static SCAN_NS: AtomicU64 = AtomicU64::new(0);
static SCAN_COUNT: AtomicU64 = AtomicU64::new(0);

/// The read that UndoRecorder performs before every write, to capture the
/// value it would need to restore on rollback.
static UNDO_READ_NS: AtomicU64 = AtomicU64::new(0);
static UNDO_READ_COUNT: AtomicU64 = AtomicU64::new(0);
/// The actual store writes.
static STORE_WRITE_NS: AtomicU64 = AtomicU64::new(0);
static STORE_WRITE_COUNT: AtomicU64 = AtomicU64::new(0);

static PHASE_INPUTS_NS: AtomicU64 = AtomicU64::new(0);
static PHASE_SCRIPT_NS: AtomicU64 = AtomicU64::new(0);
static PHASE_OUTPUTS_NS: AtomicU64 = AtomicU64::new(0);
static PHASE_COMMIT_NS: AtomicU64 = AtomicU64::new(0);

static DRC20_PROTOCOL: Lazy<String> = Lazy::new(|| "drc-20".to_string());

#[derive(Debug, Clone)]
pub struct SharedState {
  inner: Arc<RwLock<IndexerState>>,
}

#[derive(Debug, Clone)]
struct IndexerState {
  network: String,
  protocol_start_height: u64,
  chain_tip: u64,
  indexed_height: u64,
  indexing: bool,
  db_path: String,
}

#[derive(Debug, Serialize, Deserialize)]
struct UtxoRecord {
  satoshis: u64,
  address: String,
}

#[derive(Debug, Serialize, Deserialize, Clone)]
pub struct InscriptionRecord {
  pub id: String,
  pub txid: String,
  pub vout: u32,
  pub offset: u64,
  pub satoshis: u64,
  /// MIME type as declared in the envelope. May be empty: delegate-only
  /// inscriptions and some text claims leave content type unset. Callers must
  /// not treat empty as "missing inscription".
  pub content_type: String,
  pub address: String,
  /// When set, content endpoints should serve the content of this inscription
  /// instead. Binary encoding is the 32-byte txid (display-reversed) plus an
  /// optional little-endian index; stored here as the usual `txid iN` string.
  #[serde(default)]
  pub delegate: Option<String>,
}

#[derive(Debug, Serialize, Deserialize, Clone)]
pub struct InscriptionContentRecord {
  /// Declared MIME; empty string when the envelope omitted it. Never filtered
  /// by allow-list - any declared type (or none) is stored as-is so clients
  /// can decide how to render.
  pub content_type: String,
  pub body: Vec<u8>,
  #[serde(default)]
  pub delegate: Option<String>,
}

#[derive(Debug, Serialize, Deserialize, Clone)]
struct Drc20TokenInfo {
  tick: String,
  supply: u128,
  minted: u128,
  limit_per_mint: u128,
  decimals: u8,
}

#[derive(Debug, Serialize, Deserialize, Clone)]
struct Drc20Balance {
  tick: String,
  overall: u128,
  transferable: u128,
}

#[derive(Debug, Serialize, Deserialize, Clone)]
struct Drc20Transferable {
  inscription_id: String,
  tick: String,
  amount: u128,
  owner: String,
}

#[derive(Debug, Serialize, Deserialize, Clone)]
pub struct Drc20Holding {
  pub tick: String,
  pub available: String,
  pub transferable: String,
  pub total: String,
  /// Amounts above are raw integers scaled by 10^decimals.
  #[serde(default)]
  pub decimals: u8,
}

/// A claimed dogemap: inscription content of the form `<block number>.dogemap`.
///
/// `number` is the Dogecoin block being claimed. `owner` tracks the address
/// currently holding the claiming inscription and is updated whenever that
/// inscription moves, so it is current rather than the original minter.
/// `block_height` / `block_time` record where the claim was made, not where
/// the claimed block is.
#[derive(Debug, Serialize, Deserialize, Clone)]
pub struct DogemapEntry {
  pub number: u64,
  pub inscription_id: String,
  pub txid: String,
  pub owner: String,
  pub block_height: u64,
  pub block_time: u64,
}

/// Suffix identifying a dogemap claim.
pub const DOGEMAP_SUFFIX: &str = "dogemap";

/// Parses `<number>.dogemap` out of inscription content.
///
/// Deliberately strict, because a claim that parses here becomes a permanent
/// first-come-wins allocation:
///
/// - the suffix is matched case-insensitively (`123.DOGEMAP` is valid, matching
///   how bitmap-style claims are treated elsewhere)
/// - surrounding whitespace is ignored, since inscribers frequently include a
///   trailing newline
/// - leading zeros are rejected: `007.dogemap` and `7.dogemap` would otherwise
///   be two distinct texts claiming one block
/// - a leading `+`, or any other numeric decoration, is rejected for the same
///   reason (`u64::from_str` would otherwise accept `+7`)
///
/// Content type is intentionally NOT checked. Dogemap inscriptions are made
/// with a variety of text mime types and no type at all, so filtering on it
/// would silently drop valid claims.
fn parse_dogemap_number(body: &[u8]) -> Option<u64> {
  let text = std::str::from_utf8(body).ok()?.trim();

  let (number_part, suffix) = text.rsplit_once('.')?;
  if !suffix.eq_ignore_ascii_case(DOGEMAP_SUFFIX) {
    return None;
  }

  let number_str = number_part.trim();
  if number_str.is_empty() || !number_str.bytes().all(|b| b.is_ascii_digit()) {
    return None;
  }
  // "0" is legitimate (the genesis block); "01" is not.
  if number_str.len() > 1 && number_str.starts_with('0') {
    return None;
  }

  number_str.parse::<u64>().ok()
}

/// Index key for the per-owner dogemap listing.
///
/// The number is zero-padded so the key sorts numerically within an address,
/// which lets the address listing be served by an ordered range scan.
fn dogemap_address_key(address: &str, number: u64) -> String {
  format!("{}|{:020}", address, number)
}

/// Records a dogemap claim, if it is valid.
///
/// Returns whether the claim was taken. Two rules decide that:
///
/// 1. A block that does not exist yet cannot be claimed. Without this check a
///    single inscription could claim an arbitrarily large number and squat a
///    block years before it is mined.
/// 2. First claim wins, permanently. Ordering is the order blocks and
///    transactions are indexed in, which is consensus order, so this is
///    deterministic across reindexes.
///
/// Every write goes through the UndoRecorder, so a reorg that removes the
/// claiming transaction also releases the number for re-claiming.
#[allow(clippy::too_many_arguments)]
fn apply_dogemap_claim_with_undo(
  dogemap_by_number: &store::Tree,
  dogemap_by_inscription: &store::Tree,
  dogemap_by_address: &store::Tree,
  number: u64,
  inscription_id: &str,
  txid: &str,
  owner: &str,
  height: u64,
  block_time: u64,
  undo: &mut UndoRecorder,
) -> Result<bool> {
  if number > height {
    return Ok(false);
  }

  let number_key = encode_u64(number);
  if dogemap_by_number.get(number_key)?.is_some() {
    return Ok(false);
  }

  let entry = DogemapEntry {
    number,
    inscription_id: inscription_id.to_string(),
    txid: txid.to_string(),
    owner: owner.to_string(),
    block_height: height,
    block_time,
  };

  undo.insert(
    "dogemap_by_number",
    dogemap_by_number,
    &number_key,
    bincode::serialize(&entry)?,
  )?;
  undo.insert(
    "dogemap_by_inscription",
    dogemap_by_inscription,
    inscription_id.as_bytes(),
    number_key.to_vec(),
  )?;
  if !owner.is_empty() {
    undo.insert(
      "dogemap_by_address",
      dogemap_by_address,
      dogemap_address_key(owner, number).as_bytes(),
      Vec::<u8>::new(),
    )?;
  }

  Ok(true)
}

/// Re-points a dogemap at its new owner when the claiming inscription moves.
///
/// Ownership of a dogemap is ownership of the inscription that claimed it, so
/// this must run on every move of an inscription that holds a claim - otherwise
/// the index would keep reporting the original minter forever.
fn move_dogemap_owner_with_undo(
  dogemap_by_number: &store::Tree,
  dogemap_by_inscription: &store::Tree,
  dogemap_by_address: &store::Tree,
  inscription_id: &str,
  new_owner: &str,
  undo: &mut UndoRecorder,
) -> Result<()> {
  let Some(number_key) = dogemap_by_inscription.get(inscription_id.as_bytes())? else {
    return Ok(());
  };
  let Some(raw) = dogemap_by_number.get(&number_key)? else {
    return Ok(());
  };

  let mut entry: DogemapEntry =
    bincode::deserialize(raw.as_ref()).context("decode dogemap entry")?;
  if entry.owner == new_owner {
    return Ok(());
  }

  if !entry.owner.is_empty() {
    undo.remove(
      "dogemap_by_address",
      dogemap_by_address,
      dogemap_address_key(&entry.owner, entry.number).as_bytes(),
    )?;
  }

  entry.owner = new_owner.to_string();
  undo.insert(
    "dogemap_by_number",
    dogemap_by_number,
    &number_key,
    bincode::serialize(&entry)?,
  )?;

  if !new_owner.is_empty() {
    undo.insert(
      "dogemap_by_address",
      dogemap_by_address,
      dogemap_address_key(new_owner, entry.number).as_bytes(),
      Vec::<u8>::new(),
    )?;
  }

  Ok(())
}

#[derive(Debug, Clone)]
struct CarriedInscription {
  id: String,
  absolute_offset: u64,
  content_type: String,
  delegate: Option<String>,
}

#[derive(Debug)]
enum Drc20Action {
  Deploy {
    tick: String,
    max_supply: String,
    mint_limit: Option<String>,
    decimals: Option<String>,
  },
  Mint {
    tick: String,
    amount: String,
  },
  TransferInscribe {
    tick: String,
    amount: String,
  },
}

impl SharedState {
  pub fn new() -> Self {
    Self {
      inner: Arc::new(RwLock::new(IndexerState {
        network: "unknown".to_string(),
        protocol_start_height: 0,
        chain_tip: 0,
        indexed_height: 0,
        indexing: false,
        db_path: String::new(),
      })),
    }
  }

  pub async fn status(&self) -> StatusResponse {
    let s = self.inner.read().await;
    let lag = s.chain_tip.saturating_sub(s.indexed_height);
    let remaining_blocks = lag;
    let done = s
      .indexed_height
      .saturating_sub(s.protocol_start_height)
      .saturating_add(1);
    let total = s
      .chain_tip
      .saturating_sub(s.protocol_start_height)
      .saturating_add(1)
      .max(1);
    let progress_percent = (done as f64 / total as f64 * 100.0).clamp(0.0, 100.0);
    let phase = if lag == 0 {
      "realtime".to_string()
    } else {
      "backfill".to_string()
    };

    StatusResponse {
      network: s.network.clone(),
      protocol_start_height: s.protocol_start_height,
      chain_tip: s.chain_tip,
      indexed_height: s.indexed_height,
      remaining_blocks,
      progress_percent,
      phase,
      lag,
      indexing: s.indexing,
      db_path: s.db_path.clone(),
    }
  }

  async fn set_network(&self, network: String) {
    self.inner.write().await.network = network;
  }

  async fn set_protocol_start_height(&self, h: u64) {
    self.inner.write().await.protocol_start_height = h;
  }

  async fn set_tip(&self, tip: u64) {
    self.inner.write().await.chain_tip = tip;
  }

  async fn set_indexed_height(&self, h: u64) {
    self.inner.write().await.indexed_height = h;
  }

  async fn set_indexing(&self, v: bool) {
    self.inner.write().await.indexing = v;
  }

  async fn set_db_path(&self, p: String) {
    self.inner.write().await.db_path = p;
  }
}

#[derive(Debug, Deserialize)]
struct JsonRpcResponse<T> {
  result: Option<T>,
  error: Option<JsonRpcError>,
}

#[derive(Debug, Deserialize)]
struct JsonRpcError {
  message: String,
}

#[derive(Debug, Deserialize)]
struct BlockchainInfo {
  chain: String,
  blocks: u64,
}

#[derive(Debug, Serialize)]
struct JsonRpcRequest<'a> {
  jsonrpc: &'static str,
  id: &'static str,
  method: &'a str,
  params: serde_json::Value,
}

#[derive(Debug, Deserialize)]
struct RpcBlock {
  hash: String,
  previousblockhash: Option<String>,
  /// Full transactions, fetched with `getblock <hash> 2`.
  ///
  /// This was previously `Vec<String>` (txids from verbosity 1), with a
  /// follow-up `getrawtransaction` per transaction. That cost 1+N round trips
  /// per block and left the indexer waiting on RPC rather than working:
  /// measured at 62 blocks/sec with CPU at 13% and disk at 22%.
  ///
  /// Verbosity 2 returns the same transaction objects embedded in the block
  /// response, so one call replaces all N. Benchmarked over 20 real blocks
  /// (257 transactions), sequentially and with no concurrency:
  ///
  ///   verbosity 2          : 6.6 ms/block
  ///   verbosity 1 + per-tx : 49.8 ms/block   (7.5x slower)
  ///
  /// The node reads the block from disk either way; the per-transaction path
  /// additionally does a txindex lookup and a re-read for every transaction.
  tx: Vec<RpcTx>,
  /// Block timestamp, recorded on dogemap claims. Optional so that a node
  /// response without it cannot fail the whole block decode - the timestamp is
  /// metadata only and never affects whether a claim is valid.
  #[serde(default)]
  time: Option<u64>,
}

#[derive(Debug, Deserialize, Clone)]
struct RpcTx {
  txid: String,
  vin: Vec<RpcVin>,
  vout: Vec<RpcVout>,
}

#[derive(Debug, Deserialize, Clone, Default)]
struct RpcVin {
  txid: Option<String>,
  vout: Option<u32>,
  #[serde(rename = "scriptSig")]
  script_sig: Option<RpcScriptSig>,
  /// A coinbase input's script, hex. The node gives it here instead of
  /// `scriptSig`; ord-dogecoin reads it as input 0's scriptSig like any other,
  /// and Dalkanes reads input 0 of every transaction, §4.1.
  #[serde(default)]
  coinbase: Option<String>,
}

#[derive(Debug, Deserialize, Clone)]
struct RpcScriptSig {
  hex: String,
}

#[derive(Debug, Deserialize, Clone)]
struct RpcVout {
  value: f64,
  n: u32,
  #[serde(rename = "scriptPubKey")]
  script_pub_key: RpcScriptPubKey,
}

#[derive(Debug, Deserialize, Clone)]
struct RpcScriptPubKey {
  asm: Option<String>,
  hex: Option<String>,
  addresses: Option<Vec<String>>,
}

#[derive(Debug, Serialize, Deserialize, Clone)]
struct DuneMeta {
  id: String,
  name: String,
  symbol: String,
  divisibility: u8,
}

#[derive(Debug, Serialize, Deserialize, Clone, Default)]
struct DuneTerms {
  cap: Option<u128>,
  limit: Option<u128>,
  height_start: Option<u64>,
  height_end: Option<u64>,
  offset_start: Option<u64>,
  offset_end: Option<u64>,
}

#[derive(Debug, Serialize, Deserialize, Clone)]
struct DuneEntryLite {
  id: String,
  etched_height: u64,
  premine: u128,
  supply: u128,
  burned: u128,
  mints: u128,
  terms: Option<DuneTerms>,
}

#[derive(Debug, Serialize, Deserialize, Clone)]
pub struct DuneHolding {
  pub id: String,
  pub name: String,
  pub symbol: String,
  pub divisibility: u8,
  pub balance: String,
}

#[derive(Debug, Serialize, Deserialize, Clone)]
pub struct DuneUtxo {
  pub txid: String,
  pub vout: u32,
  pub balance: String,
  pub satoshis: u64,
}

#[derive(Debug, Clone)]
struct ParsedInscriptionData {
  content_type: String,
  body: Vec<u8>,
  delegate: Option<String>,
  inscription_txid: String,
  tags: EnvelopeTags,
}

/// The ord fields after the body of a Doginals envelope, other than the
/// delegate (kept in its own place as before). See `parse_trailing_fields`.
///
/// None of them changes whether a reveal is an inscription, its number, its
/// content type or its body: ord-dogecoin does not read them, so the numbering
/// stays its numbering. They are what modern ord gives an inscription on top:
/// provenance (parents), metadata, a metaprotocol, a content encoding and
/// gallery properties.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EnvelopeTags {
  /// Tag 3, in order, every well-formed one (repeats included). Whether each
  /// is a real parent is decided by the reveal transaction, not here.
  pub parents: Vec<String>,
  /// Tag 5, its chunks joined (ord: CBOR).
  pub metadata: Option<Vec<u8>>,
  /// Tag 7, the first one.
  pub metaprotocol: Option<Vec<u8>>,
  /// Tag 9, the first one (for example `br` or `gzip`).
  pub content_encoding: Option<Vec<u8>>,
  /// Tag 17, its chunks joined (ord: CBOR, a gallery's item list).
  pub properties: Option<Vec<u8>>,
  /// Tag 19, the first one: how `properties` is compressed, if it is.
  pub property_encoding: Option<Vec<u8>>,
}

/// What an inscription's envelope carried beyond type, body and delegate,
/// once the reveal transaction has been read. Kept in the `inscription_fields`
/// tree, keyed by inscription id, only for inscriptions that have any of it,
/// so the records already stored keep their layout.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct InscriptionFields {
  /// Parents the reveal transaction spends (ord's rule for a child): their
  /// inscriptions are in its inputs. In envelope order, each once.
  pub parents: Vec<String>,
  /// Parents the envelope names but the reveal does not spend. ord makes no
  /// child link for these; they are kept only so the claim can be shown.
  pub unproven_parents: Vec<String>,
  pub metaprotocol: Option<String>,
  pub content_encoding: Option<String>,
  pub property_encoding: Option<String>,
  /// The metadata and properties bytes. Always kept: the tags have to fit in
  /// the scriptSig that completes the envelope, so they are small.
  pub metadata: Option<Vec<u8>>,
  pub properties: Option<Vec<u8>>,
}

impl InscriptionFields {
  pub fn is_empty(&self) -> bool {
    *self == Self::default()
  }

  /// ord shows an inscription with properties as a gallery.
  pub fn is_gallery(&self) -> bool {
    self.properties.is_some()
  }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct PartialInscriptionChain {
  start_txid: String,
  scripts: Vec<Vec<u8>>,
}

#[derive(Debug, Serialize, Deserialize, Clone)]
struct UndoOp {
  tree: String,
  key: Vec<u8>,
  previous: Option<Vec<u8>>,
}

#[derive(Debug, Default)]
struct UndoRecorder {
  originals: HashMap<(String, Vec<u8>), Option<Vec<u8>>>,
}

impl UndoRecorder {
  fn record_key(&mut self, tree_name: &str, tree: &store::Tree, key: &[u8]) -> Result<()> {
    let composite = (tree_name.to_string(), key.to_vec());
    match self.originals.entry(composite) {
      HashEntry::Occupied(_) => Ok(()),
      HashEntry::Vacant(v) => {
        let t = Instant::now();
        let prev = tree.get(key)?.map(|x| x.to_vec());
        UNDO_READ_NS.fetch_add(t.elapsed().as_nanos() as u64, AtomicOrdering::Relaxed);
        UNDO_READ_COUNT.fetch_add(1, AtomicOrdering::Relaxed);
        v.insert(prev);
        Ok(())
      }
    }
  }

  fn insert(
    &mut self,
    tree_name: &str,
    tree: &store::Tree,
    key: &[u8],
    value: Vec<u8>,
  ) -> Result<()> {
    self.record_key(tree_name, tree, key)?;
    let t = Instant::now();
    tree.insert(key, value)?;
    STORE_WRITE_NS.fetch_add(t.elapsed().as_nanos() as u64, AtomicOrdering::Relaxed);
    STORE_WRITE_COUNT.fetch_add(1, AtomicOrdering::Relaxed);
    Ok(())
  }

  /// Inserts a key that cannot already exist, skipping the read that `insert`
  /// performs to capture the previous value.
  ///
  /// ONLY valid for keys derived from a newly created transaction output:
  /// (txid, vout) is unique, so no prior value can exist for them. Using this
  /// on any other key would record an undo entry claiming the key was absent,
  /// and a rollback would then delete live data instead of restoring it.
  ///
  /// Worth doing because the read is on the hot path: phase timing attributed
  /// ~58% of indexing time to the output loop, and at ~630 transactions per
  /// block every one of those reads was a guaranteed miss.
  ///
  /// If the same key is touched again later in the block, the first recorded
  /// state wins - which is still "absent", so rollback stays correct.
  fn insert_new(
    &mut self,
    tree_name: &str,
    tree: &store::Tree,
    key: &[u8],
    value: Vec<u8>,
  ) -> Result<()> {
    self
      .originals
      .entry((tree_name.to_string(), key.to_vec()))
      .or_insert(None);
    tree.insert(key, value)?;
    Ok(())
  }

  fn remove(&mut self, tree_name: &str, tree: &store::Tree, key: &[u8]) -> Result<()> {
    self.record_key(tree_name, tree, key)?;
    tree.remove(key)?;
    Ok(())
  }

  /// Removes a key whose current value the caller already holds.
  ///
  /// `remove` re-reads the value purely to record what a rollback would need to
  /// restore. Where the caller has just read it, that second read is pure
  /// waste - and it is not cheap: measured at 12.1 us each, ~2,900 per block,
  /// 24-32% of all indexing time.
  ///
  /// `previous` MUST be the value currently stored under `key`, or rollback
  /// will restore the wrong thing. Only pass a value obtained by reading this
  /// key, or one guaranteed by construction.
  fn remove_known(
    &mut self,
    tree_name: &str,
    tree: &store::Tree,
    key: &[u8],
    previous: Option<Vec<u8>>,
  ) -> Result<()> {
    self
      .originals
      .entry((tree_name.to_string(), key.to_vec()))
      .or_insert(previous);
    tree.remove(key)?;
    Ok(())
  }

  fn into_ops(self) -> Vec<UndoOp> {
    self
      .originals
      .into_iter()
      .map(|((tree, key), previous)| UndoOp {
        tree,
        key,
        previous,
      })
      .collect()
  }
}

pub async fn run_indexer(
  config: Config,
  state: SharedState,
  mut shutdown: watch::Receiver<bool>,
) -> Result<()> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let meta = db.open_tree("meta")?;
  let blocks = db.open_tree("blocks")?;
  let utxo_by_outpoint = db.open_tree("utxo_by_outpoint")?;
  let outpoints_by_address = db.open_tree("outpoints_by_address")?;
  let inscriptions_by_id = db.open_tree("inscriptions_by_id")?;
  let inscriptions_by_outpoint = db.open_tree("inscriptions_by_outpoint")?;
  let inscriptions_by_address = db.open_tree("inscriptions_by_address")?;
  let inscription_content = db.open_tree("inscription_content")?;
  let partial_inscription_chain = db.open_tree("partial_inscription_chain")?;
  let drc20_token_info = db.open_tree("drc20_token_info")?;
  let drc20_balance = db.open_tree("drc20_balance")?;
  let drc20_transferable_by_id = db.open_tree("drc20_transferable_by_id")?;
  let dune_meta_by_id = db.open_tree("dune_meta_by_id")?;
  let dune_entry_by_id = db.open_tree("dune_entry_by_id")?;
  let dune_balances_by_outpoint = db.open_tree("dune_balances_by_outpoint")?;
  // Dogemap: number -> entry is the authoritative claim record. The other two
  // are indexes: by_inscription lets an inscription move be resolved back to
  // its claim in O(1), by_address backs per-wallet listing.
  let dogemap_by_number = db.open_tree("dogemap_by_number")?;
  let dogemap_by_inscription = db.open_tree("dogemap_by_inscription")?;
  let dogemap_by_address = db.open_tree("dogemap_by_address")?;
  let drc20_deploy = db.open_tree("drc20_deploy")?;
  let token_activity = db.open_tree("token_activity")?;
  let inscription_seq = db.open_tree("inscription_seq")?;
  // ord tags beyond type/body/delegate (parents, metadata, metaprotocol,
  // content encoding, properties), and parent -> children in chain order.
  let inscription_fields = db.open_tree("inscription_fields")?;
  let inscription_children = db.open_tree("inscription_children")?;
  let undo_by_height = db.open_tree("undo_by_height")?;

  state.set_db_path(db_path.clone()).await;

  let client = Client::builder().build().context("build reqwest client")?;
  let info: BlockchainInfo = rpc_call(&client, &config, "getblockchaininfo", serde_json::json!([])).await?;
  state.set_network(info.chain.clone()).await;
  state.set_tip(info.blocks).await;
  let chain_name = info.chain.clone();

  let protocol_start = config.protocol_start_height();
  state.set_protocol_start_height(protocol_start).await;

  // A one-time manual rollback: a `rollback-to` file in the data directory
  // holding a height. The recorded height is set back to it, so the
  // reconcile below takes every later block back through its undo log, as a
  // reorg does (numbers and DNS included), and they are indexed again. The
  // file is removed once read. Refused unless every later block has its
  // undo log, so it only reaches back as far as a reorg could.
  let rollback_file = std::path::Path::new(&config.data_dir).join("rollback-to");
  if rollback_file.exists() {
    let text = std::fs::read_to_string(&rollback_file).context("read rollback-to")?;
    let target: u64 = text.trim().parse().with_context(|| format!("rollback-to holds {:?}, not a height", text.trim()))?;
    let indexed = match meta.get(b"indexed_height")? {
      Some(v) => decode_u64(v.as_ref())?,
      None => 0,
    };
    if target < indexed {
      for h in target + 1..=indexed {
        if undo_by_height.get(encode_u64(h))?.is_none() {
          bail!("rollback-to {target}: block {h} has no undo log, so it cannot be taken back");
        }
      }
      warn!("rollback-to: taking back blocks {} to {indexed}", target + 1);
      meta.insert(b"indexed_height", encode_u64(target).to_vec())?;
      db.flush()?;
    }
    std::fs::remove_file(&rollback_file).context("remove rollback-to")?;
  }

  let mut next_height = match meta.get(b"indexed_height")? {
    Some(v) => decode_u64(v.as_ref())? + 1,
    None => protocol_start,
  };

  // Reconcile any heights applied beyond the recorded indexed_height.
  //
  // Flushes are batched (DOGEORD_FLUSH_INTERVAL), so an unclean stop can leave
  // a block's writes durable while the indexed_height that follows them is
  // not. Resuming would then apply that block a second time, and DRC-20
  // balance updates are additive - a double apply silently inflates balances
  // rather than failing loudly.
  //
  // Every block records its undo log before advancing indexed_height, so any
  // undo entry at or above next_height marks a block to roll back. Highest
  // first, so each rollback sees the state its undo log was captured against.
  {
    let mut stale: Vec<u64> = Vec::new();
    // Keys only: the undo tree is retained in full at ~1 MB per block, so its
    // values must never be materialised during a scan.
    for k in undo_by_height.keys_from(encode_u64(next_height))? {
      let h = decode_u64(k.as_ref())?;
      if h >= next_height {
        stale.push(h);
      }
    }
    stale.sort_unstable();
    for h in stale.into_iter().rev() {
      warn!(
        "rolling back height {} applied beyond recorded indexed_height {}",
        h,
        next_height.saturating_sub(1)
      );
      rollback_one_height(&db, &blocks, &meta, &undo_by_height, h)?;
    }
  }

  state.set_indexed_height(next_height.saturating_sub(1)).await;
  // Token activity is recorded from this block on; earlier activity was
  // indexed before recording existed. Written once, on the first start.
  if meta.get(ACTIVITY_SINCE_KEY)?.is_none() {
    meta.insert(ACTIVITY_SINCE_KEY, encode_u64(next_height).to_vec())?;
  }
  insc_index::mark_seq_since(&meta, next_height)?;
  ord_fields::mark_since(&meta, next_height)?;
  info!("starting sync from height {} (protocol start {})", next_height, protocol_start);

  // Undo logs are retained only as far back as a reorg could plausibly reach.
  //
  // Measured: ~1 MB of undo per block at inscription-era density. Kept forever
  // that is ~1.6 TB over the remaining chain, before sled's own space
  // amplification - and it is dead weight, since rollback is only ever invoked
  // for the recent tip. Dogecoin Core will not hand us a reorg thousands of
  // blocks deep; if it somehow did, the indexer would need a resync anyway.
  // How far back undo logs are kept, in blocks. 0 disables pruning entirely.
  //
  // IMPORTANT: this prunes ROLLBACK HISTORY ONLY. Indexed data - UTXOs,
  // inscriptions, DRC-20 balances, dune balances, dogemap claims - is never
  // touched. The undo tree exists solely so a reorg can walk a block back; a
  // height whose undo log has been pruned simply cannot be rolled back, which
  // is irrelevant for blocks buried tens of thousands deep.
  //
  // 1,000 blocks is about 17 hours at Dogecoin's one-minute target - far beyond
  // any reorg the network has produced.
  //
  // This was 50,000 and that was a bad call: undo runs 2-16 MB per block in the
  // inscription era, so 50,000 blocks is up to 732 GB of rollback history. The
  // index had reached 228 GB, and carrying that volume also slowed indexing,
  // since RocksDB had far more data to cache and compact.
  let undo_retention: u64 = dogeord_core::setting("UNDO_RETENTION_BLOCKS")
    .and_then(|v| v.parse().ok())
    .unwrap_or(1_000);
  // Restored from disk. Starting at 0 meant every restart re-swept the entire
  // undo keyspace from genesis.
  let mut undo_pruned_below = match meta.get(b"undo_pruned_below")? {
    Some(v) => decode_u64(v.as_ref()).unwrap_or(0),
    None => 0,
  };

  let mut blocks_since_flush = 0u64;
  let mut cached_tip = 0u64;
  let mut blocks_since_tip_refresh = u64::MAX; // force a refresh on entry
  let tip_refresh_interval = 200u64;

  // Block prefetch pipeline.
  //
  // Indexing must stay strictly sequential (each block's UTXO and balance
  // updates depend on the previous one), but fetching a block and parsing its
  // JSON does not. Measured on this machine, that fetch+parse work had the
  // indexer pinned at 73% of a single core with the node at 12% and 15 cores
  // idle - a ~2 MB JSON response per block at inscription-era density.
  //
  // Tasks are spawned ahead and awaited in submission order, so blocks still
  // arrive strictly in height order while their fetch and deserialisation
  // overlap across cores.
  let lookahead = config.rpc_concurrency.max(1);
  let mut inflight: VecDeque<(u64, tokio::task::JoinHandle<Result<RpcBlock>>)> = VecDeque::new();
  let mut next_fetch = next_height;

  // Discards prefetched work. Required whenever the chain the prefetch was
  // built against stops being the chain we are indexing - i.e. on reorg.
  macro_rules! reset_prefetch {
    ($from:expr) => {{
      for (_, handle) in inflight.drain(..) {
        handle.abort();
      }
      next_fetch = $from;
    }};
  }

  loop {
    if *shutdown.borrow() {
      state.set_indexing(false).await;
      // Flushes are batched, so a clean shutdown must force one or the last
      // interval's blocks would be rolled back on next start.
      db.flush()?;
      info!("shutdown signal received before fetch, exiting indexer loop");
      return Ok(());
    }

    state.set_indexing(true).await;

    // Refresh the tip only when it matters, not once per block.
    //
    // During backfill this loop runs many times per second while the chain
    // advances roughly once a minute, so polling getblockcount every iteration
    // added a round trip per block for a value that had not changed. Refresh
    // when the cached tip is reached (so "caught up" is never stale) or after
    // tip_refresh_interval blocks.
    if cached_tip <= next_height || blocks_since_tip_refresh >= tip_refresh_interval {
      cached_tip = rpc_call(&client, &config, "getblockcount", serde_json::json!([])).await?;
      blocks_since_tip_refresh = 0;
      state.set_tip(cached_tip).await;
    }
    let tip = cached_tip;

    if next_height > tip {
      state.set_indexing(false).await;
      tokio::select! {
        _ = sleep(Duration::from_secs(2)) => {}
        _ = shutdown.changed() => {
          state.set_indexing(false).await;
          db.flush()?;
          info!("shutdown signal received while idle, exiting indexer loop");
          return Ok(());
        }
      }
      continue;
    }
    if let Some(stop_height) = config.stop_height
      && next_height > stop_height
    {
      state.set_indexing(false).await;
      db.flush()?;
      info!(
        "reached configured stop height {}, current next_height {}, exiting",
        stop_height, next_height
      );
      return Ok(());
    }

    // Top up the prefetch window. Never fetch past the tip or the configured
    // stop height, or we would block on a getblockhash for a block that does
    // not exist yet.
    let fetch_ceiling = match config.stop_height {
      Some(stop) => tip.min(stop),
      None => tip,
    };
    while inflight.len() < lookahead && next_fetch <= fetch_ceiling {
      let h = next_fetch;
      let client = client.clone();
      let cfg = config.clone();
      inflight.push_back((
        h,
        tokio::spawn(async move {
          let hash: String =
            rpc_call(&client, &cfg, "getblockhash", serde_json::json!([h])).await?;
          // Verbosity 2: block header plus every transaction in one response.
          // See RpcBlock::tx for why this replaces the per-transaction loop.
          let block: RpcBlock =
            rpc_call(&client, &cfg, "getblock", serde_json::json!([hash, 2])).await?;
          Ok::<RpcBlock, anyhow::Error>(block)
        }),
      ));
      next_fetch += 1;
    }

    // Take the block for the height we are about to index. The queue is in
    // submission order, so the front is always the oldest outstanding height;
    // anything else means the pipeline desynchronised and must be rebuilt.
    let block: RpcBlock = match inflight.pop_front() {
      Some((h, handle)) if h == next_height => handle.await.context("join block fetch")??,
      Some((h, handle)) => {
        warn!("prefetch out of order: expected height {next_height}, queued {h}; rebuilding");
        handle.abort();
        reset_prefetch!(next_height);
        continue;
      }
      None => {
        reset_prefetch!(next_height);
        continue;
      }
    };

    if next_height > protocol_start {
      let prev_indexed = blocks.get(encode_u64(next_height - 1))?;
      if let (Some(prev_hash_bytes), Some(prev_blockhash)) = (prev_indexed, block.previousblockhash.clone()) {
        let expected = String::from_utf8(prev_hash_bytes.to_vec()).context("invalid stored block hash utf8")?;
        if expected != prev_blockhash {
          info!(
            "reorg detected at height {}: expected prev hash {}, node reported {}",
            next_height, expected, prev_blockhash
          );
          {
            let _w = repair::INDEX_WRITE.lock().unwrap_or_else(|e| e.into_inner());
            rollback_one_height(&db, &blocks, &meta, &undo_by_height, next_height - 1)?;
          }
          next_height = next_height.saturating_sub(1);
          state.set_indexed_height(next_height.saturating_sub(1)).await;
          // Anything already prefetched belongs to the chain we just walked
          // back from, so it must be discarded rather than indexed.
          db.flush()?;
          blocks_since_flush = 0;
          reset_prefetch!(next_height);
          continue;
        }
      }
    }

    // Borrow rather than clone: at ~330 transactions and ~535 KB per block in
    // the inscription era, deep-copying the whole transaction vector per block
    // is pure waste.
    let txs = &block.tx;

    // The inscription repair adds what it recovered between two blocks, so a
    // block's writes happen under this lock.
    let write_guard = repair::INDEX_WRITE.lock().unwrap_or_else(|e| e.into_inner());
    let mut undo = UndoRecorder::default();
    index_block(
      &config,
      &txs,
      &utxo_by_outpoint,
      &outpoints_by_address,
      &inscriptions_by_id,
      &inscriptions_by_outpoint,
      &inscriptions_by_address,
      &inscription_content,
      &partial_inscription_chain,
      &drc20_token_info,
      &drc20_balance,
      &drc20_transferable_by_id,
      &dune_meta_by_id,
      &dune_entry_by_id,
      &dune_balances_by_outpoint,
      &dogemap_by_number,
      &dogemap_by_inscription,
      &dogemap_by_address,
      &drc20_deploy,
      &token_activity,
      &inscription_seq,
      &inscription_fields,
      &inscription_children,
      next_height,
      block.time.unwrap_or(0),
      &mut undo,
    )?;

    let commit_start = Instant::now();
    let undo_ops = undo.into_ops();
    // Order matters and is relied on by the startup reconciliation above: the
    // undo log is durable before indexed_height advances past it, so any block
    // that survives a crash without its indexed_height can always be rolled
    // back.
    let undo_blob = bincode::serialize(&undo_ops)?;
    BYTES_UNDO.fetch_add(undo_blob.len() as u64, AtomicOrdering::Relaxed);
    undo_by_height.insert(encode_u64(next_height), undo_blob)?;
    blocks.insert(encode_u64(next_height), block.hash.as_bytes())?;
    meta.insert(b"indexed_height", encode_u64(next_height).to_vec())?;
    drop(write_guard);

    // Flush periodically rather than every block. An fsync per block dominated
    // per-block cost during backfill. Always flush once caught up to the tip,
    // so a live node is durable per block and the API never lags reality.
    blocks_since_flush += 1;
    if blocks_since_flush >= config.flush_interval || next_height >= tip {
      // Drop undo logs past the reorg horizon, when a horizon is configured.
      // Disabled by default: full undo history is retained.
      if undo_retention > 0 && next_height > undo_retention {
        let prune_below = next_height - undo_retention;
        if prune_below > undo_pruned_below {
          // A single range tombstone. Never scan this range: undo records are
          // tens of MB each, and reading them to delete them one by one wedged
          // the indexer on a 21-transaction block.
          undo_by_height.delete_range(encode_u64(undo_pruned_below), encode_u64(prune_below))?;
          undo_pruned_below = prune_below;
          // Persist the watermark so a restart does not redo the whole sweep
          // from zero.
          meta.insert(b"undo_pruned_below", encode_u64(undo_pruned_below).to_vec())?;
        }
      }

      db.flush()?;
      blocks_since_flush = 0;
      // A bootstrap snapshot asked for with a `snapshot-to` file: taken here,
      // between blocks and right after a flush, so it ends exactly at this one.
      bootstrap::serve_snapshot_request(&config, &db, &chain_name, next_height, &block.hash);
    }
    blocks_since_tip_refresh += 1;
    PHASE_COMMIT_NS.fetch_add(commit_start.elapsed().as_nanos() as u64, AtomicOrdering::Relaxed);

    state.set_indexed_height(next_height).await;

    if next_height % 200 == 0 {
      let inp = PHASE_INPUTS_NS.swap(0, AtomicOrdering::Relaxed);
      let scr = PHASE_SCRIPT_NS.swap(0, AtomicOrdering::Relaxed);
      let out = PHASE_OUTPUTS_NS.swap(0, AtomicOrdering::Relaxed);
      let com = PHASE_COMMIT_NS.swap(0, AtomicOrdering::Relaxed);
      let total = (inp + scr + out + com).max(1);
      info!(
        "phase split over 200 blocks: inputs {:.1}% script/inscription {:.1}% outputs {:.1}% commit {:.1}% (total {} ms)",
        inp as f64 / total as f64 * 100.0,
        scr as f64 / total as f64 * 100.0,
        out as f64 / total as f64 * 100.0,
        com as f64 / total as f64 * 100.0,
        total / 1_000_000,
      );
      let urn = UNDO_READ_NS.swap(0, AtomicOrdering::Relaxed);
      let urc = UNDO_READ_COUNT.swap(0, AtomicOrdering::Relaxed).max(1);
      let swn = STORE_WRITE_NS.swap(0, AtomicOrdering::Relaxed);
      let swc = STORE_WRITE_COUNT.swap(0, AtomicOrdering::Relaxed).max(1);
      info!(
        "undo reads {} ({:.1} us each) = {:.1}% | store writes {} ({:.1} us each) = {:.1}%",
        urc,
        urn as f64 / urc as f64 / 1000.0,
        urn as f64 / total as f64 * 100.0,
        swc,
        swn as f64 / swc as f64 / 1000.0,
        swn as f64 / total as f64 * 100.0,
      );
      let sn = SCAN_NS.swap(0, AtomicOrdering::Relaxed);
      let sc = SCAN_COUNT.swap(0, AtomicOrdering::Relaxed).max(1);
      info!(
        "per-input prefix scans over 200 blocks: {} scans, {} ms total ({:.1} us each) = {:.1}% of block time",
        sc,
        sn / 1_000_000,
        sn as f64 / sc as f64 / 1000.0,
        sn as f64 / total as f64 * 100.0,
      );
      let bpc = BYTES_PARTIAL_CHAIN.swap(0, AtomicOrdering::Relaxed);
      let bct = BYTES_CONTENT.swap(0, AtomicOrdering::Relaxed);
      let bun = BYTES_UNDO.swap(0, AtomicOrdering::Relaxed);
      info!(
        "bytes written over 200 blocks: partial_chain {} MB ({} MB/block) content {} MB undo {} MB",
        bpc / 1_048_576,
        bpc / 200 / 1_048_576,
        bct / 1_048_576,
        bun / 1_048_576,
      );
    }

    if next_height % 100 == 0 {
      info!("indexed height {} / tip {}", next_height, tip);
    }

    next_height += 1;
  }
}

/// Fetches transactions individually by txid, `rpc_concurrency` at a time.
///
/// No longer used by the indexer: `getblock <hash> 2` returns the same
/// transactions in a single call, which benchmarked 7.5x faster (see
/// RpcBlock::tx). Retained because it is the only path that works against a
/// node without `txindex`-backed block verbosity 2, and as a reference for
/// fetching arbitrary transactions outside the block loop.
#[allow(dead_code)]
async fn fetch_block_transactions(client: &Client, config: &Config, txids: &[String]) -> Result<Vec<RpcTx>> {
  if txids.is_empty() {
    return Ok(Vec::new());
  }

  let concurrency = config.rpc_concurrency.max(1);
  let mut joinset = JoinSet::new();
  let mut next_submit = 0usize;
  let mut results: Vec<Option<RpcTx>> = Vec::with_capacity(txids.len());
  results.resize_with(txids.len(), || None);

  while next_submit < txids.len() || !joinset.is_empty() {
    while next_submit < txids.len() && joinset.len() < concurrency {
      let idx = next_submit;
      let txid = txids[idx].clone();
      let client = client.clone();
      let cfg = config.clone();
      joinset.spawn(async move {
        let tx: RpcTx = rpc_call(&client, &cfg, "getrawtransaction", serde_json::json!([txid, true])).await?;
        Ok::<(usize, RpcTx), anyhow::Error>((idx, tx))
      });
      next_submit += 1;
    }

    let Some(joined) = joinset.join_next().await else {
      break;
    };
    let (idx, tx) = joined.context("join tx fetch task")??;
    results[idx] = Some(tx);
  }

  results
    .into_iter()
    .map(|x| x.ok_or_else(|| anyhow!("missing transaction fetch result")))
    .collect()
}

fn rollback_one_height(
  db: &store::Db,
  blocks: &store::Tree,
  meta: &store::Tree,
  undo_by_height: &store::Tree,
  height: u64,
) -> Result<()> {
  let key = encode_u64(height);
  let Some(raw) = undo_by_height.get(key)? else {
    bail!("reorg rollback missing undo log at height {height}");
  };
  let ops: Vec<UndoOp> = bincode::deserialize(raw.as_ref())?;
  for op in ops.into_iter().rev() {
    let tree = db.open_tree(&op.tree)?;
    match op.previous {
      Some(v) => {
        tree.insert(op.key, v)?;
      }
      None => {
        tree.remove(op.key)?;
      }
    }
  }
  // Numbers given in this block (its `inscription_seq` rows are gone now).
  insc_index::unnumber_from(db, height)?;
  // And DNS steps that read it.
  dns::undo_from(db, height)?;
  // And handle steps that read it.
  handles::undo_from(db, height)?;

  blocks.remove(key)?;
  undo_by_height.remove(key)?;
  if height == 0 {
    meta.remove(b"indexed_height")?;
  } else {
    meta.insert(b"indexed_height", encode_u64(height - 1).to_vec())?;
  }
  db.flush()?;
  Ok(())
}

/// Per-output values that depend only on the transaction, not on index state.
struct PreparedOut {
  satoshis: u64,
  address: String,
  outpoint: String,
  utxo_bytes: Vec<u8>,
  /// Empty when the output has no address.
  addr_key: String,
}

/// Per-transaction values that depend only on the transaction.
struct PreparedTx {
  /// Aligned with `tx.vin`; None where the input has no prevout (coinbase).
  vin_outpoints: Vec<Option<String>>,
  /// Decoded scriptSig of vin[0], the inscription envelope carrier.
  script_sig: Option<Vec<u8>>,
  /// Aligned with `tx.vout`.
  outs: Vec<PreparedOut>,
}

fn prepare_tx(tx: &RpcTx) -> Result<PreparedTx> {
  let vin_outpoints = tx
    .vin
    .iter()
    .map(|vin| match (&vin.txid, vin.vout) {
      (Some(txid), Some(vout)) => Some(outpoint_key(txid, vout)),
      _ => None,
    })
    .collect();

  let mut outs = Vec::with_capacity(tx.vout.len());
  for vout in &tx.vout {
    let satoshis = to_satoshis(vout.value)?;
    let address = vout
      .script_pub_key
      .addresses
      .as_ref()
      .and_then(|v| v.first())
      .cloned()
      .unwrap_or_default();
    let outpoint = outpoint_key(&tx.txid, vout.n);
    let utxo_bytes = bincode::serialize(&UtxoRecord {
      satoshis,
      address: address.clone(),
    })?;
    let addr_key = if address.is_empty() {
      String::new()
    } else {
      address_outpoint_key(&address, &tx.txid, vout.n)
    };
    outs.push(PreparedOut {
      satoshis,
      address,
      outpoint,
      utxo_bytes,
      addr_key,
    });
  }

  Ok(PreparedTx {
    vin_outpoints,
    script_sig: decode_script_sig_bytes(tx),
    outs,
  })
}

/// Dedicated worker pool for the prepare phase.
///
/// Sized by DOGEORD_INDEX_THREADS, default 10 on this 16-core machine. A
/// dedicated pool rather than rayon's global one so the indexer's parallelism
/// is explicit and bounded, leaving cores for the sequential apply loop, the
/// block prefetcher, RocksDB's background compaction, and the node itself.
static PREPARE_POOL: OnceLock<rayon::ThreadPool> = OnceLock::new();

fn prepare_pool() -> &'static rayon::ThreadPool {
  PREPARE_POOL.get_or_init(|| {
    let threads = dogeord_core::setting("INDEX_THREADS")
      .and_then(|v| v.parse::<usize>().ok())
      .filter(|v| *v > 0)
      .unwrap_or(10);
    info!("prepare pool: {} worker threads", threads);
    rayon::ThreadPoolBuilder::new()
      .num_threads(threads)
      .thread_name(|i| format!("prepare-{i}"))
      .build()
      .expect("build prepare thread pool")
  })
}

/// Precomputes the state-independent part of a block in parallel.
///
/// Indexing itself must stay sequential - a transaction can spend an output
/// created earlier in the same block, and each block depends on the previous.
/// But hex-decoding scriptSigs, formatting outpoint and address keys, and
/// bincode-serialising UTXO records depend only on the transaction, and phase
/// timing showed those dominating the two hot phases while 15 cores idled.
///
/// Doing them up front, in parallel, leaves the sequential loop with just the
/// store operations and the state machine.
fn prepare_block(txs: &[RpcTx]) -> Result<Vec<PreparedTx>> {
  // Small blocks are not worth dispatching to the pool.
  if txs.len() < 64 {
    return txs.iter().map(prepare_tx).collect();
  }

  prepare_pool().install(|| txs.par_iter().map(prepare_tx).collect::<Result<Vec<_>>>())
}

#[allow(clippy::too_many_arguments)]
fn index_block(
  config: &Config,
  txs: &[RpcTx],
  utxo_by_outpoint: &store::Tree,
  outpoints_by_address: &store::Tree,
  inscriptions_by_id: &store::Tree,
  inscriptions_by_outpoint: &store::Tree,
  inscriptions_by_address: &store::Tree,
  inscription_content: &store::Tree,
  partial_inscription_chain: &store::Tree,
  drc20_token_info: &store::Tree,
  drc20_balance: &store::Tree,
  drc20_transferable_by_id: &store::Tree,
  dune_meta_by_id: &store::Tree,
  dune_entry_by_id: &store::Tree,
  dune_balances_by_outpoint: &store::Tree,
  dogemap_by_number: &store::Tree,
  dogemap_by_inscription: &store::Tree,
  dogemap_by_address: &store::Tree,
  drc20_deploy: &store::Tree,
  token_activity: &store::Tree,
  inscription_seq: &store::Tree,
  inscription_fields: &store::Tree,
  inscription_children: &store::Tree,
  height: u64,
  block_time: u64,
  undo: &mut UndoRecorder,
) -> Result<()> {
  let hook_trees = RevealHookTrees {
    drc20_token_info,
    drc20_balance,
    drc20_transferable_by_id,
    drc20_deploy,
    token_activity,
    dogemap_by_number,
    dogemap_by_inscription,
    dogemap_by_address,
  };
  let dune_index = if height >= config.first_dune_height && dune_replay::dunes_rebuilt_cached(config)? {
    Some(open_db(&config.db_path())?.open_tree("dune_index")?)
  } else {
    None
  };

  // State-independent work, computed across cores before the sequential pass.
  let prepared = prepare_block(txs)?;

  // Prefetch every UTXO this block spends, in one batched read.
  //
  // The inputs phase measured ~49% of indexing time, almost all of it point
  // lookups of outputs created in EARLIER blocks. Those do not depend on
  // anything this block does, so they can be fetched up front together instead
  // of one at a time down the critical path.
  //
  // Correctness: an input spending an output created earlier in this same
  // block will be absent here (the prefetch ran before any of this block's
  // writes), and the sequential pass falls back to a live read on a miss. A
  // key present in the prefetch cannot have been written earlier in the block,
  // because a UTXO is created once and only removed when spent - so a cache
  // hit is always current.
  let mut utxo_prefetch: HashMap<&str, IVecOwned> = HashMap::new();
  {
    let mut keys: Vec<&str> = Vec::new();
    for prep in &prepared {
      for k in prep.vin_outpoints.iter().flatten() {
        keys.push(k.as_str());
      }
    }
    keys.sort_unstable();
    keys.dedup();
    if !keys.is_empty() {
      let values = utxo_by_outpoint.multi_get(&keys)?;
      for (k, v) in keys.into_iter().zip(values) {
        if let Some(v) = v {
          utxo_prefetch.insert(k, v);
        }
      }
    }
  }

  for (tx_index, tx) in txs.iter().enumerate() {
    let prep = &prepared[tx_index];
    let mut carried = Vec::<CarriedInscription>::new();
    let mut input_value = 0u64;

    let inputs_start = Instant::now();
    for (vin_index, vin) in tx.vin.iter().enumerate() {
      let (Some(prev_txid), Some(prev_vout)) = (&vin.txid, vin.vout) else {
        continue;
      };

      let prev_outpoint = prep.vin_outpoints[vin_index]
        .as_deref()
        .expect("prevout key precomputed for every input carrying a prevout");

      let prev_key = prev_outpoint.as_bytes();
      // Prefetched above; a miss means the output was created earlier in this
      // same block, so fall back to a live read.
      let old = match utxo_prefetch.get(prev_outpoint) {
        Some(v) => Some(v.clone()),
        None => utxo_by_outpoint.get(prev_key)?,
      };
      if let Some(old) = old {
        // The value is already in hand from the prefetch or the read above, so
        // the undo record does not need to re-read it.
        undo.remove_known(
          "utxo_by_outpoint",
          utxo_by_outpoint,
          prev_key,
          Some(old.to_vec()),
        )?;

        let record: UtxoRecord = bincode::deserialize(old.as_ref()).context("decode utxo record")?;
        if !record.address.is_empty() {
          let addr_key = address_outpoint_key(&record.address, prev_txid, prev_vout);
          // Written as encode_u64(satoshis) when this output was created, under
          // the same non-empty-address condition, so its current value is known
          // without reading it.
          undo.remove_known(
            "outpoints_by_address",
            outpoints_by_address,
            addr_key.as_bytes(),
            Some(encode_u64(record.satoshis).to_vec()),
          )?;
        }

        // One point lookup, not an iterator seek.
        //
        // This used to be scan_prefix("{outpoint}|") over per-inscription keys.
        // Measured on the live index: ~2,100 of those per block at 40.6 us each,
        // 29.7% of all indexing time. Seeks cannot use bloom filters and must
        // position in every LSM level, so the cost grew with the database.
        // Storing the whole list under the outpoint makes it a point get, which
        // the store serves at ~1.4M/s against ~25k/s for seeks.
        let scan_start = Instant::now();
        let existing = inscriptions_by_outpoint.get(prev_key)?;
        SCAN_NS.fetch_add(scan_start.elapsed().as_nanos() as u64, AtomicOrdering::Relaxed);
        SCAN_COUNT.fetch_add(1, AtomicOrdering::Relaxed);

        let entries: Vec<(u64, String)> = match &existing {
          Some(raw) => {
            bincode::deserialize(raw.as_ref()).context("decode inscriptions_by_outpoint")?
          }
          None => Vec::new(),
        };
        let had_entries = !entries.is_empty();

        for (rel_offset, inscription_id) in entries {

          if let Some(raw) = inscriptions_by_id.get(inscription_id.as_bytes())? {
            let rec = decode_inscription_record(raw.as_ref())?;
            if !rec.address.is_empty() {
              let addr_insc_key = format!("{}|{}", rec.address, rec.id);
              undo.remove(
                "inscriptions_by_address",
                inscriptions_by_address,
                addr_insc_key.as_bytes(),
              )?;
            }

            carried.push(CarriedInscription {
              id: rec.id,
              absolute_offset: input_value.saturating_add(rel_offset),
              content_type: rec.content_type,
              delegate: rec.delegate,
            });
          }
        }

        // The whole list lives under one key now, so spending the output is a
        // single remove instead of one per inscription.
        if had_entries {
          // `existing` is the value just read for this key.
          undo.remove_known(
            "inscriptions_by_outpoint",
            inscriptions_by_outpoint,
            prev_key,
            existing.as_ref().map(|v| v.to_vec()),
          )?;
        }

        input_value = input_value.saturating_add(record.satoshis);
      }
    }

    // Dunes: the reference's rules (dunes.rs), from the first Dune block, and
    // only once the replay has rebuilt the state they build on.
    let mut dune_events = Vec::new();
    if let Some(dune_index) = dune_index.as_ref() {
      let mut st = dunes::TreeState {
        meta: dune_meta_by_id,
        entries: dune_entry_by_id,
        balances: dune_balances_by_outpoint,
        index: dune_index,
        undo,
      };
      let mut raw = Vec::new();
      dunes::index_tx(&mut st, tx, tx_index, height, block_time, config.first_dune_height, &mut raw)?;
      for e in raw {
        if let Some(entry) = dunes::State::entry(&mut st, e.id)? {
          dune_events.push((entry.public_id(), e));
        }
      }
    }
    for (dune_id, e) in dune_events {
      let event = ActivityEvent {
        kind: e.kind.to_string(),
        amount: e.amount.to_string(),
        from: String::new(),
        to: String::new(),
        inscription_id: String::new(),
        txid: tx.txid.clone(),
        height,
        time: block_time,
      };
      record_activity(token_activity, undo, &dune_scope(&dune_id), tx_index, e.kind, &event)?;
    }

    PHASE_INPUTS_NS.fetch_add(inputs_start.elapsed().as_nanos() as u64, AtomicOrdering::Relaxed);

    let script_start = Instant::now();
    // As ord-dogecoin: a transaction whose inputs already carry an inscription
    // on their very first sat cannot reveal one, so it is not read for one
    // (and does not take part in a reveal chain).
    let parsed_inscription = if carried.iter().any(|c| c.absolute_offset == 0) {
      None
    } else {
      process_inscription_candidate(tx, prep.script_sig.as_deref(), partial_inscription_chain, undo)?
    };
    let new_inscription_id = parsed_inscription
      .as_ref()
      .map(|p| format!("{}i0", p.inscription_txid));
    if let Some(parsed) = parsed_inscription.as_ref() {
      if carried.iter().all(|c| c.absolute_offset != 0) {
        let inscription_id = format!("{}i0", parsed.inscription_txid);
        // A reveal whose outputs are worth nothing sends its first sat to the
        // fees. ord-dogecoin numbers it in the coinbase pass, after the
        // block's other inscriptions (see `insc_index::COINBASE_PASS`).
        let to_fees = prep.outs.iter().all(|o| o.satoshis == 0);
        record_new_inscription(
          config,
          &NewInscriptionTrees { inscriptions_by_id, inscription_content, inscription_seq, inscription_fields, inscription_children },
          parsed,
          &inscription_id,
          &carried,
          height,
          insc_index::seq_position(tx_index as u32, to_fees),
          block_time,
          undo,
        )?;
        carried.push(CarriedInscription {
          id: inscription_id,
          absolute_offset: 0,
          content_type: parsed.content_type.clone(),
          delegate: parsed.delegate.clone(),
        });
      }
    }

    carried.sort_by_key(|c| c.absolute_offset);
    PHASE_SCRIPT_NS.fetch_add(script_start.elapsed().as_nanos() as u64, AtomicOrdering::Relaxed);

    let outputs_start = Instant::now();
    let mut output_start = 0u64;
    let mut assigned = vec![false; carried.len()];

    for (vout_index, vout) in tx.vout.iter().enumerate() {
      // All of this was precomputed in parallel by prepare_block: satoshi
      // conversion, outpoint and address key strings, and the serialized UTXO
      // record. The sequential pass only performs the store writes.
      let pout = &prep.outs[vout_index];
      let satoshis = pout.satoshis;
      let outpoint = &pout.outpoint;
      let address = &pout.address;

      // Both keys are derived from this transaction's (txid, vout), which is
      // new by construction - so skip the undo read.
      undo.insert_new(
        "utxo_by_outpoint",
        utxo_by_outpoint,
        outpoint.as_bytes(),
        pout.utxo_bytes.clone(),
      )?;
      if !address.is_empty() {
        undo.insert_new(
          "outpoints_by_address",
          outpoints_by_address,
          pout.addr_key.as_bytes(),
          encode_u64(satoshis).to_vec(),
        )?;
      }

      let output_end = output_start.saturating_add(satoshis);
      // Inscriptions landing on this output, written as one list under the
      // outpoint key rather than one key each.
      let mut outpoint_inscriptions: Vec<(u64, String)> = Vec::new();

      for (i, c) in carried.iter().enumerate() {
        if c.absolute_offset >= output_start && c.absolute_offset < output_end {
          let offset = c.absolute_offset - output_start;
          let rec = InscriptionRecord {
            id: c.id.clone(),
            txid: tx.txid.clone(),
            vout: vout.n,
            offset,
            satoshis,
            content_type: c.content_type.clone(),
            address: address.clone(),
            delegate: c.delegate.clone(),
          };

          undo.insert(
            "inscriptions_by_id",
            inscriptions_by_id,
            rec.id.as_bytes(),
            bincode::serialize(&rec)?,
          )?;
          outpoint_inscriptions.push((offset, rec.id.clone()));
          if !rec.address.is_empty() {
            let addr_insc_key = format!("{}|{}", rec.address, rec.id);
            undo.insert(
              "inscriptions_by_address",
              inscriptions_by_address,
              addr_insc_key.as_bytes(),
              Vec::<u8>::new(),
            )?;
          }

          if let Some(parsed) = parsed_inscription.as_ref()
            && new_inscription_id.as_deref() == Some(rec.id.as_str())
            && rec.offset == 0
          {
            apply_reveal_hooks(&hook_trees, &parsed.body, &rec, &tx.txid, height, block_time, tx_index, undo)?;
          }

          if rec.id != format!("{}i0", tx.txid) {
            let moved = process_drc20_transfer_move_with_undo(
              drc20_balance,
              drc20_transferable_by_id,
              &rec.id,
              &rec.address,
              Some(&mut *undo),
            )?;
            if let Some(m) = moved {
              let event = ActivityEvent {
                kind: "transfer".to_string(),
                amount: m.amount.to_string(),
                from: m.from,
                to: m.to,
                inscription_id: rec.id.clone(),
                txid: tx.txid.clone(),
                height,
                time: block_time,
              };
              record_activity(token_activity, undo, &drc20_scope(&m.tick), tx_index, &format!("{}|transfer", rec.id), &event)?;
            }

            // A dogemap is owned by whoever holds the claiming inscription, so
            // a move of that inscription is a transfer of the dogemap.
            move_dogemap_owner_with_undo(
              dogemap_by_number,
              dogemap_by_inscription,
              dogemap_by_address,
              &rec.id,
              &rec.address,
              undo,
            )?;
          }

          assigned[i] = true;
        }
      }

      // One write for every inscription on this output. The key is this
      // transaction's outpoint, so it is new by construction.
      if !outpoint_inscriptions.is_empty() {
        undo.insert_new(
          "inscriptions_by_outpoint",
          inscriptions_by_outpoint,
          outpoint.as_bytes(),
          bincode::serialize(&outpoint_inscriptions)?,
        )?;
      }

      output_start = output_end;
    }

    for (i, c) in carried.iter().enumerate() {
      if assigned[i] {
        continue;
      }

      let lost = InscriptionRecord {
        id: c.id.clone(),
        txid: tx.txid.clone(),
        vout: u32::MAX,
        offset: c.absolute_offset,
        satoshis: 0,
        content_type: c.content_type.clone(),
        address: String::new(),
        delegate: c.delegate.clone(),
      };
      undo.insert(
        "inscriptions_by_id",
        inscriptions_by_id,
        lost.id.as_bytes(),
        bincode::serialize(&lost)?,
      )?;

      // A transfer inscription spent as fee settles back to its sender (an
      // empty destination), as the reference indexers do. Without this its
      // amount stayed locked as transferable for good.
      if lost.id != format!("{}i0", tx.txid) {
        let moved = process_drc20_transfer_move_with_undo(
          drc20_balance,
          drc20_transferable_by_id,
          &lost.id,
          "",
          Some(&mut *undo),
        )?;
        if let Some(m) = moved {
          let event = ActivityEvent {
            kind: "transfer".to_string(),
            amount: m.amount.to_string(),
            from: m.from,
            to: m.to,
            inscription_id: lost.id.clone(),
            txid: tx.txid.clone(),
            height,
            time: block_time,
          };
          record_activity(token_activity, undo, &drc20_scope(&m.tick), tx_index, &format!("{}|transfer", lost.id), &event)?;
        }
      }
    }
    PHASE_OUTPUTS_NS.fetch_add(outputs_start.elapsed().as_nanos() as u64, AtomicOrdering::Relaxed);
  }

  // ord-dogecoin's coinbase pass. It processes the coinbase after the block's
  // other transactions and reads its input like any input 0, so a coinbase
  // whose script opens an envelope reveals an inscription (`<coinbase txid>i0`)
  // numbered after every other inscription of the block. Block 6,582,895
  // (0x64726f) is the first whose BIP34 height push spells `ord`, so from
  // there a miner can make a coinbase an inscription. The coinbase spends no
  // chain (it has no previous txid), but it can start one, keyed by its own
  // txid, that a later spend of its outputs continues.
  //
  // Nothing in this block can spend the coinbase's outputs, so writing to them
  // after the loop changes nothing the loop read.
  if let Some(coinbase) = txs.first()
    && let Some(script) = decode_coinbase_script(coinbase)
    && let Some(parsed) = process_inscription_candidate(coinbase, Some(&script), partial_inscription_chain, undo)?
  {
    let inscription_id = format!("{}i0", parsed.inscription_txid);
    record_new_inscription(
      config,
      &NewInscriptionTrees { inscriptions_by_id, inscription_content, inscription_seq, inscription_fields, inscription_children },
      &parsed,
      &inscription_id,
      &[],
      height,
      insc_index::seq_position(0, true),
      block_time,
      undo,
    )?;
    // It sits on the coinbase's first sat, the subsidy's first: the first
    // output worth anything holds it at offset 0.
    let landed = prepared[0].outs.iter().zip(&coinbase.vout).find(|(o, _)| o.satoshis > 0);
    let rec = match landed {
      Some((out, vout)) => InscriptionRecord {
        id: inscription_id.clone(),
        txid: coinbase.txid.clone(),
        vout: vout.n,
        offset: 0,
        satoshis: out.satoshis,
        content_type: parsed.content_type.clone(),
        address: out.address.clone(),
        delegate: parsed.delegate.clone(),
      },
      None => InscriptionRecord {
        id: inscription_id.clone(),
        txid: coinbase.txid.clone(),
        vout: u32::MAX,
        offset: 0,
        satoshis: 0,
        content_type: parsed.content_type.clone(),
        address: String::new(),
        delegate: parsed.delegate.clone(),
      },
    };
    undo.insert("inscriptions_by_id", inscriptions_by_id, rec.id.as_bytes(), bincode::serialize(&rec)?)?;
    if let Some((out, _)) = landed {
      let mut list: Vec<(u64, String)> = match inscriptions_by_outpoint.get(out.outpoint.as_bytes())? {
        Some(raw) => bincode::deserialize(raw.as_ref()).context("decode inscriptions_by_outpoint")?,
        None => Vec::new(),
      };
      list.insert(0, (0, rec.id.clone()));
      undo.insert("inscriptions_by_outpoint", inscriptions_by_outpoint, out.outpoint.as_bytes(), bincode::serialize(&list)?)?;
      if !rec.address.is_empty() {
        let addr_insc_key = format!("{}|{}", rec.address, rec.id);
        undo.insert("inscriptions_by_address", inscriptions_by_address, addr_insc_key.as_bytes(), Vec::<u8>::new())?;
      }
      apply_reveal_hooks(&hook_trees, &parsed.body, &rec, &coinbase.txid, height, block_time, 0, undo)?;
    }
  }

  Ok(())
}

/// The trees a newly made inscription's own rows go in.
struct NewInscriptionTrees<'a> {
  inscriptions_by_id: &'a store::Tree,
  inscription_content: &'a store::Tree,
  inscription_seq: &'a store::Tree,
  inscription_fields: &'a store::Tree,
  inscription_children: &'a store::Tree,
}

/// Key of a child under its parent in `inscription_children`: the child's
/// place in chain order, so a parent's children list in the order they were
/// made (as ord lists them). The value is the child's id.
pub(crate) fn child_key(parent: &str, height: u64, position: u32) -> String {
  format!("{parent}|{height:010}|{position:010}")
}

/// Writes what a new inscription is, apart from where it sits: its content,
/// its place in chain order (`position`, see `insc_index::seq_position`) and,
/// if its envelope has any, its ord tags with its provenance.
///
/// `spent` is what the reveal transaction's inputs carry. ord makes a child of
/// a parent only when the reveal spends the parent: holding it is the proof.
/// A parent the envelope names but the reveal does not spend is kept as an
/// unproven claim and makes no child link.
#[allow(clippy::too_many_arguments)]
fn record_new_inscription(
  config: &Config,
  t: &NewInscriptionTrees<'_>,
  parsed: &ParsedInscriptionData,
  inscription_id: &str,
  spent: &[CarriedInscription],
  height: u64,
  position: u32,
  block_time: u64,
  undo: &mut UndoRecorder,
) -> Result<()> {
  if config.content_store == "full" {
    let content = InscriptionContentRecord {
      content_type: parsed.content_type.clone(),
      body: parsed.body.clone(),
      delegate: parsed.delegate.clone(),
    };
    let serialized = bincode::serialize(&content)?;
    BYTES_CONTENT.fetch_add(serialized.len() as u64, AtomicOrdering::Relaxed);
    undo.insert("inscription_content", t.inscription_content, inscription_id.as_bytes(), serialized)?;
  }

  // Chain order, for numbering. The key is this block's height and this
  // transaction's place in it, so nothing can be there already.
  let kinds = insc_index::kinds_for_new(t.inscriptions_by_id, &parsed.content_type, &parsed.body, parsed.delegate.as_deref())?;
  undo.insert_new(
    "inscription_seq",
    t.inscription_seq,
    &insc_index::seq_key(height, position),
    insc_index::seq_value(inscription_id, kinds, block_time)?,
  )?;

  let fields = inscription_fields_of(&parsed.tags, inscription_id, spent);
  if fields.is_empty() {
    return Ok(());
  }
  for parent in &fields.parents {
    undo.insert_new(
      "inscription_children",
      t.inscription_children,
      child_key(parent, height, position).as_bytes(),
      inscription_id.as_bytes().to_vec(),
    )?;
  }
  undo.insert("inscription_fields", t.inscription_fields, inscription_id.as_bytes(), bincode::serialize(&fields)?)?;
  Ok(())
}

/// The stored fields of a new inscription: its tags, with each named parent
/// sorted into proven (the reveal spends it) or unproven, each once, never
/// the inscription itself.
fn inscription_fields_of(tags: &EnvelopeTags, inscription_id: &str, spent: &[CarriedInscription]) -> InscriptionFields {
  let lossy = |b: &Option<Vec<u8>>| b.as_deref().map(|v| String::from_utf8_lossy(v).into_owned());
  let mut fields = InscriptionFields {
    metaprotocol: lossy(&tags.metaprotocol),
    content_encoding: lossy(&tags.content_encoding),
    property_encoding: lossy(&tags.property_encoding),
    metadata: tags.metadata.clone(),
    properties: tags.properties.clone(),
    ..Default::default()
  };
  for parent in &tags.parents {
    if parent == inscription_id || fields.parents.contains(parent) || fields.unproven_parents.contains(parent) {
      continue;
    }
    if spent.iter().any(|c| &c.id == parent) {
      fields.parents.push(parent.clone());
    } else {
      fields.unproven_parents.push(parent.clone());
    }
  }
  fields
}

/// The trees the protocol hooks of a new inscription write.
struct RevealHookTrees<'a> {
  drc20_token_info: &'a store::Tree,
  drc20_balance: &'a store::Tree,
  drc20_transferable_by_id: &'a store::Tree,
  drc20_deploy: &'a store::Tree,
  token_activity: &'a store::Tree,
  dogemap_by_number: &'a store::Tree,
  dogemap_by_inscription: &'a store::Tree,
  dogemap_by_address: &'a store::Tree,
}

/// DRC-20 and dogemap for a newly made inscription that landed at offset 0 of
/// an output (`rec` is where it landed).
#[allow(clippy::too_many_arguments)]
fn apply_reveal_hooks(
  t: &RevealHookTrees<'_>,
  body: &[u8],
  rec: &InscriptionRecord,
  txid: &str,
  height: u64,
  block_time: u64,
  tx_index: usize,
  undo: &mut UndoRecorder,
) -> Result<()> {
  if let Some(action) = parse_drc20_action(&rec.content_type, body) {
    let applied = apply_drc20_new_action_with_undo(
      t.drc20_token_info,
      t.drc20_balance,
      t.drc20_transferable_by_id,
      &rec.address,
      &rec.id,
      action,
      height,
      Some(&mut *undo),
    )?;
    if let Some(applied) = applied {
      let (tick, kind, amount, from, to) = match &applied {
        Drc20Applied::Deploy { tick, supply } => (tick, "deploy", *supply, String::new(), rec.address.clone()),
        Drc20Applied::Mint { tick, amount } => (tick, "mint", *amount, String::new(), rec.address.clone()),
        Drc20Applied::Inscribe { tick, amount } => (tick, "inscribe-transfer", *amount, rec.address.clone(), String::new()),
      };
      if let Drc20Applied::Deploy { .. } = applied {
        let deploy = Drc20Deploy {
          inscription_id: rec.id.clone(),
          txid: txid.to_string(),
          deployer: rec.address.clone(),
          height,
          time: block_time,
        };
        undo.insert("drc20_deploy", t.drc20_deploy, tick.as_bytes(), bincode::serialize(&deploy)?)?;
      }
      let event = ActivityEvent {
        kind: kind.to_string(),
        amount: amount.to_string(),
        from,
        to,
        inscription_id: rec.id.clone(),
        txid: txid.to_string(),
        height,
        time: block_time,
      };
      record_activity(t.token_activity, undo, &drc20_scope(tick), tx_index, &format!("{}|{kind}", rec.id), &event)?;
    }
  }

  // Dogemap claim. Same position as the DRC-20 hook: a newly created
  // inscription sitting at offset 0 of this output.
  if let Some(number) = parse_dogemap_number(body) {
    let claimed = apply_dogemap_claim_with_undo(
      t.dogemap_by_number,
      t.dogemap_by_inscription,
      t.dogemap_by_address,
      number,
      &rec.id,
      txid,
      &rec.address,
      height,
      block_time,
      undo,
    )?;
    if claimed {
      debug!("dogemap {} claimed by {} at height {}", number, rec.id, height);
    }
  }
  Ok(())
}

/// Where, when and by whom a DRC-20 token was deployed.
#[derive(Debug, Serialize, Deserialize, Clone, PartialEq, Eq)]
pub struct Drc20Deploy {
  pub inscription_id: String,
  pub txid: String,
  /// Address the deploy inscription was created at.
  pub deployer: String,
  pub height: u64,
  pub time: u64,
}

/// One protocol event for a token, as recorded while indexing. Amounts are
/// raw integers (scaled by the token's decimals or divisibility), as strings.
#[derive(Debug, Serialize, Deserialize, Clone, PartialEq, Eq)]
pub struct ActivityEvent {
  pub kind: String,
  pub amount: String,
  pub from: String,
  pub to: String,
  pub inscription_id: String,
  pub txid: String,
  pub height: u64,
  pub time: u64,
}

pub fn drc20_scope(tick: &str) -> String {
  format!("T|{tick}")
}

pub fn dune_scope(dune_id: &str) -> String {
  format!("D|{dune_id}")
}

/// Keys sort newest first: by height, then by position in the block, both
/// inverted so a forward scan reads the latest events first and can stop.
/// Ticks (see `canonical_tick`) and dune ids contain no '|', so a scope plus
/// '|' is an unambiguous prefix whatever the tick's length.
fn activity_key(scope: &str, height: u64, tx_index: usize, discriminator: &str) -> String {
  format!(
    "{scope}|{:020}|{:010}|{discriminator}",
    u64::MAX - height,
    u32::MAX - (tx_index as u32)
  )
}

/// Records one event. Through the undo log, so a reorg or crash rollback
/// removes it along with the state change it describes.
fn record_activity(
  tree: &store::Tree,
  undo: &mut UndoRecorder,
  scope: &str,
  tx_index: usize,
  discriminator: &str,
  event: &ActivityEvent,
) -> Result<()> {
  let key = activity_key(scope, event.height, tx_index, discriminator);
  undo.insert("token_activity", tree, key.as_bytes(), bincode::serialize(event)?)
}

fn is_op_return(vout: &RpcVout) -> bool {
  vout
    .script_pub_key
    .asm
    .as_deref()
    .map(|asm| asm.starts_with("OP_RETURN"))
    .unwrap_or(false)
}

fn parse_drc20_action(content_type: &str, body: &[u8]) -> Option<Drc20Action> {
  if !(content_type.starts_with("text/plain") || content_type.starts_with("application/json")) {
    return None;
  }
  if body.len() < 40 {
    return None;
  }

  let s = str::from_utf8(body).ok()?;
  let v: Value = serde_json::from_str(s).ok()?;

  if v.get("p")?.as_str()? != DRC20_PROTOCOL.as_str() {
    return None;
  }

  match v.get("op")?.as_str()? {
    "deploy" => Some(Drc20Action::Deploy {
      tick: v.get("tick")?.as_str()?.to_string(),
      max_supply: v.get("max")?.as_str()?.to_string(),
      mint_limit: v.get("lim").and_then(|x| x.as_str()).map(|x| x.to_string()),
      decimals: v.get("dec").and_then(|x| x.as_str()).map(|x| x.to_string()),
    }),
    "mint" => Some(Drc20Action::Mint {
      tick: v.get("tick")?.as_str()?.to_string(),
      amount: v.get("amt")?.as_str()?.to_string(),
    }),
    "transfer" => Some(Drc20Action::TransferInscribe {
      tick: v.get("tick")?.as_str()?.to_string(),
      amount: v.get("amt")?.as_str()?.to_string(),
    }),
    _ => None,
  }
}

fn dune_name(mut n: u128) -> String {
  if n == u128::MAX {
    return "BCGDENLQRQWDSLRUGSNLBTMFIJAV".to_string();
  }
  n = n.saturating_add(1);
  let mut symbol = String::new();
  while n > 0 {
    let ch = (b'A' + ((n - 1) % 26) as u8) as char;
    symbol.push(ch);
    n = (n - 1) / 26;
  }
  symbol.chars().rev().collect()
}

fn apply_spacers(name: &str, spacers: u32) -> String {
  let mut out = String::new();
  for (i, c) in name.chars().enumerate() {
    out.push(c);
    if i < name.len().saturating_sub(1) && (spacers & (1 << i)) != 0 {
      out.push('\u{2022}');
    }
  }
  out
}

fn apply_drc20_new_action(
  token_tree: &store::Tree,
  balance_tree: &store::Tree,
  transferable_tree: &store::Tree,
  address: &str,
  inscription_id: &str,
  action: Drc20Action,
) -> Result<()> {
  apply_drc20_new_action_with_undo(
    token_tree,
    balance_tree,
    transferable_tree,
    address,
    inscription_id,
    action,
    EXTENDED_TICK_ACTIVATION_HEIGHT,
    None,
  )
  .map(|_| ())
}

/// What a DRC-20 inscription did, when it was accepted. Returned so the
/// caller can record it; deciding validity stays entirely in here.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Drc20Applied {
  Deploy { tick: String, supply: u128 },
  Mint { tick: String, amount: u128 },
  Inscribe { tick: String, amount: u128 },
}

/// The deploy rules, shared by indexing and the deploy backfill so both
/// accept exactly the same deploys: decimals default to 18 and may not exceed
/// it, supply must be non-zero, and the per-mint limit defaults to the supply
/// and must be non-zero. Returns (supply, limit, decimals).
fn validate_drc20_deploy(max_supply: &str, mint_limit: Option<&str>, decimals: Option<&str>) -> Option<(u128, u128, u8)> {
  let dec = decimals.unwrap_or("18").parse::<u8>().ok()?;
  if dec > 18 {
    return None;
  }
  // As ord-dogecoin: max and lim may not exceed u64::MAX whole tokens. A
  // deploy over it is invalid, so a later deploy of the tick can still count.
  let cap = u128::from(u64::MAX) * 10u128.pow(dec.into());
  let supply = parse_decimal_amount(max_supply, dec).ok()?;
  if supply == 0 || supply > cap {
    return None;
  }
  let limit = parse_decimal_amount(mint_limit.unwrap_or(max_supply), dec).ok()?;
  if limit == 0 || limit > cap {
    return None;
  }
  Some((supply, limit, dec))
}

fn apply_drc20_new_action_with_undo(
  token_tree: &store::Tree,
  balance_tree: &store::Tree,
  transferable_tree: &store::Tree,
  address: &str,
  inscription_id: &str,
  action: Drc20Action,
  height: u64,
  mut undo: Option<&mut UndoRecorder>,
) -> Result<Option<Drc20Applied>> {
  if address.is_empty() {
    return Ok(None);
  }
  let named = match &action {
    Drc20Action::Deploy { tick, .. } | Drc20Action::Mint { tick, .. } | Drc20Action::TransferInscribe { tick, .. } => tick,
  };
  if !drc20_tick_active_at(named, height) {
    return Ok(None);
  }

  let applied = match action {
    Drc20Action::Deploy {
      tick,
      max_supply,
      mint_limit,
      decimals,
    } => {
      let Ok(tick) = canonical_tick(&tick) else {
        return Ok(None);
      };
      let tk = token_key(&tick);
      if token_tree.get(tk.as_bytes())?.is_some() {
        return Ok(None);
      }

      let Some((supply, limit, dec)) =
        validate_drc20_deploy(&max_supply, mint_limit.as_deref(), decimals.as_deref())
      else {
        return Ok(None);
      };

      let info = Drc20TokenInfo {
        tick,
        supply,
        minted: 0,
        limit_per_mint: limit,
        decimals: dec,
      };

      if let Some(u) = undo.as_deref_mut() {
        u.insert(
          "drc20_token_info",
          token_tree,
          tk.as_bytes(),
          bincode::serialize(&info)?,
        )?;
      } else {
        token_tree.insert(tk.as_bytes(), bincode::serialize(&info)?)?;
      }
      Drc20Applied::Deploy { tick: info.tick, supply }
    }
    Drc20Action::Mint { tick, amount } => {
      let Ok(tick) = canonical_tick(&tick) else {
        return Ok(None);
      };
      let tk = token_key(&tick);
      let Some(raw) = token_tree.get(tk.as_bytes())? else {
        return Ok(None);
      };
      let mut info: Drc20TokenInfo = bincode::deserialize(raw.as_ref())?;

      let Ok(amt) = parse_decimal_amount(&amount, info.decimals) else {
        return Ok(None);
      };
      if amt == 0 {
        return Ok(None);
      }
      if amt > info.limit_per_mint {
        return Ok(None);
      }
      if info.minted >= info.supply {
        return Ok(None);
      }

      let allowed = std::cmp::min(amt, info.supply.saturating_sub(info.minted));
      if allowed == 0 {
        return Ok(None);
      }

      info.minted = info.minted.saturating_add(allowed);
      if let Some(u) = undo.as_deref_mut() {
        u.insert(
          "drc20_token_info",
          token_tree,
          tk.as_bytes(),
          bincode::serialize(&info)?,
        )?;
      } else {
        token_tree.insert(tk.as_bytes(), bincode::serialize(&info)?)?;
      }

      let bk = balance_key(address, &tick);
      let mut bal = match balance_tree.get(bk.as_bytes())? {
        Some(v) => bincode::deserialize::<Drc20Balance>(v.as_ref())?,
        None => Drc20Balance {
          tick: tick.clone(),
          overall: 0,
          transferable: 0,
        },
      };
      bal.overall = bal.overall.saturating_add(allowed);
      if let Some(u) = undo.as_deref_mut() {
        u.insert(
          "drc20_balance",
          balance_tree,
          bk.as_bytes(),
          bincode::serialize(&bal)?,
        )?;
      } else {
        balance_tree.insert(bk.as_bytes(), bincode::serialize(&bal)?)?;
      }
      Drc20Applied::Mint { tick, amount: allowed }
    }
    Drc20Action::TransferInscribe { tick, amount } => {
      let Ok(tick) = canonical_tick(&tick) else {
        return Ok(None);
      };
      let tk = token_key(&tick);
      let Some(raw) = token_tree.get(tk.as_bytes())? else {
        return Ok(None);
      };
      let info: Drc20TokenInfo = bincode::deserialize(raw.as_ref())?;

      let Ok(amt) = parse_decimal_amount(&amount, info.decimals) else {
        return Ok(None);
      };
      if amt == 0 || amt > info.supply {
        return Ok(None);
      }

      let bk = balance_key(address, &tick);
      let Some(raw_bal) = balance_tree.get(bk.as_bytes())? else {
        return Ok(None);
      };
      let mut bal: Drc20Balance = bincode::deserialize(raw_bal.as_ref())?;
      let available = bal.overall.saturating_sub(bal.transferable);
      if available < amt {
        return Ok(None);
      }

      bal.transferable = bal.transferable.saturating_add(amt);
      if let Some(u) = undo.as_deref_mut() {
        u.insert(
          "drc20_balance",
          balance_tree,
          bk.as_bytes(),
          bincode::serialize(&bal)?,
        )?;
      } else {
        balance_tree.insert(bk.as_bytes(), bincode::serialize(&bal)?)?;
      }

      let lock = Drc20Transferable {
        inscription_id: inscription_id.to_string(),
        tick: tick.clone(),
        amount: amt,
        owner: address.to_string(),
      };
      if let Some(u) = undo.as_deref_mut() {
        u.insert(
          "drc20_transferable_by_id",
          transferable_tree,
          inscription_id.as_bytes(),
          bincode::serialize(&lock)?,
        )?;
      } else {
        transferable_tree.insert(inscription_id.as_bytes(), bincode::serialize(&lock)?)?;
      }
      Drc20Applied::Inscribe { tick, amount: amt }
    }
  };

  Ok(Some(applied))
}

fn process_drc20_transfer_move(
  balance_tree: &store::Tree,
  transferable_tree: &store::Tree,
  inscription_id: &str,
  destination_address: &str,
) -> Result<()> {
  process_drc20_transfer_move_with_undo(
    balance_tree,
    transferable_tree,
    inscription_id,
    destination_address,
    None,
  )
  .map(|_| ())
}

/// A completed DRC-20 transfer, returned so the caller can record it.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Drc20Moved {
  tick: String,
  amount: u128,
  from: String,
  to: String,
}

fn process_drc20_transfer_move_with_undo(
  balance_tree: &store::Tree,
  transferable_tree: &store::Tree,
  inscription_id: &str,
  destination_address: &str,
  mut undo: Option<&mut UndoRecorder>,
) -> Result<Option<Drc20Moved>> {
  let Some(raw_lock) = transferable_tree.get(inscription_id.as_bytes())? else {
    return Ok(None);
  };
  let lock: Drc20Transferable = bincode::deserialize(raw_lock.as_ref())?;

  let from_bk = balance_key(&lock.owner, &lock.tick);
  let Some(raw_from) = balance_tree.get(from_bk.as_bytes())? else {
    if let Some(u) = undo.as_deref_mut() {
      u.remove("drc20_transferable_by_id", transferable_tree, inscription_id.as_bytes())?;
    } else {
      transferable_tree.remove(inscription_id.as_bytes())?;
    }
    return Ok(None);
  };
  let mut from: Drc20Balance = bincode::deserialize(raw_from.as_ref())?;

  if from.overall < lock.amount || from.transferable < lock.amount {
    if let Some(u) = undo.as_deref_mut() {
      u.remove("drc20_transferable_by_id", transferable_tree, inscription_id.as_bytes())?;
    } else {
      transferable_tree.remove(inscription_id.as_bytes())?;
    }
    return Ok(None);
  }

  from.overall = from.overall.saturating_sub(lock.amount);
  from.transferable = from.transferable.saturating_sub(lock.amount);
  if let Some(u) = undo.as_deref_mut() {
    u.insert(
      "drc20_balance",
      balance_tree,
      from_bk.as_bytes(),
      bincode::serialize(&from)?,
    )?;
  } else {
    balance_tree.insert(from_bk.as_bytes(), bincode::serialize(&from)?)?;
  }

  // Same behavior as Wonky's redirect-to-sender when sent to coinbase/no receiver.
  let receiver = if destination_address.is_empty() {
    lock.owner.clone()
  } else {
    destination_address.to_string()
  };

  let to_bk = balance_key(&receiver, &lock.tick);
  let mut to = match balance_tree.get(to_bk.as_bytes())? {
    Some(v) => bincode::deserialize::<Drc20Balance>(v.as_ref())?,
    None => Drc20Balance {
      tick: lock.tick.clone(),
      overall: 0,
      transferable: 0,
    },
  };
  to.overall = to.overall.saturating_add(lock.amount);
  if let Some(u) = undo.as_deref_mut() {
    u.insert(
      "drc20_balance",
      balance_tree,
      to_bk.as_bytes(),
      bincode::serialize(&to)?,
    )?;
    u.remove("drc20_transferable_by_id", transferable_tree, inscription_id.as_bytes())?;
  } else {
    balance_tree.insert(to_bk.as_bytes(), bincode::serialize(&to)?)?;
    transferable_tree.remove(inscription_id.as_bytes())?;
  }
  Ok(Some(Drc20Moved {
    tick: lock.tick,
    amount: lock.amount,
    from: lock.owner,
    to: receiver,
  }))
}

/// Shortest and longest DRC-20 tick, in UTF-8 bytes (as named, before case
/// folding). 4-byte ticks from the first inscription height; 1, 2, 3, 5 and 6
/// byte ticks only from EXTENDED_TICK_ACTIVATION_HEIGHT.
pub const DRC20_TICK_MIN_BYTES: usize = 1;
pub const DRC20_TICK_MAX_BYTES: usize = 6;

/// Dogecoin mainnet height from which DRC-20 ticks of 1, 2, 3, 5 and 6 UTF-8
/// bytes are valid. 4-byte ticks are valid from the first inscription height
/// (4,600,000); a deploy, mint or transfer naming a tick of any other length
/// inscribed below this height is invalid and ignored.
pub const EXTENDED_TICK_ACTIVATION_HEIGHT: u64 = 6_495_900;
/// The one tick length valid before EXTENDED_TICK_ACTIVATION_HEIGHT.
pub const DRC20_LEGACY_TICK_BYTES: usize = 4;

/// Whether an operation naming this tick (as inscribed, before case folding)
/// may apply in a block at this height.
pub fn drc20_tick_active_at(tick: &str, height: u64) -> bool {
  tick.as_bytes().len() == DRC20_LEGACY_TICK_BYTES || height >= EXTENDED_TICK_ACTIVATION_HEIGHT
}

/// The tick a DRC-20 operation names, as stored. Ticks are 1 to 6 UTF-8
/// bytes and may not contain '|', which separates the parts of the keys they
/// are stored under. Ticks match without regard to case, Unicode letters
/// included, as in ord-dogecoin (which compares lowercased ticks): "φOG" and
/// "ΦOG" are one token. Lowercasing first and then uppercasing only ASCII
/// keeps every plain tick exactly as before.
pub fn canonical_tick(tick: &str) -> Result<String> {
  let len = tick.as_bytes().len();
  if !(DRC20_TICK_MIN_BYTES..=DRC20_TICK_MAX_BYTES).contains(&len) {
    bail!("invalid tick length");
  }
  if tick.contains('|') {
    bail!("invalid tick character");
  }
  Ok(tick.to_lowercase().to_ascii_uppercase())
}

fn parse_decimal_amount(s: &str, decimals: u8) -> Result<u128> {
  let s = s.trim();
  if s.is_empty() {
    bail!("empty amount");
  }
  if s.starts_with('-') {
    bail!("negative amount");
  }

  let mut parts = s.split('.');
  let int_part = parts.next().unwrap_or_default();
  let frac_part = parts.next();
  if parts.next().is_some() {
    bail!("invalid decimal format");
  }

  if int_part.is_empty() || !int_part.chars().all(|c| c.is_ascii_digit()) {
    bail!("invalid integer part");
  }

  let int_val: u128 = int_part.parse().map_err(|_| anyhow!("integer overflow"))?;
  let base = 10u128.pow(decimals.into());
  let mut value = int_val.checked_mul(base).ok_or_else(|| anyhow!("amount overflow"))?;

  if let Some(frac) = frac_part {
    if !frac.chars().all(|c| c.is_ascii_digit()) {
      bail!("invalid fractional part");
    }
    if frac.len() > decimals as usize {
      bail!("too many decimal places");
    }

    let mut frac_norm = frac.to_string();
    while frac_norm.len() < decimals as usize {
      frac_norm.push('0');
    }

    if !frac_norm.is_empty() {
      let frac_val: u128 = frac_norm.parse().map_err(|_| anyhow!("fraction overflow"))?;
      value = value.checked_add(frac_val).ok_or_else(|| anyhow!("amount overflow"))?;
    }
  }

  Ok(value)
}

fn token_key(tick: &str) -> String {
  format!("T|{tick}")
}

fn balance_key(address: &str, tick: &str) -> String {
  format!("B|{address}|{tick}")
}

fn decode_script_sig_bytes(tx: &RpcTx) -> Option<Vec<u8>> {
  let vin0 = tx.vin.first()?;
  let script_hex = vin0.script_sig.as_ref()?.hex.as_str();
  hex::decode(script_hex).ok()
}

/// The script of a coinbase's input, if `tx` is a coinbase.
fn decode_coinbase_script(tx: &RpcTx) -> Option<Vec<u8>> {
  let vin0 = tx.vin.first()?;
  if vin0.txid.is_some() {
    return None;
  }
  hex::decode(vin0.coinbase.as_deref()?).ok()
}

#[derive(Debug)]
enum InscriptionParseOutcome {
  None,
  Partial,
  /// content_type, body, optional delegate inscription id, the other tags.
  Complete(String, Vec<u8>, Option<String>, EnvelopeTags),
}

/// Tags in the ordinals field map that are read after the body. Pointer (2)
/// is not: ord-dogecoin always reveals on the first sat of input 0.
const TAG_PARENT: u8 = 3;
const TAG_METADATA: u8 = 5;
const TAG_METAPROTOCOL: u8 = 7;
const TAG_CONTENT_ENCODING: u8 = 9;
/// Tag 11: the inscription this one delegates to.
const TAG_DELEGATE: u8 = 11;
const TAG_PROPERTIES: u8 = 17;
const TAG_PROPERTY_ENCODING: u8 = 19;

/// Decode a binary inscription id field (delegate/parent) into the display
/// form `txid iN`.
///
/// On-chain bytes are the raw 32-byte txid in internal order (the reverse of
/// the usual hex display) followed by a little-endian index with trailing
/// zeroes omitted. Rejects values that are too short, too long, or that pad
/// with a trailing zero outside the fixed 4-byte form - matching pepecoin/
/// wonky-ord so we do not invent ids that other indexers would drop.
fn decode_inscription_id_field(value: &[u8]) -> Option<String> {
  if value.len() < 32 || value.len() > 36 {
    return None;
  }
  let (txid_bytes, index_bytes) = value.split_at(32);
  if let Some(last) = index_bytes.last() {
    // Accept fixed 4-byte encoding (trailing zeroes ok) or variable length
    // with no trailing zero padding.
    if index_bytes.len() != 4 && *last == 0 {
      return None;
    }
  }
  let txid: String = txid_bytes
    .iter()
    .rev()
    .map(|b| format!("{b:02x}"))
    .collect();
  let mut index_arr = [0u8; 4];
  for (i, b) in index_bytes.iter().enumerate() {
    index_arr[i] = *b;
  }
  let index = u32::from_le_bytes(index_arr);
  Some(format!("{txid}i{index}"))
}

/// After the body is complete, remaining single-byte-key push pairs are tags,
/// read as modern ord reads them: the first value of a single tag wins,
/// metadata (5) and properties (17) are chunked and joined, parent (3) may
/// repeat. Unknown tags are skipped so a newer field does not hide a known
/// one; reading stops at the first push that is not a 1-byte key.
fn parse_trailing_fields(push_datas: &[Vec<u8>], start: usize) -> (Option<String>, EnvelopeTags) {
  let mut delegate: Option<String> = None;
  let mut tags = EnvelopeTags::default();
  let first = |slot: &mut Option<Vec<u8>>, value: &[u8]| {
    if slot.is_none() {
      *slot = Some(value.to_vec());
    }
  };
  let mut i = start;
  while i + 1 < push_datas.len() {
    let key = &push_datas[i];
    if key.len() != 1 {
      break;
    }
    let value = &push_datas[i + 1];
    match key[0] {
      // First delegate wins; later ones are ignored (same as take() on a map
      // that keeps the first value for a non-chunked tag).
      TAG_DELEGATE => {
        if delegate.is_none() {
          delegate = decode_inscription_id_field(value);
        }
      }
      TAG_PARENT => tags.parents.extend(decode_inscription_id_field(value)),
      TAG_METADATA => tags.metadata.get_or_insert_with(Vec::new).extend_from_slice(value),
      TAG_METAPROTOCOL => first(&mut tags.metaprotocol, value),
      TAG_CONTENT_ENCODING => first(&mut tags.content_encoding, value),
      TAG_PROPERTIES => tags.properties.get_or_insert_with(Vec::new).extend_from_slice(value),
      TAG_PROPERTY_ENCODING => first(&mut tags.property_encoding, value),
      _ => {}
    }
    i += 2;
  }
  (delegate, tags)
}

/// `script_sig` is the pre-decoded scriptSig from `prepare_block`; that hex
/// decode is pure and is done in parallel ahead of this sequential pass.
fn process_inscription_candidate(
  tx: &RpcTx,
  script_sig: Option<&[u8]>,
  partial_inscription_chain: &store::Tree,
  undo: &mut UndoRecorder,
) -> Result<Option<ParsedInscriptionData>> {
  let Some(script) = script_sig.map(|s| s.to_vec()) else {
    return Ok(None);
  };

  // A reveal chain continues in the transaction whose input 0 spends the
  // chain's last transaction. The chain is only taken off the books once that
  // spend actually continues it (it parses as partial or complete): any other
  // spend of the same transaction, such as its change output paid on in an
  // ordinary payment earlier in the block, must leave it in place. Dropping
  // it there lost every inscription whose next piece came after such a spend,
  // and ord-dogecoin keeps it ("ParsedInscription::None => {}").
  let prev_txid = tx.vin.first().and_then(|vin| vin.txid.clone());
  let existing = match prev_txid.as_deref() {
    Some(prev) => partial_inscription_chain
      .get(prev.as_bytes())?
      .map(|raw| bincode::deserialize::<PartialInscriptionChain>(raw.as_ref()))
      .transpose()?,
    None => None,
  };
  let continues = existing.is_some();
  let mut chain = existing.unwrap_or_else(|| PartialInscriptionChain {
    start_txid: tx.txid.clone(),
    scripts: Vec::new(),
  });

  chain.scripts.push(script);

  let outcome = parse_inscription_outcome(&chain.scripts);
  if continues && !matches!(outcome, InscriptionParseOutcome::None) {
    let prev = prev_txid.as_deref().expect("a continued chain has a previous txid");
    undo.remove("partial_inscription_chain", partial_inscription_chain, prev.as_bytes())?;
  }
  match outcome {
    InscriptionParseOutcome::Complete(content_type, body, delegate, tags) => {
      Ok(Some(ParsedInscriptionData {
        content_type,
        body,
        delegate,
        inscription_txid: chain.start_txid,
        tags,
      }))
    }
    InscriptionParseOutcome::Partial => {
      let serialized = bincode::serialize(&chain)?;
      BYTES_PARTIAL_CHAIN.fetch_add(serialized.len() as u64, AtomicOrdering::Relaxed);
      undo.insert(
        "partial_inscription_chain",
        partial_inscription_chain,
        tx.txid.as_bytes(),
        serialized,
      )?;
      Ok(None)
    }
    InscriptionParseOutcome::None => Ok(None),
  }
}

fn parse_inscription_outcome(scripts: &[Vec<u8>]) -> InscriptionParseOutcome {
  parse_inscription_outcome_with(scripts, decode_push_datas)
}

/// What a reveal chain's input-0 scriptSigs make so far, read exactly as the
/// indexer reads them. For callers outside the indexer (the mempool view).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RevealParse {
  None,
  Partial,
  Complete { content_type: String, body: Vec<u8>, delegate: Option<String> },
}

pub fn parse_reveal_scripts(scripts: &[Vec<u8>]) -> RevealParse {
  match parse_inscription_outcome(scripts) {
    InscriptionParseOutcome::None => RevealParse::None,
    InscriptionParseOutcome::Partial => RevealParse::Partial,
    InscriptionParseOutcome::Complete(content_type, body, delegate, _) => RevealParse::Complete { content_type, body, delegate },
  }
}

/// The ord tags of a complete reveal chain (parents as named, not yet checked
/// against the reveal's inputs), or None if the scripts make no inscription.
/// Separate from [`parse_reveal_scripts`] so its callers need no change.
pub fn parse_reveal_tags(scripts: &[Vec<u8>]) -> Option<EnvelopeTags> {
  match parse_inscription_outcome(scripts) {
    InscriptionParseOutcome::Complete(_, _, _, tags) => Some(tags),
    _ => None,
  }
}

/// The declared content type and piece count of a chain's first scriptSig, or
/// None if it does not open an inscription envelope.
pub fn reveal_header(script: &[u8]) -> Option<(String, usize)> {
  let push_datas = decode_push_datas(script)?;
  if push_datas.len() < 3 || push_datas[0].as_slice() != b"ord" {
    return None;
  }
  let npieces = push_data_to_number(&push_datas[1]).filter(|n| *n > 0)?;
  Some((str::from_utf8(&push_datas[2]).map(str::to_string).unwrap_or_default(), npieces))
}

/// Unfinished reveal chains the indexer holds from confirmed blocks, keyed by
/// the txid of each chain's last transaction: (first txid, scriptSigs so far).
pub fn find_partial_chains(config: &Config, tail_txids: &[String]) -> Result<HashMap<String, (String, Vec<Vec<u8>>)>> {
  let mut out = HashMap::new();
  if tail_txids.is_empty() {
    return Ok(out);
  }
  let db = open_db(&config.db_path())?;
  let tree = db.open_tree("partial_inscription_chain")?;
  for (txid, raw) in tail_txids.iter().zip(tree.multi_get(tail_txids)?) {
    if let Some(raw) = raw {
      let chain: PartialInscriptionChain = bincode::deserialize(raw.as_ref())?;
      out.insert(txid.clone(), (chain.start_txid, chain.scripts));
    }
  }
  Ok(out)
}

/// The envelope parse with a given way of reading pushes (the replay that
/// finds what ord-dogecoin's push reading changes compares two).
pub(crate) fn parse_inscription_outcome_with(scripts: &[Vec<u8>], decode: fn(&[u8]) -> Option<Vec<Vec<u8>>>) -> InscriptionParseOutcome {
  let Some(first) = scripts.first() else {
    return InscriptionParseOutcome::None;
  };
  let Some(mut push_datas) = decode(first) else {
    return InscriptionParseOutcome::None;
  };

  if push_datas.len() < 3 || push_datas[0].as_slice() != b"ord" {
    return InscriptionParseOutcome::None;
  }

  let Some(mut npieces) = push_data_to_number(&push_datas[1]) else {
    return InscriptionParseOutcome::None;
  };
  if npieces == 0 {
    return InscriptionParseOutcome::None;
  }

  // Content type is optional. Empty push, missing MIME, or non-UTF-8 bytes all
  // become "" rather than rejecting the inscription - delegate-only envelopes
  // (e.g. doggy.market bone collection) declare neither type nor body.
  let content_type = str::from_utf8(&push_datas[2])
    .map(|s| s.to_string())
    .unwrap_or_default();
  let mut body = Vec::new();
  let mut script_idx = 0usize;
  let mut idx = 3usize;

  loop {
    while npieces > 0 && idx + 1 < push_datas.len() {
      let Some(next) = push_data_to_number(&push_datas[idx]) else {
        break;
      };
      if next != npieces - 1 {
        break;
      }
      body.extend_from_slice(&push_datas[idx + 1]);
      npieces -= 1;
      idx += 2;
    }

    if npieces == 0 {
      let (delegate, tags) = parse_trailing_fields(&push_datas, idx);
      return InscriptionParseOutcome::Complete(content_type, body, delegate, tags);
    }

    script_idx += 1;
    if script_idx >= scripts.len() {
      return InscriptionParseOutcome::Partial;
    }

    let Some(next_script_pushes) = decode(&scripts[script_idx]) else {
      return InscriptionParseOutcome::None;
    };
    push_datas = next_script_pushes;
    if push_datas.len() < 2 {
      return InscriptionParseOutcome::None;
    }
    let Some(next) = push_data_to_number(&push_datas[0]) else {
      return InscriptionParseOutcome::None;
    };
    if next != npieces - 1 {
      return InscriptionParseOutcome::None;
    }
    idx = 0;
  }
}

/// Script pushes as ord-dogecoin reads an inscription envelope, quirks included,
/// so the same reveals make inscriptions here as there (and on doginals.org):
/// OP_PUSHDATA2 and OP_PUSHDATA4 lengths are built with the opcode byte as
/// the low byte and the top length byte dropped (`(b[1] << 8) + b[0]`), so a
/// push over 255 bytes normally does not decode; and any opcode that is not
/// a push makes the whole script undecodable.
fn decode_push_datas(script: &[u8]) -> Option<Vec<Vec<u8>>> {
  let mut bytes = script;
  let mut push_datas = Vec::new();
  while !bytes.is_empty() {
    let op = bytes[0];
    let (len, skip) = match op {
      0 => (0, 1),
      81..=96 => {
        push_datas.push(vec![op - 80]);
        bytes = &bytes[1..];
        continue;
      }
      1..=75 => (usize::from(op), 1),
      76 => (usize::from(*bytes.get(1)?), 2),
      77 => {
        if bytes.len() < 3 {
          return None;
        }
        ((usize::from(bytes[1]) << 8) + usize::from(bytes[0]), 3)
      }
      78 => {
        if bytes.len() < 5 {
          return None;
        }
        ((usize::from(bytes[3]) << 24) + (usize::from(bytes[2]) << 16) + (usize::from(bytes[1]) << 8) + usize::from(bytes[0]), 5)
      }
      _ => return None,
    };
    if bytes.len() < skip + len {
      return None;
    }
    push_datas.push(bytes[skip..skip + len].to_vec());
    bytes = &bytes[skip + len..];
  }
  Some(push_datas)
}

/// Script pushes decoded correctly, stopping at a trailing non-push opcode.
/// Not for inscription envelopes (see `decode_push_datas`).
pub(crate) fn decode_push_datas_lenient(script: &[u8]) -> Option<Vec<Vec<u8>>> {
  let mut bytes = script;
  let mut push_datas = Vec::new();

  while !bytes.is_empty() {
    if bytes[0] == 0 {
      push_datas.push(vec![]);
      bytes = &bytes[1..];
      continue;
    }

    if (81..=96).contains(&bytes[0]) {
      push_datas.push(vec![bytes[0] - 80]);
      bytes = &bytes[1..];
      continue;
    }

    if (1..=75).contains(&bytes[0]) {
      let len = usize::from(bytes[0]);
      if bytes.len() < len + 1 {
        return None;
      }
      push_datas.push(bytes[1..1 + len].to_vec());
      bytes = &bytes[1 + len..];
      continue;
    }

    if bytes[0] == 76 {
      if bytes.len() < 2 {
        return None;
      }
      let len = usize::from(bytes[1]);
      if bytes.len() < len + 2 {
        return None;
      }
      push_datas.push(bytes[2..2 + len].to_vec());
      bytes = &bytes[2 + len..];
      continue;
    }

    if bytes[0] == 77 {
      if bytes.len() < 3 {
        return None;
      }
      let len = usize::from(u16::from_le_bytes([bytes[1], bytes[2]]));
      if bytes.len() < len + 3 {
        return None;
      }
      push_datas.push(bytes[3..3 + len].to_vec());
      bytes = &bytes[3 + len..];
      continue;
    }

    if bytes[0] == 78 {
      if bytes.len() < 5 {
        return None;
      }
      let len = u32::from_le_bytes([bytes[1], bytes[2], bytes[3], bytes[4]]) as usize;
      if bytes.len() < len + 5 {
        return None;
      }
      push_datas.push(bytes[5..5 + len].to_vec());
      bytes = &bytes[5 + len..];
      continue;
    }

    // Doginal scriptSigs can contain trailing non-push opcodes (for example
    // OP_DROP chains). We only need the push prefix for inscription parsing.
    if push_datas.is_empty() {
      return None;
    }
    break;
  }

  Some(push_datas)
}

fn push_data_to_number(data: &[u8]) -> Option<usize> {
  if data.is_empty() {
    return Some(0);
  }

  if data.len() > 8 {
    return None;
  }

  let mut buf = [0u8; 8];
  buf[..data.len()].copy_from_slice(data);
  Some(u64::from_le_bytes(buf) as usize)
}

fn to_satoshis(value: f64) -> Result<u64> {
  if value.is_sign_negative() {
    return Err(anyhow!("negative output value"));
  }
  let sats = (value * 100_000_000.0).round();
  if sats < 0.0 || sats > u64::MAX as f64 {
    return Err(anyhow!("value out of range"));
  }
  Ok(sats as u64)
}

fn outpoint_key(txid: &str, vout: u32) -> String {
  format!("{txid}:{vout}")
}

fn address_outpoint_key(address: &str, txid: &str, vout: u32) -> String {
  format!("{address}|{txid}:{vout}")
}

pub(crate) fn encode_u64(v: u64) -> [u8; 8] {
  v.to_be_bytes()
}

pub(crate) fn decode_u64(b: &[u8]) -> Result<u64> {
  if b.len() != 8 {
    warn!("invalid u64 byte length: {}", b.len());
    return Err(anyhow!("invalid u64 bytes"));
  }
  let mut arr = [0u8; 8];
  arr.copy_from_slice(b);
  Ok(u64::from_be_bytes(arr))
}

fn encode_u128(v: u128) -> [u8; 16] {
  v.to_be_bytes()
}

fn decode_u128(b: &[u8]) -> Result<u128> {
  if b.len() != 16 {
    return Err(anyhow!("invalid u128 bytes"));
  }
  let mut arr = [0u8; 16];
  arr.copy_from_slice(b);
  Ok(u128::from_be_bytes(arr))
}

pub fn list_spendable_utxos_for_address(config: &Config, address: &str) -> Result<Vec<(String, u64)>> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let outpoints_by_address = db.open_tree("outpoints_by_address")?;
  let inscriptions_by_outpoint = db.open_tree("inscriptions_by_outpoint")?;

  let prefix = format!("{address}|");
  let mut candidates = Vec::new();
  for item in outpoints_by_address.scan_prefix(prefix.as_bytes())? {
    let (k, v) = item?;
    let key = String::from_utf8(k.to_vec()).context("invalid address/outpoint key utf8")?;
    let outpoint = key
      .split_once('|')
      .map(|(_, op)| op.to_string())
      .ok_or_else(|| anyhow!("invalid address outpoint key format"))?;
    candidates.push((outpoint, decode_u64(v.as_ref())?));
  }

  // A read per outpoint for inscriptions and one for dunes (18.7M outputs hold
  // dunes, too many to read whole). This dominates on a heavy address (about
  // 50 s at ~800k inscriptions), which is why the explorer only calls this
  // from its UTXO tab.
  let mut utxos = Vec::new();
  for chunk in candidates.chunks(4096) {
    // Inscriptions for an outpoint are stored as one list under the outpoint key.
    let keys: Vec<&str> = chunk.iter().map(|(outpoint, _)| outpoint.as_str()).collect();
    let inscribed = inscriptions_by_outpoint.multi_get(&keys)?;
    let with_dunes = dunes::holding_outpoints(&db, &keys)?;
    // Ðalkanes parcels ride outputs too: spending one as plain DOGE would move them
    let parcels = dalkanes::parcels_on(&db, &keys)?;
    // and Datomicals: a plain spend moves an atomical by the transfer rules, often into change or fees
    let atoms = datomicals::atoms_on(&db, &keys)?;
    // and Bones: a plain spend sends them to the first non-OP_RETURN output
    let bones = bones::bones_on(&db, &keys)?;
    // and bonestones the Bones index places where the main index has nothing (fee-spent stones
    // it calls lost, which Bones moves to the coinbase)
    let stones = bones::stones_on(&db, &keys)?;
    // and DogePoW assets (WORK, deployed tokens, LP shares): a plain spend moves them to the first non-OP_RETURN output
    let dpw = dogepow::live::assets_on(&db, &keys)?;
    for ((((((((outpoint, sats), hit), has_dunes), parcel), atom), bone), stone), dp) in
      chunk.iter().zip(inscribed).zip(with_dunes).zip(parcels).zip(atoms).zip(bones).zip(stones).zip(dpw)
    {
      if hit.is_none() && !has_dunes && parcel.is_empty() && atom.is_empty() && bone.is_empty() && stone.is_empty() && dp.is_empty() {
        utxos.push((outpoint.clone(), *sats));
      }
    }
  }

  Ok(utxos)
}

/// An inscription sitting on an unspent output, `offset` koinu into it.
#[derive(Debug, Serialize, Clone)]
pub struct UnspentInscription {
  pub id: String,
  pub offset: u64,
}

/// A Dune balance on an unspent output, as a raw integer string.
#[derive(Debug, Serialize, Clone)]
pub struct UnspentDune {
  pub id: String,
  pub amount: String,
}

/// Ðalkanes units on an unspent output (a parcel, spec §16): `id` is the alkane's block:tx.
#[derive(Debug, Serialize, Clone)]
pub struct UnspentDalkane {
  pub id: String,
  pub amount: String,
}

/// An unspent DRC-20 transfer inscription on the output: spending it moves
/// (or, sent anywhere but its intended place, burns) `amount`, a raw integer
/// scaled by 10^decimals.
#[derive(Debug, Serialize, Clone)]
pub struct UnspentDrc20 {
  pub inscription_id: String,
  pub tick: String,
  pub amount: String,
  pub decimals: u8,
}

/// Datomicals on an unspent output: `id` is the atomical's compact id, `units` 1 for an NFT.
#[derive(Debug, Serialize, Clone)]
pub struct UnspentDatomical {
  pub id: String,
  pub units: String,
}

/// One unspent output of an address with everything it carries.
#[derive(Debug, Serialize, Clone)]
pub struct Unspent {
  pub txid: String,
  pub vout: u32,
  pub satoshis: u64,
  /// True when the output carries no inscription and no Dune, so spending it
  /// as plain DOGE loses nothing.
  pub spendable: bool,
  pub inscriptions: Vec<UnspentInscription>,
  pub dunes: Vec<UnspentDune>,
  pub drc20: Vec<UnspentDrc20>,
  /// Ðalkanes parcels (spec §16). Spending the output without a Ðalkanes message moves them to the
  /// spending transaction's first non-OP_RETURN output.
  pub dalkanes: Vec<UnspentDalkane>,
  /// Datomicals (spec github.com/jonheaven/datomicals §11). Spending the output moves them by the
  /// transfer rules; a plain spend can burn them.
  pub datomicals: Vec<UnspentDatomical>,
  /// Bones (github.com/bonesprotocol): `id` is `block:tx`, amounts in base units (8 decimals).
  /// Spending the output without a Bones message moves them to the first non-OP_RETURN output.
  pub bones: Vec<UnspentBone>,
  /// DogePoW WORK on this output (base units, 8 decimals), absent when none. Spending the output
  /// without a WORK message moves it to the first non-OP_RETURN output.
  #[serde(skip_serializing_if = "Option::is_none")]
  pub work: Option<String>,
  /// Deployed DogePoW tokens on this output (base units), omitted when empty.
  #[serde(rename = "dogepowTokens", skip_serializing_if = "Vec::is_empty")]
  pub dogepow_tokens: Vec<UnspentDogepowToken>,
  /// DogePoW LP shares on this output (base units), omitted when empty.
  #[serde(rename = "dogepowLp", skip_serializing_if = "Vec::is_empty")]
  pub dogepow_lp: Vec<UnspentDogepowLp>,
}

/// Deployed DogePoW token balance on an unspent output.
#[derive(Debug, Serialize, Clone)]
pub struct UnspentDogepowToken {
  pub id: u64,
  #[serde(skip_serializing_if = "Option::is_none")]
  pub ticker: Option<String>,
  pub amount: String,
}

/// DogePoW LP share balance on an unspent output.
#[derive(Debug, Serialize, Clone)]
pub struct UnspentDogepowLp {
  #[serde(rename = "tokenId")]
  pub token_id: u64,
  #[serde(skip_serializing_if = "Option::is_none")]
  pub ticker: Option<String>,
  pub amount: String,
}

/// Bones on an unspent output.
#[derive(Debug, Serialize, Clone)]
pub struct UnspentBone {
  pub id: String,
  pub amount: String,
}

/// Every unspent output of `address`, each with the inscriptions, Dunes and
/// DRC-20 transfer inscriptions it carries, in outpoint order. Costs about
/// what `list_spendable_utxos_for_address` does: one point read per output.
pub fn list_unspent_for_address(config: &Config, address: &str) -> Result<Vec<Unspent>> {
  let db = open_db(&config.db_path())?;
  let outpoints_by_address = db.open_tree("outpoints_by_address")?;
  let inscriptions_by_outpoint = db.open_tree("inscriptions_by_outpoint")?;
  let dune_balances_by_outpoint = db.open_tree("dune_balances_by_outpoint")?;
  let transferable_tree = db.open_tree("drc20_transferable_by_id")?;
  let token_tree = db.open_tree("drc20_token_info")?;

  let prefix = format!("{address}|");
  let mut candidates = Vec::new();
  for item in outpoints_by_address.scan_prefix(prefix.as_bytes())? {
    let (k, v) = item?;
    let key = String::from_utf8(k.to_vec()).context("invalid address/outpoint key utf8")?;
    let outpoint = key
      .split_once('|')
      .map(|(_, op)| op.to_string())
      .ok_or_else(|| anyhow!("invalid address outpoint key format"))?;
    candidates.push((outpoint, decode_u64(v.as_ref())?));
  }
  if candidates.is_empty() {
    return Ok(Vec::new());
  }

  let mut decimals: HashMap<String, u8> = HashMap::new();
  let mut out = Vec::with_capacity(candidates.len());
  for chunk in candidates.chunks(4096) {
    let keys: Vec<&str> = chunk.iter().map(|(outpoint, _)| outpoint.as_str()).collect();
    let inscribed = inscriptions_by_outpoint.multi_get(&keys)?;
    let mut parcels = dalkanes::parcels_on(&db, &keys)?.into_iter();
    let mut atoms = datomicals::atoms_on(&db, &keys)?.into_iter();
    let mut bones_here = bones::bones_on(&db, &keys)?.into_iter();
    let mut dpw_here = dogepow::live::assets_on(&db, &keys)?.into_iter();
    let mut stones_here = bones::stones_on(&db, &keys)?.into_iter();
    // Which outputs hold dunes, then what each of those holds.
    let with_dunes = dunes::holding_outpoints(&db, &keys)?;
    let mut dunes: HashMap<&str, Vec<UnspentDune>> = HashMap::new();
    for (outpoint, _) in keys.iter().zip(&with_dunes).filter(|(_, d)| **d) {
      let prefix = format!("{outpoint}|");
      dune_balances_by_outpoint.for_each_prefix(prefix.as_bytes(), |k, v| {
        let amount = decode_u128(v)?;
        if amount > 0 {
          let dune_id = String::from_utf8_lossy(&k[prefix.len()..]).to_string();
          dunes.entry(outpoint).or_default().push(UnspentDune { id: dune_id, amount: amount.to_string() });
        }
        Ok(true)
      })?;
    }
    for ((outpoint, sats), hit) in chunk.iter().zip(inscribed) {
      let Some((txid, vout)) = outpoint.split_once(':') else { continue };
      let Ok(vout) = vout.parse::<u32>() else { continue };
      let mut entries: Vec<(u64, String)> = match hit {
        Some(raw) => bincode::deserialize(raw.as_ref()).context("decode inscriptions_by_outpoint")?,
        None => Vec::new(),
      };
      // Bonestones the Bones index puts here and the main index doesn't (see `bones::stones_on`)
      for (offset, id) in stones_here.next().unwrap_or_default() {
        if !entries.iter().any(|(_, e)| *e == id) {
          entries.push((offset, id));
        }
      }
      entries.sort();
      let mut drc20 = Vec::new();
      for (_, id) in &entries {
        if let Some(raw) = transferable_tree.get(id.as_bytes())? {
          let lock: Drc20Transferable = bincode::deserialize(raw.as_ref())?;
          let dec = match decimals.get(&lock.tick) {
            Some(d) => *d,
            None => {
              let d = match token_tree.get(token_key(&lock.tick).as_bytes())? {
                Some(raw) => bincode::deserialize::<Drc20TokenInfo>(raw.as_ref())?.decimals,
                None => 0,
              };
              decimals.insert(lock.tick.clone(), d);
              d
            }
          };
          drc20.push(UnspentDrc20 {
            inscription_id: id.clone(),
            tick: lock.tick,
            amount: lock.amount.to_string(),
            decimals: dec,
          });
        }
      }
      let dunes_here = dunes.remove(outpoint.as_str()).unwrap_or_default();
      let dalk: Vec<UnspentDalkane> = parcels.next().unwrap_or_default().into_iter().map(|(id, amount)| UnspentDalkane { id, amount }).collect();
      let datom: Vec<UnspentDatomical> = atoms.next().unwrap_or_default().into_iter().map(|(id, units)| UnspentDatomical { id, units }).collect();
      let bone: Vec<UnspentBone> = bones_here.next().unwrap_or_default().into_iter().map(|(id, amount)| UnspentBone { id, amount }).collect();
      let dpw = dpw_here.next().unwrap_or_default();
      let work = (dpw.work > 0).then(|| dpw.work.to_string());
      let dogepow_tokens: Vec<UnspentDogepowToken> = dpw.tokens.into_iter().map(|t| UnspentDogepowToken { id: t.id, ticker: t.ticker, amount: t.amount.to_string() }).collect();
      let dogepow_lp: Vec<UnspentDogepowLp> = dpw.lp.into_iter().map(|l| UnspentDogepowLp { token_id: l.id, ticker: l.ticker, amount: l.amount.to_string() }).collect();
      out.push(Unspent {
        txid: txid.to_string(),
        vout,
        satoshis: *sats,
        spendable: entries.is_empty() && dunes_here.is_empty() && dalk.is_empty() && datom.is_empty() && bone.is_empty() && work.is_none() && dogepow_tokens.is_empty() && dogepow_lp.is_empty(),
        inscriptions: entries.into_iter().map(|(offset, id)| UnspentInscription { id, offset }).collect(),
        dunes: dunes_here,
        drc20,
        dalkanes: dalk,
        datomicals: datom,
        bones: bone,
        work,
        dogepow_tokens,
        dogepow_lp,
      });
    }
  }
  Ok(out)
}

/// Which inscriptions a wallet list leaves out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WalletExclude {
  Nothing,
  /// Every DRC-20 inscription: deploys, mints and transfers.
  Drc20,
  /// DRC-20 transfer inscriptions only, as NFT-only wallet lists do.
  Drc20Transfer,
}

/// One row of a wallet's inscriptions, with what callers need to tell an NFT
/// from a token operation without another request per row.
#[derive(Debug, Clone)]
pub struct WalletInscription {
  pub rec: InscriptionRecord,
  /// None until numbered (the newest block, for a few seconds).
  pub number: Option<u64>,
  pub kinds: u32,
  /// For a DRC-20 inscription: its operation and ticker, as inscribed.
  pub drc20: Option<(String, String)>,
  /// For a TAP inscription (JSON with "p":"tap"): its operation and ticker, as inscribed.
  pub tap: Option<(String, String)>,
}

/// TAP operation and ticker of an inscription's content, as inscribed.
fn tap_op_of(content: &store::Tree, id: &str) -> Result<Option<(String, String)>> {
  let Some(raw) = content.get(id.as_bytes())? else { return Ok(None) };
  let c = decode_inscription_content(raw.as_ref())?;
  if c.body.len() > 4096 { return Ok(None) }
  let Ok(v) = serde_json::from_slice::<serde_json::Value>(&c.body) else { return Ok(None) };
  if !v.get("p").and_then(|p| p.as_str()).is_some_and(|p| p.eq_ignore_ascii_case("tap")) { return Ok(None) }
  match (v.get("op").and_then(|o| o.as_str()), v.get("tick").and_then(|t| t.as_str())) {
    (Some(op), Some(tick)) => Ok(Some((op.to_ascii_lowercase(), tick.to_string()))),
    _ => Ok(None),
  }
}

/// DRC-20 operation and ticker of an inscription's content, as inscribed.
fn drc20_op_of(content: &store::Tree, id: &str) -> Result<Option<(String, String)>> {
  let Some(raw) = content.get(id.as_bytes())? else { return Ok(None) };
  let c = decode_inscription_content(raw.as_ref())?;
  let Ok(v) = serde_json::from_slice::<serde_json::Value>(&c.body) else { return Ok(None) };
  match (v.get("op").and_then(|o| o.as_str()), v.get("tick").and_then(|t| t.as_str())) {
    (Some(op), Some(tick)) => Ok(Some((op.to_ascii_lowercase(), tick.to_string()))),
    _ => Ok(None),
  }
}

/// A wallet's inscriptions, newest id first like
/// [`list_inscriptions_for_address`], each with its number, kinds and DRC-20
/// operation. `exclude` filters before paging, so `total` counts what is
/// listed.
pub fn list_wallet_inscriptions(
  config: &Config,
  address: &str,
  page: usize,
  limit: usize,
  exclude: WalletExclude,
) -> Result<(usize, Vec<WalletInscription>)> {
  let db = open_db(&config.db_path())?;
  let by_address = db.open_tree("inscriptions_by_address")?;
  let by_id = db.open_tree("inscriptions_by_id")?;
  let genesis = db.open_tree("inscription_genesis")?;
  let content = db.open_tree("inscription_content")?;

  let mut ids = wallet_ids(&by_address, address)?;
  if exclude != WalletExclude::Nothing {
    let kinds = wallet_kinds_of(&genesis, &content, &ids)?;
    let mut kept = Vec::with_capacity(ids.len());
    for (id, (k, _)) in ids.into_iter().zip(kinds) {
      let drop = wallet_is_drc20(k)
        && match exclude {
          WalletExclude::Drc20 => true,
          _ => drc20_op_of(&content, &id)?.is_some_and(|(op, _)| op == "transfer"),
        };
      if !drop {
        kept.push(id);
      }
    }
    ids = kept;
  }

  let total = ids.len();
  let start = page.saturating_sub(1).saturating_mul(limit).min(total);
  let end = start.saturating_add(limit).min(total);
  let out = wallet_items(&by_id, &genesis, &content, &ids[start..end])?;
  Ok((total, out))
}

/// Every inscription id an address holds, in the order [`list_wallet_inscriptions`]
/// lists them. Only the address index is read, so it is quick for any wallet size.
pub fn list_wallet_inscription_ids(config: &Config, address: &str) -> Result<Vec<String>> {
  let db = open_db(&config.db_path())?;
  let by_address = db.open_tree("inscriptions_by_address")?;
  wallet_ids(&by_address, address)
}

/// The listed records of `ids` that `address` holds now, in the order given;
/// ids it doesn't hold are left out.
pub fn wallet_inscriptions_by_ids(config: &Config, address: &str, ids: &[String]) -> Result<Vec<WalletInscription>> {
  let db = open_db(&config.db_path())?;
  let by_address = db.open_tree("inscriptions_by_address")?;
  let by_id = db.open_tree("inscriptions_by_id")?;
  let genesis = db.open_tree("inscription_genesis")?;
  let content = db.open_tree("inscription_content")?;
  let keys: Vec<String> = ids.iter().map(|id| format!("{address}|{id}")).collect();
  let held: Vec<String> = ids.iter().zip(by_address.multi_get(&keys)?).filter(|(_, v)| v.is_some()).map(|(id, _)| id.clone()).collect();
  // The address index and the records are read apart, and a block may be indexed in between:
  // keep only records that still name this address, so a just-moved inscription isn't listed.
  let mut items = wallet_items(&by_id, &genesis, &content, &held)?;
  items.retain(|w| w.rec.address == address);
  Ok(items)
}

fn wallet_ids(by_address: &store::Tree, address: &str) -> Result<Vec<String>> {
  let prefix = format!("{address}|");
  let mut ids = Vec::new();
  for item in by_address.scan_prefix(prefix.as_bytes())? {
    let (k, _v) = item?;
    let key = String::from_utf8(k.to_vec()).context("invalid inscriptions_by_address key utf8")?;
    if let Some((_, id)) = key.split_once('|') {
      ids.push(id.to_string());
    }
  }
  ids.sort();
  ids.reverse();
  Ok(ids)
}

fn wallet_is_drc20(kinds: u32) -> bool {
  kind_names(kinds).contains(&"drc20")
}

/// Kinds come from numbering; one not numbered yet is classified from its
/// content, as numbering would.
fn wallet_kinds_of(genesis: &store::Tree, content: &store::Tree, ids: &[String]) -> Result<Vec<(u32, Option<u64>)>> {
  let mut out = Vec::with_capacity(ids.len());
  for chunk in ids.chunks(4096) {
    for (id, raw) in chunk.iter().zip(genesis.multi_get(chunk)?) {
      out.push(match raw {
        Some(r) => {
          let g: insc_index::Genesis = bincode::deserialize(r.as_ref()).context("decode genesis")?;
          (g.kinds, Some(g.number))
        }
        None => match content.get(id.as_bytes())? {
          Some(r) => {
            let c = decode_inscription_content(r.as_ref())?;
            (kinds_of(&c.content_type, Some(&c.body)), None)
          }
          None => (0, None),
        },
      });
    }
  }
  Ok(out)
}

fn wallet_items(by_id: &store::Tree, genesis: &store::Tree, content: &store::Tree, ids: &[String]) -> Result<Vec<WalletInscription>> {
  let kinds = wallet_kinds_of(genesis, content, ids)?;
  let mut out = Vec::with_capacity(ids.len());
  for (id, (k, number)) in ids.iter().zip(kinds) {
    let Some(raw) = by_id.get(id.as_bytes())? else { continue };
    out.push(WalletInscription {
      rec: decode_inscription_record(raw.as_ref())?,
      number,
      kinds: k,
      drc20: if wallet_is_drc20(k) { drc20_op_of(content, id)? } else { None },
      tap: if !wallet_is_drc20(k) && kind_names(k).iter().any(|n| *n == "json" || *n == "text") { tap_op_of(content, id)? } else { None },
    });
  }
  Ok(out)
}

pub fn list_inscriptions_for_address(
  config: &Config,
  address: &str,
  page: usize,
  limit: usize,
) -> Result<(usize, Vec<InscriptionRecord>)> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let inscriptions_by_address = db.open_tree("inscriptions_by_address")?;
  let inscriptions_by_id = db.open_tree("inscriptions_by_id")?;

  let prefix = format!("{address}|");
  let mut ids = Vec::new();
  for item in inscriptions_by_address.scan_prefix(prefix.as_bytes())? {
    let (k, _v) = item?;
    let key = String::from_utf8(k.to_vec()).context("invalid inscriptions_by_address key utf8")?;
    if let Some((_, id)) = key.split_once('|') {
      ids.push(id.to_string());
    }
  }

  ids.sort();
  ids.reverse();

  let total = ids.len();
  let start = page.saturating_sub(1).saturating_mul(limit);
  let end = std::cmp::min(start.saturating_add(limit), total);

  if start >= total {
    return Ok((total, Vec::new()));
  }

  let mut out = Vec::new();
  for id in &ids[start..end] {
    if let Some(raw) = inscriptions_by_id.get(id.as_bytes())? {
      out.push(decode_inscription_record(raw.as_ref())?);
    }
  }

  Ok((total, out))
}

pub fn get_inscription(config: &Config, inscription_id: &str) -> Result<Option<InscriptionRecord>> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let inscriptions_by_id = db.open_tree("inscriptions_by_id")?;

  let Some(raw) = inscriptions_by_id.get(inscription_id.as_bytes())? else {
    return Ok(None);
  };

  Ok(Some(decode_inscription_record(raw.as_ref())?))
}

pub fn get_inscription_content(
  config: &Config,
  inscription_id: &str,
) -> Result<Option<InscriptionContentRecord>> {
  Ok(served_content(config, inscription_id)?.map(|(_, rec)| rec))
}

/// The ord tags an inscription's envelope carried (parents checked against
/// its reveal, metadata, metaprotocol, content encoding, properties), or None
/// if it carried none of them.
pub fn get_inscription_fields(config: &Config, inscription_id: &str) -> Result<Option<InscriptionFields>> {
  let db = open_db(&config.db_path())?;
  let tree = db.open_tree("inscription_fields")?;
  tree
    .get(inscription_id.as_bytes())?
    .map(|raw| bincode::deserialize(raw.as_ref()).context("decode inscription fields"))
    .transpose()
}

/// The `Content-Encoding` to serve [`get_inscription_content`]'s bytes with:
/// that of the inscription whose body is served, which for a delegating
/// inscription is its delegate's (as ord serves it).
pub fn get_inscription_content_encoding(config: &Config, inscription_id: &str) -> Result<Option<String>> {
  let Some((served_id, _)) = served_content(config, inscription_id)? else {
    return Ok(None);
  };
  Ok(get_inscription_fields(config, &served_id)?.and_then(|f| f.content_encoding))
}

/// A parent's children, oldest first, from the `skip`th, at most `limit`, and
/// how many it has. Only children whose reveal spent the parent are here.
pub fn list_inscription_children(config: &Config, parent: &str, skip: usize, limit: usize) -> Result<(usize, Vec<String>)> {
  let db = open_db(&config.db_path())?;
  let tree = db.open_tree("inscription_children")?;
  let mut total = 0usize;
  let mut out = Vec::new();
  tree.for_each_prefix(format!("{parent}|"), |_, v| {
    if total >= skip && out.len() < limit {
      out.push(String::from_utf8_lossy(v).into_owned());
    }
    total += 1;
    Ok(true)
  })?;
  Ok((total, out))
}

/// How many children a parent has, counting at most `cap` (cheap for a
/// parent with a very large collection).
pub fn count_inscription_children(config: &Config, parent: &str, cap: usize) -> Result<usize> {
  let db = open_db(&config.db_path())?;
  let tree = db.open_tree("inscription_children")?;
  let mut total = 0usize;
  tree.for_each_prefix(format!("{parent}|"), |_, _| {
    total += 1;
    Ok(total < cap)
  })?;
  Ok(total)
}

/// The content served for an inscription, following delegates, and the id of
/// the inscription it comes from.
fn served_content(config: &Config, inscription_id: &str) -> Result<Option<(String, InscriptionContentRecord)>> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let inscription_content = db.open_tree("inscription_content")?;
  let inscriptions_by_id = db.open_tree("inscriptions_by_id")?;
  served_content_in(&inscription_content, &inscriptions_by_id, inscription_id)
}

fn served_content_in(
  inscription_content: &store::Tree,
  inscriptions_by_id: &store::Tree,
  inscription_id: &str,
) -> Result<Option<(String, InscriptionContentRecord)>> {
  // Follow delegate chain. Protocol: content of a delegate is served in place
  // of this inscription (type + body). Cap depth against cycles.
  const MAX_DELEGATE_HOPS: usize = 5;
  let mut current_id = inscription_id.to_string();
  let mut seen = std::collections::HashSet::new();
  seen.insert(current_id.clone());

  for _ in 0..=MAX_DELEGATE_HOPS {
    // Resolve metadata (including delegate) from content row or inscription row.
    let (content_type, body, delegate) = if let Some(raw) =
      inscription_content.get(current_id.as_bytes())?
    {
      let rec = decode_inscription_content(raw.as_ref())?;
      (rec.content_type, rec.body, rec.delegate)
    } else if let Some(raw) = inscriptions_by_id.get(current_id.as_bytes())? {
      let meta = decode_inscription_record(raw.as_ref())?;
      (meta.content_type, Vec::new(), meta.delegate)
    } else {
      return Ok(None);
    };

    match delegate {
      Some(next) if seen.insert(next.clone()) => {
        // Always follow when present - even if this row also has a body.
        current_id = next;
      }
      _ => {
        // Terminal: no delegate, cycle, or hop exhausted after follow attempts.
        // If we never loaded a content row for this id, there is nothing to
        // serve (metadata-only with no further hop).
        if body.is_empty() && inscription_content.get(current_id.as_bytes())?.is_none() {
          return Ok(None);
        }
        return Ok(Some((current_id, InscriptionContentRecord {
          content_type,
          body,
          delegate: None,
        })));
      }
    }
  }

  Ok(None)
}

/// Decode content records written both before and after the delegate field
/// was added. Old indexes only store (content_type, body); missing the third
/// field must not 500 the content endpoint.
fn decode_inscription_content(raw: &[u8]) -> Result<InscriptionContentRecord> {
  if let Ok(rec) = bincode::deserialize::<InscriptionContentRecord>(raw) {
    return Ok(rec);
  }
  #[derive(Deserialize)]
  struct Legacy {
    content_type: String,
    body: Vec<u8>,
  }
  let leg: Legacy = bincode::deserialize(raw).context("decode inscription content")?;
  Ok(InscriptionContentRecord {
    content_type: leg.content_type,
    body: leg.body,
    delegate: None,
  })
}

/// Same dual-format story as content: records written before `delegate` was
/// added still deserialize.
fn decode_inscription_record(raw: &[u8]) -> Result<InscriptionRecord> {
  if let Ok(rec) = bincode::deserialize::<InscriptionRecord>(raw) {
    return Ok(rec);
  }
  #[derive(Deserialize)]
  struct Legacy {
    id: String,
    txid: String,
    vout: u32,
    offset: u64,
    satoshis: u64,
    content_type: String,
    address: String,
  }
  let leg: Legacy = bincode::deserialize(raw).context("decode inscription record")?;
  Ok(InscriptionRecord {
    id: leg.id,
    txid: leg.txid,
    vout: leg.vout,
    offset: leg.offset,
    satoshis: leg.satoshis,
    content_type: leg.content_type,
    address: leg.address,
    delegate: None,
  })
}

pub fn list_drc20_holdings(config: &Config, address: &str) -> Result<Vec<Drc20Holding>> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let balance_tree = db.open_tree("drc20_balance")?;
  let token_tree = db.open_tree("drc20_token_info")?;

  let prefix = format!("B|{address}|");
  let mut out = Vec::new();
  for item in balance_tree.scan_prefix(prefix.as_bytes())? {
    let (_k, v) = item?;
    let bal: Drc20Balance = bincode::deserialize(v.as_ref())?;
    if bal.overall == 0 {
      continue;
    }
    let decimals = match token_tree.get(token_key(&bal.tick).as_bytes())? {
      Some(raw) => bincode::deserialize::<Drc20TokenInfo>(raw.as_ref())?.decimals,
      None => 0,
    };
    let available = bal.overall.saturating_sub(bal.transferable);
    out.push(Drc20Holding {
      tick: bal.tick,
      available: available.to_string(),
      transferable: bal.transferable.to_string(),
      total: bal.overall.to_string(),
      decimals,
    });
  }

  out.sort_by(|a, b| a.tick.cmp(&b.tick));
  Ok(out)
}

/// Looks up a single dogemap by block number. `None` means unclaimed.
pub fn get_dogemap(config: &Config, number: u64) -> Result<Option<DogemapEntry>> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let tree = db.open_tree("dogemap_by_number")?;

  match tree.get(encode_u64(number))? {
    Some(raw) => Ok(Some(
      bincode::deserialize(raw.as_ref()).context("decode dogemap entry")?,
    )),
    None => Ok(None),
  }
}

/// Lists dogemaps currently owned by an address, in ascending number order.
///
/// Reads the by_address index for the numbers, then resolves each against the
/// authoritative by_number tree. The extra lookup is deliberate: it means a
/// stale index key can never invent ownership, it can only be skipped.
pub fn list_dogemaps_for_address(config: &Config, address: &str) -> Result<Vec<DogemapEntry>> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let by_address = db.open_tree("dogemap_by_address")?;
  let by_number = db.open_tree("dogemap_by_number")?;

  let prefix = format!("{address}|");
  let mut out = Vec::new();
  for item in by_address.scan_prefix(prefix.as_bytes())? {
    let (key, _) = item?;
    let key_str = String::from_utf8_lossy(key.as_ref()).to_string();
    let Some((_, number_str)) = key_str.rsplit_once('|') else {
      continue;
    };
    let Ok(number) = number_str.trim_start_matches('0').parse::<u64>().or_else(|_| {
      // A key of all zeros is dogemap 0, whose trimmed form is empty.
      if number_str.bytes().all(|b| b == b'0') {
        Ok(0)
      } else {
        Err(())
      }
    }) else {
      continue;
    };

    if let Some(raw) = by_number.get(encode_u64(number))? {
      let entry: DogemapEntry =
        bincode::deserialize(raw.as_ref()).context("decode dogemap entry")?;
      if entry.owner == address {
        out.push(entry);
      }
    }
  }

  out.sort_by_key(|e| e.number);
  Ok(out)
}

/// A page of claimed dogemaps in block order, starting at `from` (inclusive): downwards when `desc`.
/// Streams the by_number tree and stops after `limit` rows, so a page costs `limit` reads.
pub fn list_dogemaps(config: &Config, from: u64, limit: usize, desc: bool) -> Result<Vec<DogemapEntry>> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let tree = db.open_tree("dogemap_by_number")?;
  let mut out: Vec<DogemapEntry> = Vec::new();
  let mut visit = |_k: &[u8], v: &[u8]| -> Result<bool> {
    out.push(bincode::deserialize(v).context("decode dogemap entry")?);
    Ok(out.len() < limit)
  };
  if limit == 0 {
    return Ok(out);
  }
  if desc {
    tree.for_each_rev_from(encode_u64(from), &mut visit)?;
  } else {
    tree.for_each_from(encode_u64(from), &mut visit)?;
  }
  Ok(out)
}

/// Approximate number of dogemaps claimed.
///
/// Estimated rather than counted: an exact count walks all ~5.6M keys, which
/// pulled the whole tree through the block cache and spiked the process from
/// 6 GB to 16 GB when served from an API handler.
pub fn dogemap_count(config: &Config) -> Result<u64> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  db.open_tree("dogemap_by_number")?.approximate_len()
}

/// Exact number of claimed dogemaps. A full pass over the claims, so callers
/// cache it; `dogemap_count` is RocksDB's estimate and can run several percent
/// high, enough to exceed the number of blocks that exist.
pub fn dogemap_count_exact(config: &Config) -> Result<u64> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let mut n = 0u64;
  db.open_tree("dogemap_by_number")?.for_each_prefix(b"", |_, _| {
    n += 1;
    Ok(true)
  })?;
  Ok(n)
}

/// Claimed count and the unclaimed blocks up to `upto`, in one pass over the claims (keys are the
/// block numbers, big-endian, so they stream in order and every gap is an unclaimed block). At most
/// `max_gaps` unclaimed numbers are kept; the count is always exact.
pub fn dogemap_census(config: &Config, upto: u64, max_gaps: usize) -> Result<(u64, Vec<u64>)> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let mut claimed = 0u64;
  let mut gaps: Vec<u64> = Vec::new();
  let mut expect = 0u64;
  db.open_tree("dogemap_by_number")?.for_each_prefix(b"", |k, _| {
    claimed += 1;
    if k.len() == 8 {
      let n = u64::from_be_bytes(k.try_into().expect("8 bytes"));
      let stop = n.min(upto.saturating_add(1));
      while expect < stop && gaps.len() < max_gaps {
        gaps.push(expect);
        expect += 1;
      }
      expect = expect.max(n.saturating_add(1));
    }
    Ok(true)
  })?;
  while expect <= upto && gaps.len() < max_gaps {
    gaps.push(expect);
    expect += 1;
  }
  Ok((claimed, gaps))
}

pub fn list_dune_holdings(config: &Config, address: &str) -> Result<Vec<DuneHolding>> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let dune_meta_by_id = db.open_tree("dune_meta_by_id")?;

  let mut holdings = Vec::new();
  for (dune_id, balance) in dunes::dune_holdings(config, address)? {
    if balance == 0 {
      continue;
    }
    if let Some(raw_meta) = dune_meta_by_id.get(dune_id.as_bytes())? {
      let meta: DuneMeta = bincode::deserialize(raw_meta.as_ref())?;
      holdings.push(DuneHolding {
        id: meta.id,
        name: meta.name,
        symbol: meta.symbol,
        divisibility: meta.divisibility,
        balance: balance.to_string(),
      });
    }
  }
  holdings.sort_by(|a, b| a.id.cmp(&b.id));
  Ok(holdings)
}

pub fn list_dune_utxos(config: &Config, address: &str, dune_id: &str) -> Result<Vec<DuneUtxo>> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let outpoints_by_address = db.open_tree("outpoints_by_address")?;
  let dune_balances_by_outpoint = db.open_tree("dune_balances_by_outpoint")?;
  let prefix = format!("{address}|");

  let mut out = Vec::new();
  for item in outpoints_by_address.scan_prefix(prefix.as_bytes())? {
    let (k, v) = item?;
    let key = String::from_utf8(k.to_vec()).context("invalid address key utf8")?;
    let outpoint = key
      .split_once('|')
      .map(|(_, op)| op.to_string())
      .ok_or_else(|| anyhow!("invalid outpoint key"))?;
    let sats = decode_u64(v.as_ref())?;

    let dune_key = format!("{outpoint}|{dune_id}");
    let Some(raw_amt) = dune_balances_by_outpoint.get(dune_key.as_bytes())? else {
      continue;
    };
    let balance = decode_u128(raw_amt.as_ref())?;
    if balance == 0 {
      continue;
    }

    if let Some((txid, vout)) = outpoint.split_once(':')
      && let Ok(vout) = vout.parse::<u32>()
    {
      out.push(DuneUtxo {
        txid: txid.to_string(),
        vout,
        balance: balance.to_string(),
        satoshis: sats,
      });
    }
  }
  Ok(out)
}

/// Writes raw rows through the same shared store handle the read functions
/// use, then flushes. For tests in other crates: RocksDB cannot be opened a
/// second time by a process that already holds it.
#[doc(hidden)]
pub fn seed_rows(config: &Config, rows: &[(&str, Vec<u8>, Vec<u8>)]) -> Result<()> {
  let db = open_db(&config.db_path())?;
  for (tree, key, value) in rows {
    db.open_tree(tree)?.insert(key, value)?;
  }
  db.flush()
}

/// Fetches inscriptions by id, preserving order and skipping unknown ids.
///
/// The explorer checks every transaction of a block at once, so this goes
/// through multi_get rather than one point get per id.
pub fn find_inscriptions(config: &Config, ids: &[String]) -> Result<Vec<InscriptionRecord>> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let inscriptions_by_id = db.open_tree("inscriptions_by_id")?;

  let mut out = Vec::new();
  for raw in inscriptions_by_id.multi_get(ids)?.into_iter().flatten() {
    out.push(decode_inscription_record(raw.as_ref())?);
  }
  Ok(out)
}

/// Token-level DRC-20 data. Amounts are raw integers scaled by 10^decimals,
/// exactly as stored, so clients format them without losing precision.
#[derive(Debug, Serialize, Clone)]
pub struct Drc20TokenSummary {
  pub tick: String,
  pub supply: String,
  pub minted: String,
  pub limit_per_mint: String,
  pub decimals: u8,
  pub minted_percent: f64,
}

/// Every deployed DRC-20 token. This is a full scan, so callers should cache.
pub fn list_drc20_tokens(config: &Config) -> Result<Vec<Drc20TokenSummary>> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let token_tree = db.open_tree("drc20_token_info")?;

  let mut out = Vec::new();
  for item in token_tree.scan_prefix(b"")? {
    let (_k, v) = item?;
    let info: Drc20TokenInfo = bincode::deserialize(v.as_ref())?;
    let minted_percent = if info.supply == 0 {
      0.0
    } else {
      (info.minted as f64 / info.supply as f64) * 100.0
    };
    out.push(Drc20TokenSummary {
      tick: info.tick,
      supply: info.supply.to_string(),
      minted: info.minted.to_string(),
      limit_per_mint: info.limit_per_mint.to_string(),
      decimals: info.decimals,
      minted_percent,
    });
  }
  Ok(out)
}

/// Token-level dune data, joined from the metadata and entry trees.
#[derive(Debug, Serialize, Clone)]
pub struct DuneSummary {
  pub id: String,
  pub name: String,
  pub symbol: String,
  pub divisibility: u8,
  pub etched_height: u64,
  pub premine: String,
  pub supply: String,
  pub burned: String,
  pub mints: String,
  pub cap: Option<String>,
  pub limit: Option<String>,
  /// The protocol id, BLOCK:TX: what edicts and mints refer to.
  pub dune_id: Option<String>,
  /// The etching transaction.
  pub etching: Option<String>,
}

/// Every etched dune. This is a full scan, so callers should cache.
pub fn list_dunes(config: &Config) -> Result<Vec<DuneSummary>> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let dune_meta_by_id = db.open_tree("dune_meta_by_id")?;
  let dune_entry_by_id = db.open_tree("dune_entry_by_id")?;

  let full = dune_entries(config)?;
  let mut out = Vec::new();
  for item in dune_meta_by_id.scan_prefix(b"")? {
    let (k, v) = item?;
    let meta: DuneMeta = bincode::deserialize(v.as_ref())?;
    let Some(raw_entry) = dune_entry_by_id.get(k.to_vec())? else {
      continue;
    };
    let entry: DuneEntryLite = bincode::deserialize(raw_entry.as_ref())?;
    out.push(dune_summary(meta, &entry, full.get(&String::from_utf8_lossy(k.as_ref()).to_string())));
  }
  Ok(out)
}

fn dune_summary(meta: DuneMeta, entry: &DuneEntryLite, full: Option<&dunes::Entry>) -> DuneSummary {
  DuneSummary {
    id: meta.id,
    name: meta.name,
    symbol: meta.symbol,
    divisibility: meta.divisibility,
    etched_height: entry.etched_height,
    premine: entry.premine.to_string(),
    supply: entry.supply.to_string(),
    burned: entry.burned.to_string(),
    mints: entry.mints.to_string(),
    cap: entry.terms.as_ref().and_then(|t| t.cap).map(|v| v.to_string()),
    limit: entry.terms.as_ref().and_then(|t| t.limit).map(|v| v.to_string()),
    dune_id: full.map(|e| dunes::format_id(e.id)),
    etching: full.map(|e| e.etching.clone()),
  }
}

/// One DRC-20 holder: raw amounts, scaled by 10^decimals.
#[derive(Debug, Serialize, Clone)]
pub struct Drc20HolderRow {
  pub address: String,
  pub total: String,
  pub transferable: String,
}

/// Holders of one tick: how many, and the largest first.
#[derive(Debug, Serialize, Clone, Default)]
pub struct Drc20Holders {
  pub holders: usize,
  /// Sum of every holder's balance, raw.
  pub held: String,
  pub top: Vec<Drc20HolderRow>,
}

/// Holders of one tick, keeping the `keep` largest.
///
/// Balances are keyed by address first (`B|address|tick`), so listing one
/// tick's holders means reading every balance. The pass is streamed and skips
/// other ticks by key suffix before decoding anything; callers cache the
/// result per tick. Holding every tick's list in memory instead would approach
/// the size of the whole balance tree.
pub fn drc20_holders(config: &Config, tick: &str, keep: usize) -> Result<Drc20Holders> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let balance_tree = db.open_tree("drc20_balance")?;

  let suffix = format!("|{tick}");
  let mut holders = 0usize;
  let mut held: u128 = 0;
  // Sorted descending and trimmed as it goes, so memory is bounded by `keep`.
  let mut top: Vec<(u128, u128, String)> = Vec::new();

  balance_tree.for_each_prefix(b"B|", |k, v| {
    if !k.ends_with(suffix.as_bytes()) {
      return Ok(true);
    }
    let bal: Drc20Balance = bincode::deserialize(v)?;
    // The suffix test alone would also match an address ending in "|tick".
    if bal.tick != tick || bal.overall == 0 {
      return Ok(true);
    }
    let key = str::from_utf8(k).context("balance key utf8")?;
    let address = key
      .strip_prefix("B|")
      .and_then(|rest| rest.strip_suffix(suffix.as_str()))
      .ok_or_else(|| anyhow!("invalid balance key {key}"))?
      .to_string();
    holders += 1;
    held = held.saturating_add(bal.overall);
    if top.len() < keep || top.last().is_some_and(|(min, _, _)| bal.overall > *min) {
      let pos = top.partition_point(|(amt, _, _)| *amt >= bal.overall);
      top.insert(pos, (bal.overall, bal.transferable, address));
      top.truncate(keep);
    }
    Ok(true)
  })?;

  Ok(Drc20Holders {
    holders,
    held: held.to_string(),
    top: top
      .into_iter()
      .map(|(total, transferable, address)| Drc20HolderRow {
        address,
        total: total.to_string(),
        transferable: transferable.to_string(),
      })
      .collect(),
  })
}

/// Full detail for one dune: summary, mint terms and its largest holders.
#[derive(Debug, Serialize, Clone)]
pub struct DuneDetail {
  #[serde(flatten)]
  pub summary: DuneSummary,
  pub height_start: Option<u64>,
  pub height_end: Option<u64>,
  pub offset_start: Option<u64>,
  pub offset_end: Option<u64>,
  /// Addresses holding any, all of them.
  pub holder_count: u64,
  /// One page of holders, largest first (see `holders_offset`).
  pub holders: Vec<DuneHolderRow>,
  pub holders_offset: usize,
  /// Units held in unspent outputs, raw.
  pub circulating: String,
}

#[derive(Debug, Serialize, Clone)]
pub struct DuneHolderRow {
  pub address: String,
  pub balance: String,
  pub outputs: u64,
}

/// The explorer id ("DOGECOIN:NAME") of a dune given as that, as its
/// protocol id (BLOCK:TX), or as its name with or without spacers.
pub fn resolve_dune_id(config: &Config, wanted: &str) -> Result<Option<String>> {
  let db = open_db(&config.db_path())?;
  let metas = db.open_tree("dune_meta_by_id")?;
  if metas.get(wanted.as_bytes())?.is_some() {
    return Ok(Some(wanted.to_string()));
  }
  if let Some((block, tx)) = wanted.split_once(':')
    && let (Ok(block), Ok(tx)) = (block.parse::<u64>(), tx.parse::<u32>())
  {
    let id = (block as u128) << 16 | tx as u128;
    return Ok(dune_entries(config)?.into_values().find(|e| e.id == id).map(|e| e.public_id()));
  }
  let name: String = wanted
    .trim_start_matches("DOGECOIN:")
    .chars()
    .filter(|c| c.is_ascii_alphabetic())
    .map(|c| c.to_ascii_uppercase())
    .collect();
  let id = format!("DOGECOIN:{name}");
  Ok(metas.get(id.as_bytes())?.map(|_| id))
}

/// One dune with a page of its holders, largest first.
pub fn get_dune_detail(config: &Config, dune_id: &str, offset: usize, limit: usize) -> Result<Option<DuneDetail>> {
  let db_path = config.db_path();
  let db = open_db(&db_path)?;
  let dune_meta_by_id = db.open_tree("dune_meta_by_id")?;
  let dune_entry_by_id = db.open_tree("dune_entry_by_id")?;

  let Some(raw_meta) = dune_meta_by_id.get(dune_id.as_bytes())? else {
    return Ok(None);
  };
  let Some(raw_entry) = dune_entry_by_id.get(dune_id.as_bytes())? else {
    return Ok(None);
  };
  let meta: DuneMeta = bincode::deserialize(raw_meta.as_ref())?;
  let entry: DuneEntryLite = bincode::deserialize(raw_entry.as_ref())?;
  let terms = entry.terms.clone().unwrap_or_default();

  let mut ranked = dunes::dune_holders(config, dune_id)?;
  let circulating = ranked.iter().fold(0u128, |sum, (_, balance, _)| sum.wrapping_add(*balance));
  ranked.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
  let holder_count = ranked.len() as u64;
  let holders = ranked
    .into_iter()
    .skip(offset)
    .take(limit)
    .map(|(address, balance, outputs)| DuneHolderRow { address, balance: balance.to_string(), outputs })
    .collect();

  Ok(Some(DuneDetail {
    summary: dune_summary(meta, &entry, dune_entry(config, dune_id)?.as_ref()),
    height_start: terms.height_start,
    height_end: terms.height_end,
    offset_start: terms.offset_start,
    offset_end: terms.offset_end,
    holder_count,
    holders,
    holders_offset: offset,
    circulating: circulating.to_string(),
  }))
}

// ---- token detail: deploys, activity, holder counts, etchings ----

pub fn get_drc20_deploy(config: &Config, tick: &str) -> Result<Option<Drc20Deploy>> {
  let db = open_db(&config.db_path())?;
  match db.open_tree("drc20_deploy")?.get(tick.as_bytes())? {
    Some(raw) => Ok(Some(bincode::deserialize(raw.as_ref())?)),
    None => Ok(None),
  }
}

/// A page of a token's activity, newest first, and whether more follows.
pub fn list_activity(config: &Config, scope: &str, offset: usize, limit: usize) -> Result<(Vec<ActivityEvent>, bool)> {
  let db = open_db(&config.db_path())?;
  let tree = db.open_tree("token_activity")?;
  let mut seen = 0usize;
  let mut out = Vec::new();
  let mut more = false;
  tree.for_each_prefix(format!("{scope}|"), |_, v| {
    if seen < offset {
      seen += 1;
      return Ok(true);
    }
    if out.len() == limit {
      more = true;
      return Ok(false);
    }
    out.push(bincode::deserialize::<ActivityEvent>(v)?);
    Ok(true)
  })?;
  Ok((out, more))
}

/// Holder count for every DRC-20 tick, in one pass over the balances.
pub fn drc20_holder_counts(config: &Config) -> Result<HashMap<String, u32>> {
  let db = open_db(&config.db_path())?;
  let mut counts: HashMap<String, u32> = HashMap::new();
  db.open_tree("drc20_balance")?.for_each_prefix(b"B|", |_, v| {
    let bal: Drc20Balance = bincode::deserialize(v)?;
    if bal.overall > 0 {
      *counts.entry(bal.tick).or_default() += 1;
    }
    Ok(true)
  })?;
  Ok(counts)
}

/// Unspent outputs of an address per the index: (txid, vout, koinu), in outpoint order.
pub fn address_outpoints(config: &Config, address: &str) -> Result<Vec<(String, u32, u64)>> {
  let db = open_db(&config.db_path())?;
  let prefix = format!("{address}|");
  let mut out = Vec::new();
  db.open_tree("outpoints_by_address")?.for_each_prefix(prefix.as_bytes(), |k, v| {
    let outpoint = std::str::from_utf8(&k[prefix.len()..]).context("outpoint utf8")?;
    if let Some((txid, vout)) = outpoint.split_once(':')
      && let Ok(vout) = vout.parse::<u32>()
    {
      out.push((txid.to_string(), vout, decode_u64(v)?));
    }
    Ok(true)
  })?;
  Ok(out)
}

/// The transaction that spends `txid:vout` and which of its inputs does, with
/// its height, looking in blocks `from..=to`. There is no spend index: this is
/// for following inscription reveal chains, which go on within a few blocks.
pub async fn find_spender(config: &Config, txid: &str, vout: u32, from: u64, to: u64) -> Result<Option<(String, usize, u64)>> {
  let client = indexer_rpc_client()?;
  for h in from..=to {
    let block = repair::fetch_block(client, config, h).await?;
    for tx in &block.tx {
      for (i, vin) in tx.vin.iter().enumerate() {
        if vin.vout == Some(vout) && vin.txid.as_deref() == Some(txid) {
          return Ok(Some((tx.txid.clone(), i, h)));
        }
      }
    }
  }
  Ok(None)
}

/// Holder count for every dune: distinct owners of the outputs holding it.
pub fn dune_holder_counts(config: &Config) -> Result<HashMap<String, u32>> {
  dunes::dune_owner_counts(config)
}

/// Where a dune was etched, read back from the etching block.
#[derive(Debug, Serialize, Clone)]
pub struct DuneEtching {
  pub txid: String,
  pub time: u64,
  /// Owner of the etching transaction's first input: who paid for it.
  pub etched_by: Option<String>,
  /// Where the premine went. None when edicts split it, or a cenotaph burnt it.
  pub premine_to: Option<String>,
  pub premine_burned: bool,
}

fn indexer_rpc_client() -> Result<&'static Client> {
  static CLIENT: OnceLock<Client> = OnceLock::new();
  if let Some(c) = CLIENT.get() {
    return Ok(c);
  }
  let built = Client::builder().timeout(Duration::from_secs(60)).build().context("build rpc client")?;
  Ok(CLIENT.get_or_init(|| built))
}

fn vout_address(vout: &RpcVout) -> Option<String> {
  vout.script_pub_key.addresses.as_ref().and_then(|a| a.first()).cloned()
}

/// The transaction that etched `dune_id`, from the index's record of it, and
/// where its premine went: the premine is an edict to output 1, so when it
/// is the only id-0 edict that output got it all.
pub async fn find_dune_etching(config: &Config, dune_id: &str, _etched_height: u64) -> Result<Option<DuneEtching>> {
  let Some(entry) = dune_entries(config)?.remove(dune_id) else {
    return Ok(None);
  };
  let client = indexer_rpc_client()?;
  let tx: RpcTx = rpc_call(client, config, "getrawtransaction", serde_json::json!([entry.etching, true])).await?;
  let stone = dunes::Stone::from_tx(&tx).unwrap_or_default();
  let only_premine = stone.edicts.iter().filter(|e| e.id == 0).count() == 1;
  let to = tx.vout.get(1);
  let premine_burned = entry.premine > 0 && (stone.cenotaph || to.is_some_and(is_op_return_any));
  let premine_to = (entry.premine > 0 && only_premine && !premine_burned).then(|| to.and_then(vout_address)).flatten();
  let etched_by = match (tx.vin.first().and_then(|v| v.txid.clone()), tx.vin.first().and_then(|v| v.vout)) {
    (Some(prev), Some(n)) => {
      let prev_tx: RpcTx = rpc_call(client, config, "getrawtransaction", serde_json::json!([prev, true])).await?;
      prev_tx.vout.iter().find(|o| o.n == n).and_then(vout_address)
    }
    _ => None,
  };
  Ok(Some(DuneEtching { txid: tx.txid.clone(), time: entry.timestamp, etched_by, premine_to, premine_burned }))
}

/// OP_RETURN by script bytes when the node gave them, else by asm.
fn is_op_return_any(vout: &RpcVout) -> bool {
  match vout.script_pub_key.hex.as_deref() {
    Some(h) => h.starts_with("6a"),
    None => is_op_return(vout),
  }
}

const DEPLOY_BACKFILL_KEY: &[u8] = b"drc20_deploy_backfill_v1";
const ACTIVITY_SINCE_KEY: &[u8] = b"activity_since";

/// First block whose token activity was recorded, once recording has begun.
pub fn activity_since(config: &Config) -> Result<Option<u64>> {
  let db = open_db(&config.db_path())?;
  match db.open_tree("meta")?.get(ACTIVITY_SINCE_KEY)? {
    Some(raw) => Ok(Some(decode_u64(raw.as_ref())?)),
    None => Ok(None),
  }
}

pub fn drc20_deploy_backfill_done(config: &Config) -> Result<bool> {
  let db = open_db(&config.db_path())?;
  Ok(db.open_tree("meta")?.get(DEPLOY_BACKFILL_KEY)?.is_some())
}

/// One-off: records deploy details for tokens deployed before deploys were
/// recorded during indexing. Runs alongside the indexer and only ever adds
/// rows that are missing.
///
/// Every stored inscription is read once, and a deploy inscription is a
/// candidate for a tick only if it passes the same validation as indexing and
/// its supply, limit and decimals equal what the index holds for that tick:
/// the accepted deploy is what created those values. Among candidates the
/// earliest in chain order is the deploy, as first deploy wins.
pub async fn backfill_drc20_deploys(config: Config) -> Result<()> {
  if drc20_deploy_backfill_done(&config)? {
    return Ok(());
  }
  info!("drc20 deploy backfill: scanning stored inscriptions for past deploys");
  let started = Instant::now();
  let scan_config = config.clone();
  let candidates = tokio::task::spawn_blocking(move || -> Result<HashMap<String, Vec<String>>> {
    let db = open_db(&scan_config.db_path())?;
    let content = db.open_tree("inscription_content")?;
    let tokens = db.open_tree("drc20_token_info")?;
    let deploys = db.open_tree("drc20_deploy")?;
    let mut by_tick: HashMap<String, Vec<String>> = HashMap::new();
    let mut scanned = 0u64;
    content.for_each_prefix(b"", |k, v| {
      scanned += 1;
      if scanned % 5_000_000 == 0 {
        info!("drc20 deploy backfill: {} inscriptions read", scanned);
      }
      // Deploys are a few hundred bytes of JSON; skip images unread.
      if v.len() > 4096 {
        return Ok(true);
      }
      let Ok(rec) = decode_inscription_content(v) else {
        return Ok(true);
      };
      let Some(Drc20Action::Deploy { tick, max_supply, mint_limit, decimals }) = parse_drc20_action(&rec.content_type, &rec.body) else {
        return Ok(true);
      };
      let Ok(tick) = canonical_tick(&tick) else {
        return Ok(true);
      };
      let Some((supply, limit, dec)) = validate_drc20_deploy(&max_supply, mint_limit.as_deref(), decimals.as_deref()) else {
        return Ok(true);
      };
      let Some(raw) = tokens.get(token_key(&tick).as_bytes())? else {
        return Ok(true);
      };
      let info: Drc20TokenInfo = bincode::deserialize(raw.as_ref())?;
      if (info.supply, info.limit_per_mint, info.decimals) != (supply, limit, dec) || deploys.get(tick.as_bytes())?.is_some() {
        return Ok(true);
      }
      by_tick.entry(tick).or_default().push(String::from_utf8_lossy(k).to_string());
      Ok(true)
    })?;
    info!("drc20 deploy backfill: {} inscriptions read, {} ticks to resolve", scanned, by_tick.len());
    Ok(by_tick)
  })
  .await
  .context("deploy scan task")??;

  let client = indexer_rpc_client()?;
  let db = open_db(&config.db_path())?;
  let deploys = db.open_tree("drc20_deploy")?;
  let mut headers: HashMap<String, (u64, u64)> = HashMap::new();
  let mut positions: HashMap<String, Vec<String>> = HashMap::new();
  let (mut recorded, mut unresolved) = (0usize, 0usize);

  for (i, (tick, ids)) in candidates.into_iter().enumerate() {
    if i > 0 && i % 5000 == 0 {
      info!("drc20 deploy backfill: {} ticks resolved", i);
    }
    // Step 1: where each candidate was confirmed.
    let mut resolved: Vec<(u64, String, Drc20Deploy)> = Vec::new(); // (height, block hash, deploy)
    for id in ids {
      let Some(txid) = id.strip_suffix("i0") else {
        continue;
      };
      let Ok(tx) = rpc_call::<Value>(client, &config, "getrawtransaction", serde_json::json!([txid, true])).await else {
        continue;
      };
      let Some(hash) = tx["blockhash"].as_str().map(str::to_string) else {
        continue;
      };
      let (height, time) = match headers.get(&hash) {
        Some(h) => *h,
        None => {
          let header: Value = rpc_call(client, &config, "getblockheader", serde_json::json!([hash])).await?;
          let h = (header["height"].as_u64().unwrap_or(0), header["time"].as_u64().unwrap_or(0));
          headers.insert(hash.clone(), h);
          h
        }
      };
      // The inscription starts on the reveal's first output, and the deploy
      // is credited to whoever that output pays.
      let deployer = tx["vout"][0]["scriptPubKey"]["addresses"][0].as_str().unwrap_or("").to_string();
      resolved.push((height, hash, Drc20Deploy { inscription_id: id.clone(), txid: txid.to_string(), deployer, height, time }));
    }

    // Step 2: the earliest. Position in the block breaks a tie on height and
    // is only fetched when there is one.
    let best = match resolved.iter().map(|(h, _, _)| *h).min() {
      None => None,
      Some(min) => {
        let mut tied: Vec<(String, Drc20Deploy)> =
          resolved.into_iter().filter(|(h, _, _)| *h == min).map(|(_, hash, d)| (hash, d)).collect();
        if tied.len() == 1 {
          tied.pop().map(|(_, d)| d)
        } else {
          let hash = tied[0].0.clone();
          if !positions.contains_key(&hash) {
            let block: Value = rpc_call(client, &config, "getblock", serde_json::json!([hash, 1])).await?;
            let txids = block["tx"].as_array().map(|a| a.iter().filter_map(|t| t.as_str().map(str::to_string)).collect()).unwrap_or_default();
            positions.insert(hash.clone(), txids);
          }
          let order = &positions[&hash];
          tied
            .into_iter()
            .min_by_key(|(_, d)| order.iter().position(|t| *t == d.txid).unwrap_or(usize::MAX))
            .map(|(_, d)| d)
        }
      }
    };
    match best {
      Some(deploy) if deploys.get(tick.as_bytes())?.is_none() => {
        deploys.insert(tick.as_bytes(), bincode::serialize(&deploy)?)?;
        recorded += 1;
      }
      Some(_) => {}
      None => unresolved += 1,
    }
  }

  db.open_tree("meta")?.insert(DEPLOY_BACKFILL_KEY, b"1")?;
  db.flush()?;
  info!(
    "drc20 deploy backfill: done in {:.0?}: {} deploys recorded, {} ticks unresolved",
    started.elapsed(),
    recorded,
    unresolved
  );
  Ok(())
}

/// Single node RPC for the API layer, failing fast.
///
/// Deliberately not `rpc_call`: the node answers an unknown txid or hash with
/// HTTP 500, which `rpc_call` treats as transient and retries for seconds. That
/// is right for the indexer but would stall every failed explorer lookup.
pub async fn node_rpc(config: &Config, method: &str, params: Value) -> Result<Value> {
  static CLIENT: OnceLock<Client> = OnceLock::new();
  let client = match CLIENT.get() {
    Some(client) => client,
    None => {
      let built = Client::builder()
        .timeout(Duration::from_secs(20))
        .build()
        .context("build rpc client")?;
      CLIENT.get_or_init(|| built)
    }
  };

  let req = JsonRpcRequest {
    jsonrpc: "1.0",
    id: "dogeord-api",
    method,
    params,
  };
  let resp: JsonRpcResponse<Value> = client
    .post(&config.rpc_url)
    .basic_auth(&config.rpc_user, Some(&config.rpc_password))
    .json(&req)
    .send()
    .await
    .context("send rpc request")?
    .json()
    .await
    .context("decode rpc json")?;

  if let Some(err) = resp.error {
    return Err(anyhow!("rpc error: {}", err.message));
  }
  resp.result.ok_or_else(|| anyhow!("missing rpc result for method {method}"))
}

async fn rpc_call<T: for<'de> Deserialize<'de>>(
  client: &Client,
  cfg: &Config,
  method: &str,
  params: serde_json::Value,
) -> Result<T> {
  let mut attempt = 0u32;
  loop {
    attempt += 1;
    let req = JsonRpcRequest {
      jsonrpc: "1.0",
      id: "dogeord",
      method,
      params: params.clone(),
    };

    let call = async {
      let resp: JsonRpcResponse<T> = client
        .post(&cfg.rpc_url)
        .basic_auth(&cfg.rpc_user, Some(&cfg.rpc_password))
        .json(&req)
        .send()
        .await
        .context("send rpc request")?
        .error_for_status()
        .context("rpc http status error")?
        .json()
        .await
        .context("decode rpc json")?;

      if let Some(err) = resp.error {
        return Err(anyhow!("rpc error: {}", err.message));
      }

      resp.result.ok_or_else(|| anyhow!("missing rpc result for method {method}"))
    }
    .await;

    match call {
      Ok(v) => return Ok(v),
      Err(err) => {
        let retryable = err
          .chain()
          .find_map(|cause| cause.downcast_ref::<reqwest::Error>())
          .map(|e| e.is_timeout() || matches!(e.status(), Some(s) if s.is_server_error()))
          .unwrap_or(false);

        if retryable && attempt < 8 {
          let delay_ms = (100u64).saturating_mul(2u64.saturating_pow(attempt - 1)).min(5_000);
          warn!(
            "transient rpc failure on {} (attempt {}/8): {}. retrying in {}ms",
            method, attempt, err, delay_ms
          );
          sleep(Duration::from_millis(delay_ms)).await;
          continue;
        }

        return Err(err);
      }
    }
  }
}

fn open_db(db_path: &str) -> Result<store::Db> {
  static DB: OnceLock<store::Db> = OnceLock::new();
  // Serialises the first open. RocksDB can be opened once per process, and
  // without this two callers starting together (the indexer and the deploy
  // backfill, at launch) both saw "not open yet", both opened, and the second
  // failed on the lock and took the process down.
  static OPENING: std::sync::Mutex<()> = std::sync::Mutex::new(());

  if let Some(db) = DB.get() {
    return Ok(db.clone());
  }
  let _opening = OPENING.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
  if let Some(db) = DB.get() {
    return Ok(db.clone());
  }

  // RocksDB, via the sled-shaped shim in store.rs.
  //
  // Phase timing put ~85% of indexing wall time inside the old sled store
  // (57% writing outputs, 28% reading inputs) against ~13% parsing, with the
  // process under one core - the store, not CPU, was the constraint. sled also
  // amplified ~1 MB of logical writes per block into ~16 MB on disk.
  //
  // DOGEORD_SLED_CACHE_MB (or SPOOKY_SLED_CACHE_MB) is still honoured as the sizing knob so existing
  // launch scripts keep working; it now sizes RocksDB write buffers.
  let cache_mb: usize = dogeord_core::setting("SLED_CACHE_MB")
    .and_then(|v| v.parse().ok())
    .filter(|v| *v > 0)
    .unwrap_or(4096);

  let db = store::Db::open(db_path, cache_mb)?;
  info!("rocksdb opened at {} (sizing hint {} MB)", db_path, cache_mb);

  // One-off migration for an index built before bloom filters were configured.
  // Filters live inside each SST, so existing files keep the old format until
  // rewritten; without this, point lookups against already-indexed data keep
  // scanning every file in every level.
  if dogeord_core::setting("COMPACT_ON_START").is_some() {
    info!("compacting all column families to apply current table options (one-off, slow)");
    let t = std::time::Instant::now();
    db.compact_all()?;
    info!("compaction finished in {:.1}s", t.elapsed().as_secs_f64());
  }
  let _ = DB.set(db.clone());
  Ok(db)
}

#[cfg(test)]
mod dogemap_tests {
  use super::*;

  fn db() -> store::Db {
    store::Db::temporary().unwrap()
  }

  #[test]
  fn parses_plain_claim() {
    assert_eq!(parse_dogemap_number(b"123.dogemap"), Some(123));
  }

  #[test]
  fn suffix_is_case_insensitive() {
    assert_eq!(parse_dogemap_number(b"123.DOGEMAP"), Some(123));
    assert_eq!(parse_dogemap_number(b"123.DogeMap"), Some(123));
  }

  #[test]
  fn surrounding_whitespace_is_ignored() {
    assert_eq!(parse_dogemap_number(b"  456.dogemap \n"), Some(456));
  }

  #[test]
  fn block_zero_is_claimable() {
    assert_eq!(parse_dogemap_number(b"0.dogemap"), Some(0));
  }

  #[test]
  fn rejects_leading_zeros() {
    // Otherwise "007.dogemap" and "7.dogemap" are two texts claiming one block.
    assert_eq!(parse_dogemap_number(b"007.dogemap"), None);
    assert_eq!(parse_dogemap_number(b"00.dogemap"), None);
  }

  #[test]
  fn rejects_non_numeric_and_decorated_numbers() {
    assert_eq!(parse_dogemap_number(b"+7.dogemap"), None);
    assert_eq!(parse_dogemap_number(b"-7.dogemap"), None);
    assert_eq!(parse_dogemap_number(b"1 2.dogemap"), None);
    // "1.5" splits to number_part "1.5", which is not all digits.
    assert_eq!(parse_dogemap_number(b"1.5.dogemap"), None);
  }

  #[test]
  fn rejects_wrong_or_missing_suffix() {
    assert_eq!(parse_dogemap_number(b"123.bitmap"), None);
    assert_eq!(parse_dogemap_number(b"123"), None);
    assert_eq!(parse_dogemap_number(b".dogemap"), None);
    assert_eq!(parse_dogemap_number(b""), None);
  }

  #[test]
  fn rejects_non_utf8() {
    assert_eq!(parse_dogemap_number(&[0xff, 0xfe, 0x2e]), None);
  }

  #[test]
  fn first_claim_wins_and_later_claims_are_rejected() {
    let db = db();
    let by_number = db.open_tree("dogemap_by_number").unwrap();
    let by_insc = db.open_tree("dogemap_by_inscription").unwrap();
    let by_addr = db.open_tree("dogemap_by_address").unwrap();
    let mut undo = UndoRecorder::default();

    let first = apply_dogemap_claim_with_undo(
      &by_number, &by_insc, &by_addr, 42, "aaai0", "aaa", "DAddr1", 100, 1, &mut undo,
    )
    .unwrap();
    assert!(first, "first claim should be accepted");

    let second = apply_dogemap_claim_with_undo(
      &by_number, &by_insc, &by_addr, 42, "bbbi0", "bbb", "DAddr2", 101, 2, &mut undo,
    )
    .unwrap();
    assert!(!second, "second claim on same number must be rejected");

    let stored: DogemapEntry =
      bincode::deserialize(&by_number.get(encode_u64(42)).unwrap().unwrap()).unwrap();
    assert_eq!(stored.inscription_id, "aaai0");
    assert_eq!(stored.owner, "DAddr1");
  }

  #[test]
  fn cannot_claim_a_future_block() {
    let db = db();
    let by_number = db.open_tree("dogemap_by_number").unwrap();
    let by_insc = db.open_tree("dogemap_by_inscription").unwrap();
    let by_addr = db.open_tree("dogemap_by_address").unwrap();
    let mut undo = UndoRecorder::default();

    // Claiming block 500 while indexing height 100 must not be allowed.
    let claimed = apply_dogemap_claim_with_undo(
      &by_number, &by_insc, &by_addr, 500, "aaai0", "aaa", "DAddr1", 100, 1, &mut undo,
    )
    .unwrap();
    assert!(!claimed);
    assert!(by_number.get(encode_u64(500)).unwrap().is_none());

    // The current height itself is claimable.
    let at_tip = apply_dogemap_claim_with_undo(
      &by_number, &by_insc, &by_addr, 100, "cccti0", "ccc", "DAddr1", 100, 1, &mut undo,
    )
    .unwrap();
    assert!(at_tip);
  }

  #[test]
  fn ownership_follows_the_inscription() {
    let db = db();
    let by_number = db.open_tree("dogemap_by_number").unwrap();
    let by_insc = db.open_tree("dogemap_by_inscription").unwrap();
    let by_addr = db.open_tree("dogemap_by_address").unwrap();
    let mut undo = UndoRecorder::default();

    apply_dogemap_claim_with_undo(
      &by_number, &by_insc, &by_addr, 7, "aaai0", "aaa", "DOld", 10, 1, &mut undo,
    )
    .unwrap();
    assert!(by_addr.get(dogemap_address_key("DOld", 7).as_bytes()).unwrap().is_some());

    move_dogemap_owner_with_undo(&by_number, &by_insc, &by_addr, "aaai0", "DNew", &mut undo)
      .unwrap();

    let stored: DogemapEntry =
      bincode::deserialize(&by_number.get(encode_u64(7)).unwrap().unwrap()).unwrap();
    assert_eq!(stored.owner, "DNew");
    // The stale owner index must be gone, or the old address still lists it.
    assert!(by_addr.get(dogemap_address_key("DOld", 7).as_bytes()).unwrap().is_none());
    assert!(by_addr.get(dogemap_address_key("DNew", 7).as_bytes()).unwrap().is_some());
  }

  #[test]
  fn moving_an_inscription_without_a_claim_is_a_noop() {
    let db = db();
    let by_number = db.open_tree("dogemap_by_number").unwrap();
    let by_insc = db.open_tree("dogemap_by_inscription").unwrap();
    let by_addr = db.open_tree("dogemap_by_address").unwrap();
    let mut undo = UndoRecorder::default();

    move_dogemap_owner_with_undo(&by_number, &by_insc, &by_addr, "unknowni0", "DNew", &mut undo)
      .unwrap();
    assert_eq!(by_number.len().unwrap(), 0);
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  fn test_db() -> store::Db {
    store::Db::temporary().expect("open temp rocksdb")
  }

  fn get_balance(tree: &store::Tree, address: &str, tick: &str) -> Drc20Balance {
    let k = balance_key(address, tick);
    let raw = tree.get(k.as_bytes()).unwrap().unwrap();
    bincode::deserialize(raw.as_ref()).unwrap()
  }

  fn push(data: &[u8]) -> Vec<u8> {
    assert!(data.len() <= 75);
    let mut out = Vec::with_capacity(data.len() + 1);
    out.push(data.len() as u8);
    out.extend_from_slice(data);
    out
  }

  #[test]
  fn drc20_tick_lengths_1_to_6_bytes() {
    assert_eq!(canonical_tick("a").unwrap(), "A");
    assert_eq!(canonical_tick("dogi").unwrap(), "DOGI");
    assert_eq!(canonical_tick("doges").unwrap(), "DOGES");
    assert_eq!(canonical_tick("dogeos").unwrap(), "DOGEOS");
    assert_eq!(canonical_tick("Ab-1.x").unwrap(), "AB-1.X");
    assert!(canonical_tick("").is_err());
    assert!(canonical_tick("dogecoi").is_err());
    // Multi-byte UTF-8: the limit is bytes, not characters.
    assert_eq!("ÐÐÐ".len(), 6);
    assert_eq!(canonical_tick("ÐÐÐ").unwrap(), "ððð".to_ascii_uppercase());
    assert_eq!("ÐÐÐa".len(), 7);
    assert!(canonical_tick("ÐÐÐa").is_err());
    assert_eq!("🐕🐕".len(), 8);
    assert!(canonical_tick("🐕🐕").is_err());
    assert_eq!(canonical_tick("🐕ab").unwrap(), "🐕AB");
    // Case folds as before, Unicode included.
    assert_eq!(canonical_tick("ΦOG").unwrap(), canonical_tick("φog").unwrap());
    // '|' separates key parts, so no tick may hold it.
    assert!(canonical_tick("|").is_err());
    assert!(canonical_tick("ab|c").is_err());
    assert!(canonical_tick("dog|").is_err());
  }

  fn drc20_op_at(
    trees: (&store::Tree, &store::Tree, &store::Tree),
    id: &str,
    body: String,
    height: u64,
  ) -> Option<Drc20Applied> {
    let action = parse_drc20_action("text/plain", body.as_bytes()).expect("parses");
    apply_drc20_new_action_with_undo(trees.0, trees.1, trees.2, "DADDR1", id, action, height, None).unwrap()
  }

  fn drc20_ops(tick: &str) -> (String, String, String) {
    (
      format!(r#"{{"p":"drc-20","op":"deploy","tick":"{tick}","max":"1000","lim":"10"}}"#),
      format!(r#"{{"p":"drc-20","op":"mint","tick":"{tick}","amt":"10"}}"#),
      format!(r#"{{"p":"drc-20","op":"transfer","tick":"{tick}","amt":"5"}}"#),
    )
  }

  #[test]
  fn drc20_four_byte_ticks_valid_before_and_after_activation() {
    for height in [4_600_000, EXTENDED_TICK_ACTIVATION_HEIGHT - 1, EXTENDED_TICK_ACTIVATION_HEIGHT, EXTENDED_TICK_ACTIVATION_HEIGHT + 1] {
      let db = test_db();
      let (t, b, x) = (db.open_tree("drc20_token_info").unwrap(), db.open_tree("drc20_balance").unwrap(), db.open_tree("drc20_transferable_by_id").unwrap());
      let (deploy, mint, transfer) = drc20_ops("abcd");
      assert!(drc20_op_at((&t, &b, &x), "d", deploy, height).is_some(), "4-byte deploy at {height}");
      assert!(drc20_op_at((&t, &b, &x), "m", mint, height).is_some(), "4-byte mint at {height}");
      assert!(drc20_op_at((&t, &b, &x), "x", transfer, height).is_some(), "4-byte transfer at {height}");
      assert_eq!(get_balance(&b, "DADDR1", "ABCD").transferable, 5 * 10u128.pow(18));
    }
  }

  #[test]
  fn drc20_extended_ticks_invalid_before_activation_height() {
    for tick in ["a", "ab", "abc", "abcde", "abcdef", "\u{1F415}ab"] {
      for height in [4_600_000, EXTENDED_TICK_ACTIVATION_HEIGHT - 1] {
        let db = test_db();
        let (t, b, x) = (db.open_tree("drc20_token_info").unwrap(), db.open_tree("drc20_balance").unwrap(), db.open_tree("drc20_transferable_by_id").unwrap());
        let (deploy, mint, transfer) = drc20_ops(tick);
        assert!(drc20_op_at((&t, &b, &x), "d0", deploy.clone(), height).is_none(), "{tick} deploy at {height}");
        assert!(t.get(token_key(&canonical_tick(tick).unwrap()).as_bytes()).unwrap().is_none());
        // Deployed at activation: an earlier mint or transfer still does nothing.
        assert!(drc20_op_at((&t, &b, &x), "d1", deploy, EXTENDED_TICK_ACTIVATION_HEIGHT).is_some());
        assert!(drc20_op_at((&t, &b, &x), "m0", mint.clone(), height).is_none(), "{tick} mint at {height}");
        assert!(drc20_op_at((&t, &b, &x), "m1", mint, EXTENDED_TICK_ACTIVATION_HEIGHT).is_some());
        assert!(drc20_op_at((&t, &b, &x), "x0", transfer, height).is_none(), "{tick} transfer at {height}");
        assert!(x.get(b"x0").unwrap().is_none(), "no open transfer to settle");
        let bal = get_balance(&b, "DADDR1", &canonical_tick(tick).unwrap());
        assert_eq!((bal.overall, bal.transferable), (10 * 10u128.pow(18), 0));
      }
    }
  }

  #[test]
  fn drc20_extended_ticks_valid_from_activation_height() {
    for tick in ["a", "ab", "abc", "abcde", "abcdef"] {
      for height in [EXTENDED_TICK_ACTIVATION_HEIGHT, EXTENDED_TICK_ACTIVATION_HEIGHT + 1, 7_000_000] {
        let db = test_db();
        let (t, b, x) = (db.open_tree("drc20_token_info").unwrap(), db.open_tree("drc20_balance").unwrap(), db.open_tree("drc20_transferable_by_id").unwrap());
        let (deploy, mint, transfer) = drc20_ops(tick);
        assert!(drc20_op_at((&t, &b, &x), "d", deploy, height).is_some(), "{tick} deploy at {height}");
        assert!(drc20_op_at((&t, &b, &x), "m", mint, height).is_some(), "{tick} mint at {height}");
        assert!(drc20_op_at((&t, &b, &x), "x", transfer, height).is_some(), "{tick} transfer at {height}");
        assert!(process_drc20_transfer_move(&b, &x, "x", "DADDR2").is_ok());
        assert_eq!(get_balance(&b, "DADDR2", &canonical_tick(tick).unwrap()).overall, 5 * 10u128.pow(18));
      }
    }
    // A 7-byte tick is never valid.
    let db = test_db();
    let (t, b, x) = (db.open_tree("drc20_token_info").unwrap(), db.open_tree("drc20_balance").unwrap(), db.open_tree("drc20_transferable_by_id").unwrap());
    assert!(drc20_op_at((&t, &b, &x), "d", drc20_ops("abcdefg").0, EXTENDED_TICK_ACTIVATION_HEIGHT).is_none());
  }

  #[test]
  fn drc20_tick_length_is_as_inscribed_not_case_folded() {
    // "SU\u{130}" is 4 bytes as inscribed; its case-folded form is 5.
    assert!(drc20_tick_active_at("SU\u{130}", EXTENDED_TICK_ACTIVATION_HEIGHT - 1));
    assert!(!drc20_tick_active_at("sui\u{307}", EXTENDED_TICK_ACTIVATION_HEIGHT - 1));
    assert!(drc20_tick_active_at("sui\u{307}", EXTENDED_TICK_ACTIVATION_HEIGHT));
  }

  #[test]
  fn drc20_shortest_one_byte_ops_parse_and_apply() {
    let db = test_db();
    let token_tree = db.open_tree("drc20_token_info").unwrap();
    let balance_tree = db.open_tree("drc20_balance").unwrap();
    let transferable_tree = db.open_tree("drc20_transferable_by_id").unwrap();
    let deploy = br#"{"p":"drc-20","op":"deploy","tick":"a","max":"10"}"#;
    let mint = br#"{"p":"drc-20","op":"mint","tick":"a","amt":"1"}"#;
    let transfer = br#"{"p":"drc-20","op":"transfer","tick":"a","amt":"1"}"#;
    for b in [&deploy[..], &mint[..], &transfer[..]] {
      assert!(b.len() >= 40, "{} bytes", b.len());
    }
    let d = parse_drc20_action("text/plain", deploy).expect("1-byte deploy parses");
    apply_drc20_new_action(&token_tree, &balance_tree, &transferable_tree, "D1", "d0i0", d).unwrap();
    let m = parse_drc20_action("text/plain;charset=utf-8", mint).expect("1-byte mint parses");
    apply_drc20_new_action(&token_tree, &balance_tree, &transferable_tree, "D1", "m0i0", m).unwrap();
    assert_eq!(get_balance(&balance_tree, "D1", "A").overall, 10u128.pow(18));
    let t = parse_drc20_action("application/json", transfer).expect("1-byte transfer parses");
    apply_drc20_new_action(&token_tree, &balance_tree, &transferable_tree, "D1", "t0i0", t).unwrap();
    assert_eq!(get_balance(&balance_tree, "D1", "A").transferable, 10u128.pow(18));
  }

  #[test]
  fn drc20_five_and_six_byte_ticks_deploy_and_mint_but_seven_and_pipe_do_not() {
    let db = test_db();
    let token_tree = db.open_tree("drc20_token_info").unwrap();
    let balance_tree = db.open_tree("drc20_balance").unwrap();
    let transferable_tree = db.open_tree("drc20_transferable_by_id").unwrap();
    for (tick, ok) in [("doges", true), ("DogeOS", true), ("dogecoi", false), ("do|ge", false), ("", false)] {
      let deploy = Drc20Action::Deploy { tick: tick.to_string(), max_supply: "1000".into(), mint_limit: Some("10".into()), decimals: Some("0".into()) };
      apply_drc20_new_action(&token_tree, &balance_tree, &transferable_tree, "D1", &format!("{tick}d"), deploy).unwrap();
      let mint = Drc20Action::Mint { tick: tick.to_lowercase(), amount: "10".into() };
      apply_drc20_new_action(&token_tree, &balance_tree, &transferable_tree, "D2", &format!("{tick}m"), mint).unwrap();
      let canon = tick.to_lowercase().to_ascii_uppercase();
      assert_eq!(token_tree.get(token_key(&canon).as_bytes()).unwrap().is_some(), ok, "{tick}");
      if ok {
        assert_eq!(get_balance(&balance_tree, "D2", &canon).overall, 10);
      }
    }
  }

  fn script_from_pushes(pushes: &[&[u8]], trailing_op: Option<u8>) -> Vec<u8> {
    let mut script = Vec::new();
    for p in pushes {
      script.extend_from_slice(&push(p));
    }
    if let Some(op) = trailing_op {
      script.push(op);
    }
    script
  }

  #[test]
  fn rollback_restores_previous_state_from_undo_log() {
    let db = test_db();
    let meta = db.open_tree("meta").unwrap();
    let blocks = db.open_tree("blocks").unwrap();
    let undo_by_height = db.open_tree("undo_by_height").unwrap();
    let utxo = db.open_tree("utxo_by_outpoint").unwrap();

    utxo.insert(b"k", b"old".as_slice()).unwrap();

    let mut undo = UndoRecorder::default();
    undo
      .insert("utxo_by_outpoint", &utxo, b"k", b"new".to_vec())
      .unwrap();

    let height = 42u64;
    undo_by_height
      .insert(encode_u64(height), bincode::serialize(&undo.into_ops()).unwrap())
      .unwrap();
    blocks.insert(encode_u64(height), b"blockhash").unwrap();
    meta.insert(b"indexed_height", encode_u64(height).to_vec()).unwrap();

    rollback_one_height(&db, &blocks, &meta, &undo_by_height, height).unwrap();

    assert_eq!(utxo.get(b"k").unwrap().as_deref(), Some(&b"old"[..]));
    assert!(blocks.get(encode_u64(height)).unwrap().is_none());
    assert!(undo_by_height.get(encode_u64(height)).unwrap().is_none());
    assert_eq!(
      decode_u64(meta.get(b"indexed_height").unwrap().unwrap().as_ref()).unwrap(),
      height - 1
    );
  }


  #[test]
  fn drc20_deploy_mint_transfer_lifecycle() {
    let db = test_db();
    let token_tree = db.open_tree("drc20_token_info").unwrap();
    let balance_tree = db.open_tree("drc20_balance").unwrap();
    let transferable_tree = db.open_tree("drc20_transferable_by_id").unwrap();

    // deploy
    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc0",
      Drc20Action::Deploy {
        tick: "dogi".to_string(),
        max_supply: "1000".to_string(),
        mint_limit: Some("100".to_string()),
        decimals: Some("0".to_string()),
      },
    )
    .unwrap();

    // duplicate deploy ignored
    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc1",
      Drc20Action::Deploy {
        tick: "DOGI".to_string(),
        max_supply: "999999".to_string(),
        mint_limit: Some("999".to_string()),
        decimals: Some("0".to_string()),
      },
    )
    .unwrap();

    let tk = token_key("DOGI");
    let info_raw = token_tree.get(tk.as_bytes()).unwrap().unwrap();
    let info: Drc20TokenInfo = bincode::deserialize(info_raw.as_ref()).unwrap();
    assert_eq!(info.supply, 1000);
    assert_eq!(info.limit_per_mint, 100);
    assert_eq!(info.decimals, 0);

    // mint 80
    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc2",
      Drc20Action::Mint {
        tick: "dogi".to_string(),
        amount: "80".to_string(),
      },
    )
    .unwrap();

    let b = get_balance(&balance_tree, "DADDR1", "DOGI");
    assert_eq!(b.overall, 80);
    assert_eq!(b.transferable, 0);

    // transfer inscribe 30 (locks transferable)
    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "txinsc3i0",
      Drc20Action::TransferInscribe {
        tick: "DOGI".to_string(),
        amount: "30".to_string(),
      },
    )
    .unwrap();

    let b = get_balance(&balance_tree, "DADDR1", "DOGI");
    assert_eq!(b.overall, 80);
    assert_eq!(b.transferable, 30);

    // move transfer inscription to receiver => settles transfer
    process_drc20_transfer_move(&balance_tree, &transferable_tree, "txinsc3i0", "DADDR2").unwrap();

    let b1 = get_balance(&balance_tree, "DADDR1", "DOGI");
    let b2 = get_balance(&balance_tree, "DADDR2", "DOGI");
    assert_eq!(b1.overall, 50);
    assert_eq!(b1.transferable, 0);
    assert_eq!(b2.overall, 30);
    assert_eq!(b2.transferable, 0);
    assert!(transferable_tree.get("txinsc3i0".as_bytes()).unwrap().is_none());
  }

  #[test]
  fn drc20_mint_enforces_limit_and_supply() {
    let db = test_db();
    let token_tree = db.open_tree("drc20_token_info").unwrap();
    let balance_tree = db.open_tree("drc20_balance").unwrap();
    let transferable_tree = db.open_tree("drc20_transferable_by_id").unwrap();

    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc0",
      Drc20Action::Deploy {
        tick: "ABCD".to_string(),
        max_supply: "100".to_string(),
        mint_limit: Some("60".to_string()),
        decimals: Some("0".to_string()),
      },
    )
    .unwrap();

    // over per-mint limit -> ignored
    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc1",
      Drc20Action::Mint {
        tick: "ABCD".to_string(),
        amount: "61".to_string(),
      },
    )
    .unwrap();
    assert!(balance_tree.scan_prefix("B|DADDR1|ABCD".as_bytes()).unwrap().is_empty());

    // mint 60 + mint 60 => second should cap to remaining 40
    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc2",
      Drc20Action::Mint {
        tick: "ABCD".to_string(),
        amount: "60".to_string(),
      },
    )
    .unwrap();
    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc3",
      Drc20Action::Mint {
        tick: "ABCD".to_string(),
        amount: "60".to_string(),
      },
    )
    .unwrap();

    let b = get_balance(&balance_tree, "DADDR1", "ABCD");
    assert_eq!(b.overall, 100);
    assert_eq!(b.transferable, 0);
  }

  #[test]
  fn drc20_transfer_lock_requires_available_balance() {
    let db = test_db();
    let token_tree = db.open_tree("drc20_token_info").unwrap();
    let balance_tree = db.open_tree("drc20_balance").unwrap();
    let transferable_tree = db.open_tree("drc20_transferable_by_id").unwrap();

    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc0",
      Drc20Action::Deploy {
        tick: "LOCK".to_string(),
        max_supply: "1000".to_string(),
        mint_limit: Some("1000".to_string()),
        decimals: Some("0".to_string()),
      },
    )
    .unwrap();

    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc1",
      Drc20Action::Mint {
        tick: "LOCK".to_string(),
        amount: "50".to_string(),
      },
    )
    .unwrap();

    // lock 40 ok
    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc_lock_ok",
      Drc20Action::TransferInscribe {
        tick: "LOCK".to_string(),
        amount: "40".to_string(),
      },
    )
    .unwrap();
    assert!(transferable_tree
      .get("insc_lock_ok".as_bytes())
      .unwrap()
      .is_some());

    // lock 20 should fail: available is only 10 now
    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc_lock_fail",
      Drc20Action::TransferInscribe {
        tick: "LOCK".to_string(),
        amount: "20".to_string(),
      },
    )
    .unwrap();
    assert!(transferable_tree
      .get("insc_lock_fail".as_bytes())
      .unwrap()
      .is_none());
  }

  #[test]
  fn drc20_transfer_to_empty_destination_redirects_to_sender() {
    let db = test_db();
    let token_tree = db.open_tree("drc20_token_info").unwrap();
    let balance_tree = db.open_tree("drc20_balance").unwrap();
    let transferable_tree = db.open_tree("drc20_transferable_by_id").unwrap();

    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc0",
      Drc20Action::Deploy {
        tick: "RDIR".to_string(),
        max_supply: "100".to_string(),
        mint_limit: Some("100".to_string()),
        decimals: Some("0".to_string()),
      },
    )
    .unwrap();

    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc1",
      Drc20Action::Mint {
        tick: "RDIR".to_string(),
        amount: "50".to_string(),
      },
    )
    .unwrap();

    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc_transfer",
      Drc20Action::TransferInscribe {
        tick: "RDIR".to_string(),
        amount: "20".to_string(),
      },
    )
    .unwrap();

    process_drc20_transfer_move(&balance_tree, &transferable_tree, "insc_transfer", "").unwrap();

    let b1 = get_balance(&balance_tree, "DADDR1", "RDIR");
    assert_eq!(b1.overall, 50);
    assert_eq!(b1.transferable, 0);
  }

  #[test]
  fn drc20_parser_rejects_invalid_and_short_payloads() {
    let short = br#"{"p":"drc-20"}"#;
    assert!(parse_drc20_action("application/json", short).is_none());

    let wrong_p = br#"{"p":"foo","op":"mint","tick":"DOGI","amt":"1"}"#;
    assert!(parse_drc20_action("application/json", wrong_p).is_none());

    let wrong_ct = br#"{"p":"drc-20","op":"mint","tick":"DOGI","amt":"1"}"#;
    assert!(parse_drc20_action("image/png", wrong_ct).is_none());

    let bad_json = br#"{"p":"drc-20","op":"mint","tick":"DOGI","amt":"1""#;
    assert!(parse_drc20_action("application/json", bad_json).is_none());
  }

  #[test]
  fn drc20_decimal_scale_is_enforced() {
    let db = test_db();
    let token_tree = db.open_tree("drc20_token_info").unwrap();
    let balance_tree = db.open_tree("drc20_balance").unwrap();
    let transferable_tree = db.open_tree("drc20_transferable_by_id").unwrap();

    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc0",
      Drc20Action::Deploy {
        tick: "DECI".to_string(),
        max_supply: "10.00".to_string(),
        mint_limit: Some("5.00".to_string()),
        decimals: Some("2".to_string()),
      },
    )
    .unwrap();

    // valid scale
    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc1",
      Drc20Action::Mint {
        tick: "DECI".to_string(),
        amount: "1.23".to_string(),
      },
    )
    .unwrap();

    // invalid scale (3 > 2) should be ignored
    apply_drc20_new_action(
      &token_tree,
      &balance_tree,
      &transferable_tree,
      "DADDR1",
      "insc2",
      Drc20Action::Mint {
        tick: "DECI".to_string(),
        amount: "1.234".to_string(),
      },
    )
    .unwrap();

    let b = get_balance(&balance_tree, "DADDR1", "DECI");
    assert_eq!(b.overall, 123);
    assert_eq!(b.transferable, 0);
  }

  #[test]
  fn inscription_parser_accepts_trailing_pushes_and_completes_multiscript() {
    let script0 = script_from_pushes(
      &[
        b"ord",
        &[2],
        b"image/png",
        &[1],
        b"abc",
        b"junk-signature-push",
      ],
      None
    );
    let script1 = script_from_pushes(
      &[
        &[0],
        b"def",
        b"junk-pubkey-push",
      ],
      None
    );

    match parse_inscription_outcome(&[script0, script1]) {
      InscriptionParseOutcome::Complete(content_type, body, delegate, _) => {
        assert_eq!(content_type, "image/png");
        assert_eq!(body, b"abcdef");
        assert!(delegate.is_none());
      }
      _ => panic!("expected complete inscription parse"),
    }
    // As ord-dogecoin: a script with an opcode that is not a push does not
    // decode, so it makes no inscription.
    let with_op = script_from_pushes(&[b"ord", &[1], b"text/plain", &[0], b"x"], Some(0x75));
    assert!(matches!(parse_inscription_outcome(&[with_op]), InscriptionParseOutcome::None));
  }

  /// A one-piece envelope whose body is a single push of `n` bytes, written
  /// with OP_PUSHDATA1 or OP_PUSHDATA2 as a wallet would.
  fn one_piece_with_body(n: usize) -> Vec<u8> {
    let mut s = script_from_pushes(&[b"ord", &[1], b"image/png", &[0]], None);
    if n <= 255 {
      s.extend_from_slice(&[0x4c, n as u8]);
    } else {
      s.push(0x4d);
      s.extend_from_slice(&(n as u16).to_le_bytes());
    }
    s.extend(std::iter::repeat_n(0xab, n));
    s.extend_from_slice(&push(b"signature"));
    s
  }

  #[test]
  fn pushes_are_read_as_ord_dogecoin_reads_them() {
    // Up to 255 bytes (OP_PUSHDATA1): an inscription, read the same either way.
    let ok = one_piece_with_body(240);
    assert!(matches!(parse_inscription_outcome(&[ok.clone()]), InscriptionParseOutcome::Complete(_, b, ..) if b.len() == 240));
    assert_eq!(decode_push_datas(&ok), decode_push_datas_lenient(&ok));
    // Over 255 (OP_PUSHDATA2): ord-dogecoin's length is (low byte << 8) + 0x4d,
    // past the end of the script, so the reveal makes no inscription; read
    // correctly it would (as 306- and 520-byte pushes on mainnet).
    for n in [306, 472, 520] {
      let s = one_piece_with_body(n);
      assert!(decode_push_datas(&s).is_none(), "{n}");
      assert!(matches!(parse_inscription_outcome(&[s.clone()]), InscriptionParseOutcome::None), "{n}");
      assert!(
        matches!(parse_inscription_outcome_with(&[s], decode_push_datas_lenient), InscriptionParseOutcome::Complete(_, b, ..) if b.len() == n),
        "{n}"
      );
    }
    // A 256-byte push: low byte 0, so ord-dogecoin reads 77 bytes and goes on
    // from the middle of the body, exactly as here.
    let mut s = vec![0x4d, 0x00, 0x01];
    s.extend(std::iter::repeat_n(0x01, 77));
    s.extend_from_slice(&[0x02, 0xaa, 0xbb]);
    let p = decode_push_datas(&s).unwrap();
    assert_eq!((p.len(), p[0].len(), p[1].as_slice()), (2, 77, &[0xaa, 0xbb][..]));
  }

  #[test]
  fn inscription_parser_accepts_empty_content_type_and_delegate() {
    // Real doginals envelope used by delegate-only inscriptions (e.g.
    // ff9ce158…i0 on doggy.market):
    //   "ord"  OP_1  (empty type)  OP_0  (empty body)  OP_11  <32-byte id>
    // npieces=1, content type empty, body empty, tag 11 = delegate.
    let mut delegate_bytes = [0u8; 32];
    // Internal (reversed) form of babc46e7…c07deb
    let display =
      hex::decode("babc46e7095a90c814d4c161b1d9d47f921c566ea93ad483d78741cc27c07deb").unwrap();
    for (i, b) in display.iter().rev().enumerate() {
      delegate_bytes[i] = *b;
    }

    let script = script_from_pushes(
      &[
        b"ord",
        &[1],
        &[], // empty content type
        &[0],
        &[], // empty body
        &[11],
        &delegate_bytes,
      ],
      None,
    );

    match parse_inscription_outcome(&[script]) {
      InscriptionParseOutcome::Complete(content_type, body, delegate, _) => {
        assert_eq!(content_type, "");
        assert!(body.is_empty());
        assert_eq!(
          delegate.as_deref(),
          Some("babc46e7095a90c814d4c161b1d9d47f921c566ea93ad483d78741cc27c07debi0")
        );
      }
      other => panic!("expected complete delegate inscription, got {other:?}"),
    }
  }

  #[test]
  fn inscription_parser_accepts_null_content_type_non_utf8() {
    // Non-UTF-8 content type must not drop the inscription; type becomes "".
    let script = script_from_pushes(
      &[
        b"ord",
        &[1],
        &[0xff, 0xfe], // invalid UTF-8
        &[0],
        b"hi",
      ],
      None,
    );
    match parse_inscription_outcome(&[script]) {
      InscriptionParseOutcome::Complete(content_type, body, delegate, _) => {
        assert_eq!(content_type, "");
        assert_eq!(body, b"hi");
        assert!(delegate.is_none());
      }
      other => panic!("expected complete, got {other:?}"),
    }
  }

  #[test]
  fn decode_inscription_id_field_roundtrip() {
    let display =
      hex::decode("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f").unwrap();
    let mut raw = [0u8; 32];
    for (i, b) in display.iter().rev().enumerate() {
      raw[i] = *b;
    }
    assert_eq!(
      decode_inscription_id_field(&raw).as_deref(),
      Some("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1fi0")
    );
    // With index 1 little-endian, trailing zeros omitted → single 0x01 byte.
    let mut with_index = raw.to_vec();
    with_index.push(1);
    assert_eq!(
      decode_inscription_id_field(&with_index).as_deref(),
      Some("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1fi1")
    );
  }

  /// The bug DogeFeed found (e.g. 46e658a6…i0, 176 pieces): an ordinary
  /// payment spending the chain's last transaction (its change output) came
  /// earlier in the block than the next piece, and used to throw the chain
  /// away. ord-dogecoin keeps it, and so must we.
  #[test]
  fn a_non_continuation_spend_leaves_the_chain_for_the_real_next_piece() {
    let db = test_db();
    let partial = db.open_tree("partial_inscription_chain").unwrap();
    let mut undo = UndoRecorder::default();
    let tx = |txid: &str, prev: &str, script: Vec<u8>| RpcTx {
      txid: txid.to_string(),
      vin: vec![RpcVin { txid: Some(prev.to_string()), vout: Some(1), script_sig: Some(RpcScriptSig { hex: hex::encode(script) }), coinbase: None }],
      vout: vec![],
    };
    let run = |t: &RpcTx, undo: &mut UndoRecorder| {
      process_inscription_candidate(t, decode_script_sig_bytes(t).as_deref(), &partial, undo).unwrap()
    };

    let a = tx("txa", "funding", script_from_pushes(&[b"ord", &[3], b"image/webp", &[2], b"aa"], None));
    assert!(run(&a, &mut undo).is_none());
    // A plain signature-and-key spend of txa's change: not a continuation.
    let pay = tx("txpay", "txa", script_from_pushes(&[b"signature-bytes-here", b"public-key-bytes"], None));
    assert!(run(&pay, &mut undo).is_none());
    assert!(partial.get("txa".as_bytes()).unwrap().is_some(), "the chain is still waiting for its next piece");
    // The real next piece, then the last.
    let b = tx("txb", "txa", script_from_pushes(&[&[1], b"bb"], None));
    assert!(run(&b, &mut undo).is_none());
    assert!(partial.get("txa".as_bytes()).unwrap().is_none() && partial.get("txb".as_bytes()).unwrap().is_some());
    let c = tx("txc", "txb", script_from_pushes(&[&[0], b"cc"], None));
    let done = run(&c, &mut undo).expect("complete");
    assert_eq!((done.inscription_txid.as_str(), done.content_type.as_str(), done.body.as_slice()), ("txa", "image/webp", &b"aabbcc"[..]));
    assert!(partial.get("txb".as_bytes()).unwrap().is_none());

    // A piece that does not follow the countdown also leaves the chain.
    let d = tx("txd", "funding2", script_from_pushes(&[b"ord", &[2], b"text/plain", &[1], b"d1"], None));
    assert!(run(&d, &mut undo).is_none());
    let wrong = tx("txw", "txd", script_from_pushes(&[&[5], b"zz"], None));
    assert!(run(&wrong, &mut undo).is_none());
    assert!(partial.get("txd".as_bytes()).unwrap().is_some());
  }

  #[test]
  fn process_inscription_candidate_stitches_chain_by_vin0_prev_txid() {
    let db = test_db();
    let partial = db.open_tree("partial_inscription_chain").unwrap();
    let mut undo = UndoRecorder::default();

    let script0 = script_from_pushes(
      &[
        b"ord",
        &[2],
        b"image/png",
        &[1],
        b"abc",
      ],
      None,
    );
    let tx0 = RpcTx {
      txid: "tx0".to_string(),
      vin: vec![RpcVin {
        txid: Some("prev".to_string()),
        vout: Some(0),
        script_sig: Some(RpcScriptSig {
          hex: hex::encode(script0),
        }),
        coinbase: None,
      }],
      vout: vec![],
    };

    let first =
      process_inscription_candidate(&tx0, decode_script_sig_bytes(&tx0).as_deref(), &partial, &mut undo)
        .unwrap();
    assert!(first.is_none());
    assert!(partial.get("tx0".as_bytes()).unwrap().is_some());

    let script1 = script_from_pushes(
      &[
        &[0],
        b"def",
      ],
      None,
    );
    let tx1 = RpcTx {
      txid: "tx1".to_string(),
      vin: vec![RpcVin {
        txid: Some("tx0".to_string()),
        vout: Some(0),
        script_sig: Some(RpcScriptSig {
          hex: hex::encode(script1),
        }),
        coinbase: None,
      }],
      vout: vec![],
    };

    let second =
      process_inscription_candidate(&tx1, decode_script_sig_bytes(&tx1).as_deref(), &partial, &mut undo)
        .unwrap();
    let parsed = second.expect("expected completed inscription");
    assert_eq!(parsed.inscription_txid, "tx0");
    assert_eq!(parsed.content_type, "image/png");
    assert_eq!(parsed.body, b"abcdef");
    assert!(partial.get("tx0".as_bytes()).unwrap().is_none());
  }

  #[test]
  fn spendable_utxos_excludes_inscription_outpoints() {
    let uniq = format!(
      "dogeord-test-{}",
      std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos()
    );
    let dir = std::env::temp_dir().join(uniq);
    std::fs::create_dir_all(&dir).unwrap();
    let db_path = dir.join(dogeord_core::DB_DIR);
    let db = store::Db::open(db_path.to_str().unwrap(), 64).unwrap();
    let outpoints = db.open_tree("outpoints_by_address").unwrap();
    let insc_by_outpoint = db.open_tree("inscriptions_by_outpoint").unwrap();
    let dune_by_outpoint = db.open_tree("dune_balances_by_outpoint").unwrap();

    outpoints
      .insert("DADDR|txa:0".as_bytes(), encode_u64(1000).to_vec())
      .unwrap();
    outpoints
      .insert("DADDR|txb:1".as_bytes(), encode_u64(2000).to_vec())
      .unwrap();
    outpoints
      .insert("DADDR|txc:2".as_bytes(), encode_u64(3000).to_vec())
      .unwrap();
    // New schema: one key per outpoint holding the list of (offset, id).
    // Previously this was one key per inscription, read back with a prefix
    // scan; that scan cost 40.6 us per transaction input on the live index.
    insc_by_outpoint
      .insert(
        "txb:1".as_bytes(),
        bincode::serialize(&vec![(0u64, "insc1".to_string())]).unwrap(),
      )
      .unwrap();
    dune_by_outpoint
      .insert("txc:2|DOGECOIN:TEST".as_bytes(), encode_u128(55).to_vec())
      .unwrap();

    // The store handle is process-wide (open_db), so the holder and dune
    // readers are exercised against this same seeded index rather than in
    // tests of their own, which would silently read whichever opened first.
    let balances = db.open_tree("drc20_balance").unwrap();
    for (key, tick, overall, transferable) in [
      ("B|DADDR|ABCD", "ABCD", 500u128, 100u128),
      ("B|DOTHER|ABCD", "ABCD", 900, 0),
      ("B|DZERO|ABCD", "ABCD", 0, 0),
      ("B|DADDR|WXYZ", "WXYZ", 7, 0),
    ] {
      let bal = Drc20Balance { tick: tick.to_string(), overall, transferable };
      balances.insert(key.as_bytes(), bincode::serialize(&bal).unwrap()).unwrap();
    }
    let utxos = db.open_tree("utxo_by_outpoint").unwrap();
    for (outpoint, address) in [("txc:2", "DADDR"), ("txd:0", "DOTHER")] {
      let rec = UtxoRecord { satoshis: 1000, address: address.to_string() };
      utxos.insert(outpoint.as_bytes(), bincode::serialize(&rec).unwrap()).unwrap();
    }
    dune_by_outpoint
      .insert("txd:0|DOGECOIN:TEST".as_bytes(), encode_u128(45).to_vec())
      .unwrap();
    let meta = DuneMeta { id: "DOGECOIN:TEST".into(), name: "TEST•DUNE".into(), symbol: "T".into(), divisibility: 0 };
    db.open_tree("dune_meta_by_id").unwrap()
      .insert(b"DOGECOIN:TEST", bincode::serialize(&meta).unwrap()).unwrap();
    let entry = DuneEntryLite {
      id: "DOGECOIN:TEST".into(),
      etched_height: 100,
      premine: 0,
      supply: 100,
      burned: 0,
      mints: 2,
      terms: Some(DuneTerms { cap: Some(10), limit: Some(50), height_start: None, height_end: Some(500), offset_start: Some(5), offset_end: None }),
    };
    db.open_tree("dune_entry_by_id").unwrap()
      .insert(b"DOGECOIN:TEST", bincode::serialize(&entry).unwrap()).unwrap();
    drop(balances);
    drop(utxos);

    // Holder rows, as the live index keeps them, built from these balances.
    dunes::build_holders(&db).unwrap();
    db.flush().unwrap();
    drop(insc_by_outpoint);
    drop(dune_by_outpoint);
    drop(outpoints);
    drop(db);

    let cfg = Config {
      rpc_url: String::new(),
      rpc_user: String::new(),
      rpc_password: String::new(),
      rpc_concurrency: 1,
      bind_addr: String::new(),
      data_dir: dir.to_string_lossy().to_string(),
      first_inscription_height: 0,
      first_dune_height: 0,
      stop_height: None,
      content_store: "full".to_string(),
      flush_interval: 1,
    };

    // The launch-time race: the first opens of the shared store happen
    // concurrently (the indexer and the deploy backfill both open at start),
    // and every one of them must get the one handle, not a lock error.
    let db_file = cfg.db_path();
    let openers: Vec<_> = (0..8).map(|_| { let p = db_file.clone(); std::thread::spawn(move || open_db(&p).map(|_| ())) }).collect();
    for o in openers {
      o.join().unwrap().expect("every concurrent first open succeeds");
    }

    let mut rows = list_spendable_utxos_for_address(&cfg, "DADDR").unwrap();
    rows.sort_by(|a, b| a.0.cmp(&b.0));
    assert_eq!(rows, vec![("txa:0".to_string(), 1000)]);

    // Holders: largest first, zero balances skipped, other ticks ignored.
    let h = drc20_holders(&cfg, "ABCD", 500).unwrap();
    assert_eq!(h.holders, 2);
    assert_eq!(h.held, "1400");
    let order: Vec<(&str, &str, &str)> =
      h.top.iter().map(|r| (r.address.as_str(), r.total.as_str(), r.transferable.as_str())).collect();
    assert_eq!(order, vec![("DOTHER", "900", "0"), ("DADDR", "500", "100")]);
    assert_eq!(drc20_holders(&cfg, "ABCD", 1).unwrap().top.len(), 1, "keep bounds the list");
    assert_eq!(drc20_holders(&cfg, "WXYZ", 500).unwrap().holders, 1);
    assert_eq!(drc20_holders(&cfg, "NONE", 500).unwrap().holders, 0);

    // Dune detail: owners resolved through their outputs, largest first.
    let d = get_dune_detail(&cfg, "DOGECOIN:TEST", 0, 500).unwrap().expect("dune exists");
    assert_eq!(d.holder_count, 2);
    assert_eq!(get_dune_detail(&cfg, "DOGECOIN:TEST", 1, 1).unwrap().unwrap().holders[0].address, "DOTHER");
    assert_eq!(resolve_dune_id(&cfg, "test").unwrap().as_deref(), Some("DOGECOIN:TEST"));
    assert_eq!(dune_holder_counts(&cfg).unwrap().get("DOGECOIN:TEST"), Some(&2));
    let held = list_dune_holdings(&cfg, "DADDR").unwrap();
    assert_eq!((held.len(), held[0].balance.as_str()), (1, "55"));
    assert_eq!(d.summary.name, "TEST•DUNE");
    assert_eq!(d.summary.cap.as_deref(), Some("10"));
    assert_eq!((d.height_end, d.offset_start), (Some(500), Some(5)));
    assert_eq!(d.circulating, "100");
    let holders: Vec<(&str, &str)> = d.holders.iter().map(|x| (x.address.as_str(), x.balance.as_str())).collect();
    assert_eq!(holders, vec![("DADDR", "55"), ("DOTHER", "45")]);
    assert!(get_dune_detail(&cfg, "DOGECOIN:MISSING", 0, 500).unwrap().is_none());
  }

  #[test]
  fn deploy_validation_matches_the_indexing_rules() {
    assert_eq!(validate_drc20_deploy("1000", Some("100"), Some("0")), Some((1000, 100, 0)));
    // Decimals default to 18, the limit to the supply.
    let e18 = 10u128.pow(18);
    assert_eq!(validate_drc20_deploy("5", None, None), Some((5 * e18, 5 * e18, 18)));
    assert_eq!(validate_drc20_deploy("1000", Some("100"), Some("19")), None, "over 18 decimals");
    assert_eq!(validate_drc20_deploy("0", None, Some("0")), None, "zero supply");
    assert_eq!(validate_drc20_deploy("10", Some("0"), Some("0")), None, "zero limit");
    assert_eq!(validate_drc20_deploy("ten", None, Some("0")), None, "not a number");
    // Max and lim are capped at u64::MAX whole tokens, as in ord-dogecoin.
    let max = u128::from(u64::MAX);
    assert_eq!(validate_drc20_deploy("18446744073709551615", None, None), Some((max * e18, max * e18, 18)));
    assert_eq!(validate_drc20_deploy("18446744073709551616", Some("1"), None), None, "max over the cap");
    assert_eq!(validate_drc20_deploy("69696969696969696969", Some("696969696969"), None), None, "BOOB's first deploy");
    assert_eq!(validate_drc20_deploy("100", Some("18446744073709551616"), Some("0")), None, "lim over the cap");
    assert_eq!(validate_drc20_deploy("18446744073709551615.5", Some("1"), Some("1")), None, "a fraction over the cap");
  }

  #[test]
  fn ticks_match_without_regard_to_case() {
    assert_eq!(canonical_tick("boob").unwrap(), "BOOB");
    assert_eq!(canonical_tick("PS2!").unwrap(), "PS2!");
    // Unicode letters fold too: φOG and ΦOG are one tick.
    assert_eq!(canonical_tick("φOG").unwrap(), canonical_tick("ΦOG").unwrap());
    assert_eq!(canonical_tick("ΦOG").unwrap(), "φOG");
    // v4: 1 to 6 bytes.
    assert_eq!(canonical_tick("boobs").unwrap(), "BOOBS");
    assert!(canonical_tick("boobies").is_err());
  }

  #[test]
  fn an_invalid_first_deploy_leaves_the_tick_free() {
    let db = test_db();
    let token_tree = db.open_tree("drc20_token_info").unwrap();
    let balance_tree = db.open_tree("drc20_balance").unwrap();
    let transferable_tree = db.open_tree("drc20_transferable_by_id").unwrap();
    let deploy = |id: &str, max: &str, lim: &str| {
      let action = Drc20Action::Deploy {
        tick: "boob".to_string(),
        max_supply: max.to_string(),
        mint_limit: Some(lim.to_string()),
        decimals: None,
      };
      apply_drc20_new_action_with_undo(&token_tree, &balance_tree, &transferable_tree, "DADDR1", id, action, EXTENDED_TICK_ACTIVATION_HEIGHT, None).unwrap()
    };
    assert!(deploy("first", "69696969696969696969", "696969696969").is_none(), "over the cap");
    assert!(deploy("second", "21000000", "1000").is_some(), "the first valid deploy wins");
    let info: Drc20TokenInfo = bincode::deserialize(token_tree.get(token_key("BOOB").as_bytes()).unwrap().unwrap().as_ref()).unwrap();
    assert_eq!(info.supply, 21_000_000 * 10u128.pow(18));
    assert_eq!(info.limit_per_mint, 1000 * 10u128.pow(18));
  }

  #[test]
  fn drc20_actions_report_exactly_what_was_accepted() {
    let db = test_db();
    let token_tree = db.open_tree("drc20_token_info").unwrap();
    let balance_tree = db.open_tree("drc20_balance").unwrap();
    let transferable_tree = db.open_tree("drc20_transferable_by_id").unwrap();
    let act = |addr: &str, id: &str, action: Drc20Action| {
      apply_drc20_new_action_with_undo(&token_tree, &balance_tree, &transferable_tree, addr, id, action, EXTENDED_TICK_ACTIVATION_HEIGHT, None).unwrap()
    };
    let deploy = |tick: &str| Drc20Action::Deploy {
      tick: tick.to_string(),
      max_supply: "1000".into(),
      mint_limit: Some("100".into()),
      decimals: Some("0".into()),
    };

    assert_eq!(act("DA", "d0", deploy("wxyz")), Some(Drc20Applied::Deploy { tick: "WXYZ".into(), supply: 1000 }));
    assert_eq!(act("DA", "d1", deploy("WXYZ")), None, "a second deploy is not reported");
    assert_eq!(
      act("DA", "m0", Drc20Action::Mint { tick: "WXYZ".into(), amount: "100".into() }),
      Some(Drc20Applied::Mint { tick: "WXYZ".into(), amount: 100 })
    );
    assert_eq!(act("DA", "m1", Drc20Action::Mint { tick: "WXYZ".into(), amount: "101".into() }), None, "over the limit");
    assert_eq!(
      act("DA", "t0", Drc20Action::TransferInscribe { tick: "WXYZ".into(), amount: "40".into() }),
      Some(Drc20Applied::Inscribe { tick: "WXYZ".into(), amount: 40 })
    );
    assert_eq!(act("", "m2", Drc20Action::Mint { tick: "WXYZ".into(), amount: "1".into() }), None, "no owner");

    let moved = process_drc20_transfer_move_with_undo(&balance_tree, &transferable_tree, "t0", "DB", None).unwrap();
    assert_eq!(moved, Some(Drc20Moved { tick: "WXYZ".into(), amount: 40, from: "DA".into(), to: "DB".into() }));
    assert_eq!(process_drc20_transfer_move_with_undo(&balance_tree, &transferable_tree, "t0", "DB", None).unwrap(), None, "a lock moves once");
  }

  #[test]
  fn activity_keys_sort_newest_first_and_stay_in_scope() {
    let newer = activity_key(&drc20_scope("ABCD"), 200, 0, "x");
    let older = activity_key(&drc20_scope("ABCD"), 100, 0, "x");
    let later_in_block = activity_key(&drc20_scope("ABCD"), 200, 5, "x");
    assert!(newer < older, "higher block first");
    assert!(later_in_block < newer, "later in the block first");
    assert!(newer.starts_with("T|ABCD|"));
    assert!(!activity_key(&drc20_scope("ABCE"), 200, 0, "x").starts_with("T|ABCD|"));
    assert!(activity_key(&dune_scope("DOGECOIN:B"), 1, 0, "mint").starts_with("D|DOGECOIN:B|"));
  }
}

#[cfg(test)]
mod chain_file_tests {
  use super::*;

  /// Parses a reveal chain written by scratchpad/chain.mjs (input-0 scripts,
  /// hex, one per line). Skipped by default: CHAIN_FILE=<path> cargo test
  /// -p dogeord-indexer chain_file -- --ignored --nocapture
  #[test]
  #[ignore]
  fn chain_file_parses() {
    let path = std::env::var("CHAIN_FILE").expect("CHAIN_FILE");
    let text = std::fs::read_to_string(path).unwrap();
    let scripts: Vec<Vec<u8>> = text.lines().filter(|l| !l.trim().is_empty()).map(|l| hex::decode(l.trim()).unwrap()).collect();
    // As the indexer sees it: the chain grows one transaction at a time, and a
    // spend that does not continue it is passed over.
    let mut chain: Vec<Vec<u8>> = Vec::new();
    let mut skipped = 0;
    for (n, s) in scripts.iter().enumerate() {
      chain.push(s.clone());
      match parse_inscription_outcome(&chain) {
        InscriptionParseOutcome::Complete(ct, body, ..) => {
          println!("complete after {} of {} scripts ({skipped} passed over): {ct}, {} bytes", n + 1, scripts.len(), body.len());
          return;
        }
        InscriptionParseOutcome::None if n == 0 => panic!("the first script is not an envelope"),
        InscriptionParseOutcome::None => {
          chain.pop();
          skipped += 1;
        }
        InscriptionParseOutcome::Partial => {}
      }
    }
    panic!("still partial after all {} scripts", scripts.len());
  }
}

/// The ord fields modern ord reads after a Doginal's body (parents, metadata,
/// metaprotocol, content encoding, properties) and ord-dogecoin's coinbase
/// pass, end to end through `index_block`.
#[cfg(test)]
mod modern_ord_tests {
  use super::*;

  fn push(out: &mut Vec<u8>, data: &[u8]) {
    assert!(data.len() <= 75);
    out.push(data.len() as u8);
    out.extend_from_slice(data);
  }

  fn script(pushes: &[&[u8]]) -> Vec<u8> {
    let mut s = Vec::new();
    for p in pushes {
      push(&mut s, p);
    }
    s
  }

  /// A 64-hex txid of one repeated byte (its internal byte order is the same).
  fn txid(n: u8) -> String {
    format!("{n:02x}").repeat(32)
  }

  /// An inscription id as an envelope field: the txid's internal bytes, then
  /// the index little-endian with its trailing zeroes left off.
  fn id_field(n: u8, index: u8) -> Vec<u8> {
    let mut v = vec![n; 32];
    if index > 0 {
      v.push(index);
    }
    v
  }

  fn one_piece(content_type: &[u8], body: &[u8], tags: &[(u8, &[u8])]) -> Vec<u8> {
    let mut s = script(&[b"ord", &[1], content_type, &[0], body]);
    for (tag, value) in tags {
      push(&mut s, &[*tag]);
      push(&mut s, value);
    }
    s
  }

  fn spend(prev: &str, vout: u32, script_sig: Option<Vec<u8>>) -> RpcVin {
    RpcVin {
      txid: Some(prev.to_string()),
      vout: Some(vout),
      script_sig: script_sig.map(|s| RpcScriptSig { hex: hex::encode(s) }),
      coinbase: None,
    }
  }

  fn coinbase_in(script: Vec<u8>) -> RpcVin {
    RpcVin { coinbase: Some(hex::encode(script)), ..Default::default() }
  }

  fn out(n: u32, doge: f64, address: &str) -> RpcVout {
    RpcVout {
      value: doge,
      n,
      script_pub_key: RpcScriptPubKey {
        asm: None,
        hex: None,
        addresses: (!address.is_empty()).then(|| vec![address.to_string()]),
      },
    }
  }

  fn tx(n: u8, vin: Vec<RpcVin>, vout: Vec<RpcVout>) -> RpcTx {
    RpcTx { txid: txid(n), vin, vout }
  }

  #[test]
  fn trailing_tags_are_read_as_modern_ord_reads_them() {
    let parent_a = id_field(0x0a, 0);
    let parent_b = id_field(0x0b, 3);
    let delegate = id_field(0x0d, 0);
    let s = one_piece(
      b"text/plain",
      b"hi",
      &[
        (TAG_PARENT, &parent_a),
        (TAG_METADATA, b"meta-"),
        (99, b"an unknown tag is skipped"),
        (TAG_PARENT, &parent_b),
        (TAG_PARENT, b"too short to be an id"),
        (TAG_METAPROTOCOL, b"collection"),
        (TAG_METAPROTOCOL, b"ignored: the first one wins"),
        (TAG_DELEGATE, &delegate),
        (TAG_CONTENT_ENCODING, b"br"),
        (TAG_METADATA, b"data"),
        (TAG_PROPERTIES, b"gal"),
        (TAG_PROPERTIES, b"lery"),
        (TAG_PROPERTY_ENCODING, b"br"),
      ],
    );
    let InscriptionParseOutcome::Complete(ct, body, d, tags) = parse_inscription_outcome(&[s]) else {
      panic!("expected a complete inscription");
    };
    assert_eq!((ct.as_str(), body.as_slice()), ("text/plain", &b"hi"[..]), "tags never change type or body");
    assert_eq!(d, Some(format!("{}i0", txid(0x0d))));
    assert_eq!(tags.parents, vec![format!("{}i0", txid(0x0a)), format!("{}i3", txid(0x0b))]);
    assert_eq!(tags.metadata.as_deref(), Some(&b"meta-data"[..]), "metadata is chunked");
    assert_eq!(tags.metaprotocol.as_deref(), Some(&b"collection"[..]));
    assert_eq!(tags.content_encoding.as_deref(), Some(&b"br"[..]));
    assert_eq!(tags.properties.as_deref(), Some(&b"gallery"[..]), "properties are chunked");
    assert_eq!(tags.property_encoding.as_deref(), Some(&b"br"[..]));

    // Reading stops at the first push that is not a 1-byte key.
    let mut s = one_piece(b"text/plain", b"hi", &[(TAG_METAPROTOCOL, b"first")]);
    push(&mut s, b"not a key");
    push(&mut s, b"x");
    push(&mut s, &[TAG_CONTENT_ENCODING]);
    push(&mut s, b"gzip");
    let InscriptionParseOutcome::Complete(_, _, _, tags) = parse_inscription_outcome(&[s]) else { panic!() };
    assert_eq!(tags.metaprotocol.as_deref(), Some(&b"first"[..]));
    assert!(tags.content_encoding.is_none());

    // An envelope without tags has none, and the public parse is unchanged.
    let s = one_piece(b"text/plain", b"hi", &[]);
    assert_eq!(parse_reveal_tags(&[s.clone()]), Some(EnvelopeTags::default()));
    assert_eq!(
      parse_reveal_scripts(&[s]),
      RevealParse::Complete { content_type: "text/plain".into(), body: b"hi".to_vec(), delegate: None }
    );
  }

  #[test]
  fn parents_count_only_when_the_reveal_spends_them() {
    let spent = vec![CarriedInscription { id: "pi0".into(), absolute_offset: 5, content_type: String::new(), delegate: None }];
    let tags = EnvelopeTags {
      parents: vec!["pi0".into(), "qi0".into(), "pi0".into(), "childi0".into()],
      ..Default::default()
    };
    let f = inscription_fields_of(&tags, "childi0", &spent);
    assert_eq!(f.parents, vec!["pi0".to_string()]);
    assert_eq!(f.unproven_parents, vec!["qi0".to_string()], "named but not spent; never itself");
    assert!(inscription_fields_of(&EnvelopeTags::default(), "childi0", &spent).is_empty());
  }

  struct Trees {
    db: store::Db,
    names: Vec<&'static str>,
  }

  impl Trees {
    fn new() -> Self {
      let names = vec![
        "utxo_by_outpoint",
        "outpoints_by_address",
        "inscriptions_by_id",
        "inscriptions_by_outpoint",
        "inscriptions_by_address",
        "inscription_content",
        "partial_inscription_chain",
        "drc20_token_info",
        "drc20_balance",
        "drc20_transferable_by_id",
        "dune_meta_by_id",
        "dune_entry_by_id",
        "dune_balances_by_outpoint",
        "dogemap_by_number",
        "dogemap_by_inscription",
        "dogemap_by_address",
        "drc20_deploy",
        "token_activity",
        "inscription_seq",
        "inscription_fields",
        "inscription_children",
      ];
      Trees { db: store::Db::temporary().expect("temp db"), names }
    }

    fn t(&self, name: &str) -> store::Tree {
      self.db.open_tree(name).unwrap()
    }

    fn index(&self, config: &Config, height: u64, txs: &[RpcTx]) {
      let t: Vec<store::Tree> = self.names.iter().map(|n| self.t(n)).collect();
      let mut undo = UndoRecorder::default();
      index_block(
        config, txs, &t[0], &t[1], &t[2], &t[3], &t[4], &t[5], &t[6], &t[7], &t[8], &t[9], &t[10], &t[11], &t[12], &t[13],
        &t[14], &t[15], &t[16], &t[17], &t[18], &t[19], &t[20], height, 1_000 + height, &mut undo,
      )
      .unwrap();
      self.t("undo_by_height").insert(encode_u64(height), bincode::serialize(&undo.into_ops()).unwrap()).unwrap();
      self.t("blocks").insert(encode_u64(height), b"hash").unwrap();
      self.t("meta").insert(b"indexed_height", encode_u64(height).to_vec()).unwrap();
    }

    fn record(&self, id: &str) -> Option<InscriptionRecord> {
      self.t("inscriptions_by_id").get(id.as_bytes()).unwrap().map(|r| decode_inscription_record(r.as_ref()).unwrap())
    }

    fn fields(&self, id: &str) -> Option<InscriptionFields> {
      self.t("inscription_fields").get(id.as_bytes()).unwrap().map(|r| bincode::deserialize(r.as_ref()).unwrap())
    }

    fn numbered(&self) -> Vec<String> {
      let numbers = self.t("inscription_number");
      (0u64..)
        .map_while(|n| numbers.get(n.to_be_bytes()).unwrap().map(|v| String::from_utf8_lossy(v.as_ref()).into_owned()))
        .collect()
    }

    fn children(&self, parent: &str) -> Vec<String> {
      let mut out = Vec::new();
      self.t("inscription_children").for_each_prefix(format!("{parent}|"), |_, v| {
        out.push(String::from_utf8_lossy(v).into_owned());
        Ok(true)
      }).unwrap();
      out
    }
  }

  fn config() -> Config {
    Config {
      rpc_url: String::new(),
      rpc_user: String::new(),
      rpc_password: String::new(),
      rpc_concurrency: 1,
      bind_addr: String::new(),
      data_dir: String::new(),
      first_inscription_height: 0,
      first_dune_height: u64::MAX,
      stop_height: None,
      content_store: "full".into(),
      flush_interval: 1,
    }
  }

  #[test]
  fn provenance_coinbase_pass_and_fee_reveals_through_index_block() {
    let trees = Trees::new();
    let config = config();
    let id = |n: u8| format!("{}i0", txid(n));

    // Block 100: a funding transaction with five outputs of 1 DOGE, and the
    // parent revealed on one of them. The coinbase is an ordinary one.
    let block_100 = vec![
      tx(0x01, vec![coinbase_in(script(&[&[100, 0, 0]]))], vec![out(0, 10_000.0, "DMinerA")]),
      tx(0xf0, vec![spend(&txid(0xee), 0, None)], (0..5).map(|n| out(n, 1.0, "DFund")).collect()),
      tx(0xa0, vec![spend(&txid(0xf0), 0, Some(one_piece(b"image/png", b"parent", &[])))], vec![out(0, 0.01, "DParent")]),
    ];
    trees.index(&config, 100, &block_100);
    assert_eq!(trees.record(&id(0xa0)).unwrap().address, "DParent");

    // Block 101.
    let child_script = one_piece(
      b"text/plain",
      b"child",
      &[
        (TAG_PARENT, &id_field(0xa0, 0)),
        (TAG_PARENT, &id_field(0xb0, 0)), // named, not spent: unproven
        (TAG_METAPROTOCOL, b"collection"),
        (TAG_METADATA, b"\xa1\x61\x61\x01"),
      ],
    );
    let block_101 = vec![
      // The coinbase reveals: its script is an envelope. Its first output is
      // worth nothing, so the inscription lands on the second.
      tx(
        0x02,
        vec![coinbase_in(one_piece(b"text/plain", b"coinbase", &[(TAG_CONTENT_ENCODING, b"gzip")]))],
        vec![out(0, 0.0, ""), out(1, 10_000.0, "DMinerB")],
      ),
      // The child: input 0 reveals, input 1 spends the parent.
      tx(
        0xc0,
        vec![spend(&txid(0xf0), 1, Some(child_script)), spend(&txid(0xa0), 0, None)],
        vec![out(0, 0.01, "DChild"), out(1, 0.99, "DChange"), out(2, 0.01, "DParent")],
      ),
      // Outputs worth nothing: the inscription's first sat goes to the fees.
      tx(0xd0, vec![spend(&txid(0xf0), 2, Some(one_piece(b"text/plain", b"fees", &[])))], vec![out(0, 0.0, "")]),
      // An ordinary reveal after it in the block. It delegates to the coinbase
      // reveal, so it is served that one's bytes and content encoding.
      tx(
        0xe0,
        vec![spend(&txid(0xf0), 3, Some(one_piece(b"", b"", &[(TAG_DELEGATE, &id_field(0x02, 0))])))],
        vec![out(0, 0.01, "DPlain")],
      ),
    ];
    trees.index(&config, 101, &block_101);

    // Provenance: the spent parent is a parent, the other a claim.
    let child = trees.fields(&id(0xc0)).expect("child fields");
    assert_eq!(child.parents, vec![id(0xa0)]);
    assert_eq!(child.unproven_parents, vec![id(0xb0)]);
    assert_eq!(child.metaprotocol.as_deref(), Some("collection"));
    assert_eq!(child.metadata.as_deref(), Some(&b"\xa1\x61\x61\x01"[..]));
    assert_eq!(trees.children(&id(0xa0)), vec![id(0xc0)]);
    assert!(trees.children(&id(0xb0)).is_empty());
    // The parent moved with the reveal (to the third output, offset 0).
    let parent = trees.record(&id(0xa0)).unwrap();
    assert_eq!((parent.txid.as_str(), parent.vout, parent.offset), (txid(0xc0).as_str(), 2, 0));
    assert_eq!(trees.record(&id(0xc0)).unwrap().address, "DChild");
    assert!(trees.fields(&id(0xd0)).is_none(), "nothing stored for an envelope without tags");

    // The coinbase reveal sits on the first coinbase output worth anything.
    let cb = trees.record(&id(0x02)).expect("coinbase inscription");
    assert_eq!((cb.vout, cb.offset, cb.address.as_str()), (1, 0, "DMinerB"));
    let on_output: Vec<(u64, String)> =
      bincode::deserialize(trees.t("inscriptions_by_outpoint").get(outpoint_key(&txid(0x02), 1)).unwrap().unwrap().as_ref()).unwrap();
    assert_eq!(on_output, vec![(0, id(0x02))]);
    assert_eq!(trees.fields(&id(0x02)).unwrap().content_encoding.as_deref(), Some("gzip"));
    // The delegating reveal is served the coinbase reveal's bytes, so its
    // Content-Encoding is that one's too.
    let (served_id, served) =
      served_content_in(&trees.t("inscription_content"), &trees.t("inscriptions_by_id"), &id(0xe0)).unwrap().unwrap();
    assert_eq!((served_id.as_str(), served.body.as_slice()), (id(0x02).as_str(), &b"coinbase"[..]));
    // The fee-stream reveal is lost, as before.
    assert_eq!(trees.record(&id(0xd0)).unwrap().vout, u32::MAX);

    // Numbers, ord-dogecoin's order: the block's ordinary reveals in
    // transaction order, then the coinbase pass (the coinbase's own reveal,
    // then reveals whose first sat went to fees).
    insc_index::number_all_for_test(&trees.db, 101).unwrap();
    assert_eq!(trees.numbered(), vec![id(0xa0), id(0xc0), id(0xe0), id(0x02), id(0xd0)]);
    // Readers that map a position back to its transaction get the real index.
    let mut positions = Vec::new();
    trees.t("inscription_seq").for_each_prefix(101u64.to_be_bytes(), |k, _| {
      positions.push(insc_index::seq_tx_index(u32::from_be_bytes(k[8..12].try_into().unwrap())));
      Ok(true)
    }).unwrap();
    assert_eq!(positions, vec![1, 3, 0, 2]);

    // A reorg of block 101 takes all of it back.
    rollback_one_height(&trees.db, &trees.t("blocks"), &trees.t("meta"), &trees.t("undo_by_height"), 101).unwrap();
    for n in [0x02, 0xc0, 0xd0, 0xe0] {
      assert!(trees.record(&id(n)).is_none(), "{n:x}");
      assert!(trees.fields(&id(n)).is_none(), "{n:x}");
    }
    assert!(trees.children(&id(0xa0)).is_empty());
    let parent = trees.record(&id(0xa0)).unwrap();
    assert_eq!((parent.txid.as_str(), parent.vout), (txid(0xa0).as_str(), 0));
    assert!(trees.t("inscriptions_by_outpoint").get(outpoint_key(&txid(0x02), 1)).unwrap().is_none());
    assert_eq!(trees.numbered(), vec![id(0xa0)]);
  }

  #[test]
  fn a_coinbase_can_start_a_chain_that_a_spend_of_its_output_finishes() {
    let trees = Trees::new();
    let config = config();
    let first = script(&[b"ord", &[2], b"text/plain", &[1], b"from the "]);
    trees.index(&config, 200, &[tx(0x03, vec![coinbase_in(first)], vec![out(0, 10_000.0, "DMiner")])]);
    assert!(trees.record(&format!("{}i0", txid(0x03))).is_none(), "nothing exists while a piece is owed");
    assert!(trees.t("partial_inscription_chain").get(txid(0x03).as_bytes()).unwrap().is_some());

    let last = script(&[&[0], b"coinbase"]);
    trees.index(
      &config,
      440,
      &[
        tx(0x04, vec![coinbase_in(script(&[&[0xb8, 0x01]]))], vec![out(0, 10_000.0, "DMiner")]),
        tx(0x05, vec![spend(&txid(0x03), 0, Some(last))], vec![out(0, 0.01, "DOwner")]),
      ],
    );
    let id = format!("{}i0", txid(0x03));
    assert_eq!(trees.record(&id).unwrap().address, "DOwner");
    let content: InscriptionContentRecord =
      decode_inscription_content(trees.t("inscription_content").get(id.as_bytes()).unwrap().unwrap().as_ref()).unwrap();
    assert_eq!(content.body, b"from the coinbase");
    insc_index::number_all_for_test(&trees.db, 440).unwrap();
    assert_eq!(trees.numbered(), vec![id]);
  }

  #[test]
  fn an_ordinary_coinbase_makes_no_inscription() {
    let trees = Trees::new();
    // Block 6,582,895's BIP34 height push is `03 6f7264`, a push of `ord`.
    // Followed by miner bytes, as a coinbase is, it is no envelope.
    assert_eq!(&6_582_895u32.to_le_bytes()[..3], b"ord");
    let cb = script(&[b"ord", b"/mined by someone/"]);
    trees.index(&config(), 300, &[tx(0x06, vec![coinbase_in(cb)], vec![out(0, 10_000.0, "DMiner")])]);
    assert!(trees.t("inscription_seq").for_each_prefix(300u64.to_be_bytes(), |_, _| panic!("no row")).is_ok());
    assert!(trees.t("partial_inscription_chain").get(txid(0x06).as_bytes()).unwrap().is_none());
  }
}
