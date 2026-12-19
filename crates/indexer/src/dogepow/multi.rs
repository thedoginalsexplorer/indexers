//! Multi-token DogePoW rules (SPEC.md sections 9-15): DEPLOY, TOKEN_CLAIM, TOKEN_EDICT, SWAP, POOL_ADD,
//! POOL_REMOVE, mint-out auto-pools and per-token difficulty retargeting.
//! Kept line-for-line with github.com/thedoginalsexplorer/dogepow/reference/multi.py.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};

use super::core::*;

pub const SEC_DEPLOY: u8 = 4;
pub const SEC_TOKEN_CLAIM: u8 = 5;
pub const SEC_TOKEN_EDICT: u8 = 6;
pub const SEC_SWAP: u8 = 7;
pub const SEC_POOL_ADD: u8 = 8;
pub const SEC_POOL_REMOVE: u8 = 9;

pub const TOKEN_DOMAIN: &[u8] = b"dogepow-token";

/// Tiered WORK cost locked into a token's initial pool when deployed (SPEC section 10), in claim
/// rewards: 10 / 5 / 1 / 1/2 / 1/10 of REWARD_0 by ticker length (mainnet: 25,000 / 12,500 / 2,500 /
/// 1,250 / 250 WORK).
pub fn deploy_cost(ticker_len: usize, reward0: u64) -> u64 {
  let tenths: u128 = match ticker_len {
    1 => 100,
    2 => 50,
    3 => 10,
    4 => 5,
    _ => 1,
  };
  (reward0 as u128 * tenths / 10).min(u64::MAX as u128) as u64
}

/// Exact integer square root of a 128-bit unsigned integer (fits in u64 since sqrt(u128::MAX) == u64::MAX).
pub fn isqrt_u128(n: u128) -> u64 {
  if n == 0 {
    return 0;
  }
  let shift = (128 - n.leading_zeros()).div_ceil(2);
  let mut x = if shift >= 128 { u128::MAX } else { 1u128 << shift };
  loop {
    let y = (x + n / x) >> 1;
    if y >= x {
      return x as u64;
    }
    x = y;
  }
}

/// SPEC section 11.1: domain-separated preimage for a deployed token's PoW claim.
pub fn token_preimage(
  token_id: u32,
  net: Network,
  script_type: u8,
  hash160: &[u8; 20],
  en1: &[u8; 4],
  en2: &[u8; 4],
) -> Vec<u8> {
  let mut v = Vec::with_capacity(TOKEN_DOMAIN.len() + 4 + 35);
  v.extend_from_slice(TOKEN_DOMAIN);
  v.extend_from_slice(&token_id.to_le_bytes());
  v.extend_from_slice(&preimage(net, script_type, hash160, en1, en2));
  v
}

pub fn token_merkle_root(
  token_id: u32,
  net: Network,
  script_type: u8,
  hash160: &[u8; 20],
  en1: &[u8; 4],
  en2: &[u8; 4],
) -> [u8; 32] {
  sha256d(&token_preimage(token_id, net, script_type, hash160, en1, en2))
}

// ---------- parsing ----------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeployFields {
  pub ticker: Vec<u8>,
  pub divisibility: u8,
  pub per_claim: u64,
  pub max_claims: u64,
  pub start_difficulty: u64,
  pub halving_claims: u64,
  pub claim_work: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
  Claim(Claim),
  Edict { token: u64, out: u64, amount: u64 },
  Pointer(u64),
  Deploy(DeployFields),
  TokenClaim { token: u64, claim: Claim },
  Swap { token: u64, direction: u8, amount_in: u64, min_out: u64, out: u64 },
  PoolAdd { token: u64, work_in: u64, token_in: u64, min_lp: u64, out: u64 },
  PoolRemove { token: u64, lp_amount: u64, min_work: u64, min_token: u64, out: u64 },
}

fn is_extended_tag(kind: u8) -> bool {
  matches!(kind, SEC_DEPLOY | SEC_TOKEN_CLAIM | SEC_TOKEN_EDICT | SEC_SWAP | SEC_POOL_ADD | SEC_POOL_REMOVE)
}

/// Whether the message has a section 0x04-0x09 at a section boundary.
/// Legacy messages (0x01-0x03 only) keep using parse_message untouched.
pub fn has_extended(data: &[u8]) -> bool {
  let mut i = 0;
  while i < data.len() {
    let kind = data[i];
    i += 1;
    if is_extended_tag(kind) {
      return true;
    }
    match kind {
      SEC_CLAIM => i = i.saturating_add(25),
      SEC_EDICT => {
        let Ok((_, j)) = read_varint(data, i) else { return false };
        let Ok((_, j)) = read_varint(data, j) else { return false };
        i = j;
      }
      SEC_POINTER => {
        let Ok((_, j)) = read_varint(data, i) else { return false };
        i = j;
      }
      _ => return false,
    }
  }
  false
}

/// Parse sections of a multi-token message (0x01-0x09), in order, or return the malformed reason.
pub fn parse_multi(data: &[u8]) -> Result<Vec<Op>, String> {
  let mut i = 0;
  let mut ops = Vec::new();
  let mut n_claim = 0usize;
  let mut n_pointer = 0usize;

  let fixed = |i: &mut usize, n: usize| -> Result<&[u8], String> {
    if *i + n > data.len() {
      return Err("truncated section".into());
    }
    let slice = &data[*i..*i + n];
    *i += n;
    Ok(slice)
  };

  while i < data.len() {
    let kind = data[i];
    i += 1;
    match kind {
      SEC_CLAIM => {
        n_claim += 1;
        if n_claim > 1 {
          return Err("second CLAIM".into());
        }
        let b = fixed(&mut i, 25)?;
        ops.push(Op::Claim(decode_claim_25(b)));
      }
      SEC_EDICT => {
        let (out, j) = read_varint(data, i)?;
        let (amount, j) = read_varint(data, j)?;
        i = j;
        ops.push(Op::Edict { token: 0, out, amount });
      }
      SEC_POINTER => {
        n_pointer += 1;
        if n_pointer > 1 {
          return Err("second POINTER".into());
        }
        let (p, j) = read_varint(data, i)?;
        i = j;
        ops.push(Op::Pointer(p));
      }
      SEC_DEPLOY => {
        let n = fixed(&mut i, 1)?[0] as usize;
        if !(1..=12).contains(&n) {
          return Err("ticker length must be 1 to 12".into());
        }
        let tick = fixed(&mut i, n)?.to_vec();
        let div = fixed(&mut i, 1)?[0];
        let mut vals = [0u64; 5];
        for slot in &mut vals {
          let (v, j) = read_varint(data, i)?;
          *slot = v;
          i = j;
        }
        ops.push(Op::Deploy(DeployFields {
          ticker: tick,
          divisibility: div,
          per_claim: vals[0],
          max_claims: vals[1],
          start_difficulty: vals[2],
          halving_claims: vals[3],
          claim_work: vals[4],
        }));
      }
      SEC_TOKEN_CLAIM => {
        let (tid, j) = read_varint(data, i)?;
        i = j;
        let b = fixed(&mut i, 25)?;
        ops.push(Op::TokenClaim { token: tid, claim: decode_claim_25(b) });
      }
      SEC_TOKEN_EDICT => {
        let (tid, j) = read_varint(data, i)?;
        let (out, j) = read_varint(data, j)?;
        let (amount, j) = read_varint(data, j)?;
        i = j;
        ops.push(Op::Edict { token: tid, out, amount });
      }
      SEC_SWAP => {
        let (tid, j) = read_varint(data, i)?;
        i = j;
        let direction = fixed(&mut i, 1)?[0];
        if direction > 1 {
          return Err("SWAP direction must be 0 or 1".into());
        }
        let (amount_in, j) = read_varint(data, i)?;
        let (min_out, j) = read_varint(data, j)?;
        let (out, j) = read_varint(data, j)?;
        i = j;
        if amount_in == 0 {
          return Err("SWAP amount_in is 0".into());
        }
        ops.push(Op::Swap { token: tid, direction, amount_in, min_out, out });
      }
      SEC_POOL_ADD => {
        let (tid, j) = read_varint(data, i)?;
        let (work_in, j) = read_varint(data, j)?;
        let (token_in, j) = read_varint(data, j)?;
        let (min_lp, j) = read_varint(data, j)?;
        let (out, j) = read_varint(data, j)?;
        i = j;
        if work_in == 0 || token_in == 0 {
          return Err("POOL_ADD amounts must be above 0".into());
        }
        ops.push(Op::PoolAdd { token: tid, work_in, token_in, min_lp, out });
      }
      SEC_POOL_REMOVE => {
        let (tid, j) = read_varint(data, i)?;
        let (lp_amount, j) = read_varint(data, j)?;
        let (min_work, j) = read_varint(data, j)?;
        let (min_token, j) = read_varint(data, j)?;
        let (out, j) = read_varint(data, j)?;
        i = j;
        if lp_amount == 0 {
          return Err("POOL_REMOVE lp_amount is 0".into());
        }
        ops.push(Op::PoolRemove { token: tid, lp_amount, min_work, min_token, out });
      }
      k => return Err(format!("unknown section {k}")),
    }
  }
  Ok(ops)
}

fn decode_claim_25(b: &[u8]) -> Claim {
  let u = |a: usize| u32::from_le_bytes(b[a..a + 4].try_into().unwrap());
  Claim {
    out: b[0],
    version: u(1),
    anchor: u(5),
    time: u(9),
    en1: b[13..17].try_into().unwrap(),
    en2: b[17..21].try_into().unwrap(),
    nonce: u(21),
  }
}

fn out_refs(ops: &[Op]) -> impl Iterator<Item = u64> + '_ {
  ops.iter().filter_map(|op| match op {
    Op::Claim(c) => Some(c.out as u64),
    Op::Edict { out, .. } => Some(*out),
    Op::Pointer(p) => Some(*p),
    Op::Deploy(_) => None,
    Op::TokenClaim { claim, .. } => Some(claim.out as u64),
    Op::Swap { out, .. } | Op::PoolAdd { out, .. } | Op::PoolRemove { out, .. } => Some(*out),
  })
}

// ---------- state ----------

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TokenRecord {
  pub id: u64,
  pub ticker: String,
  pub divisibility: u8,
  pub per_claim: u64,
  pub max_claims: u64,
  pub start_difficulty: u64,
  pub halving_claims: u64,
  pub claim_work: u64,
  pub deploy_height: u64,
  pub deploy_txid: String,
  pub deploy_cost: u64,
  pub claims: u64,
  pub minted: u64,
  #[serde(default)]
  pub burned: u64,
  pub target_bits: Vec<u32>,
  pub epoch_claims: u64,
  pub pool_work: u64,
  pub pool_token: u64,
  pub lp_total: u64,
  pub locked_lp: u64,
  pub pool_open: bool,
  /// Tokens minted into the pool by claims (SPEC §11.4); 0 for records written before the field.
  #[serde(default)]
  pub pool_minted: u64,
}

impl TokenRecord {
  pub fn reward(&self) -> u64 {
    if self.halving_claims == 0 {
      return self.per_claim;
    }
    let k = self.claims / self.halving_claims;
    if k >= 64 { 0 } else { self.per_claim >> k }
  }

  pub fn to_reference_view(&self) -> Value {
    let minted_out = self.claims >= self.max_claims;
    let next_bits = self.target_bits.last().copied().unwrap_or(0);
    json!({
      "id": self.id,
      "ticker": self.ticker,
      "divisibility": self.divisibility,
      "per_claim": self.per_claim,
      "max_claims": self.max_claims,
      "max_supply": self.per_claim.saturating_mul(self.max_claims),
      "start_difficulty": self.start_difficulty,
      "halving_claims": self.halving_claims,
      "claim_work": self.claim_work,
      "deploy_height": self.deploy_height,
      "deploy_txid": self.deploy_txid,
      "deploy_cost": self.deploy_cost,
      "claims": self.claims,
      "minted": self.minted,
      "minted_out": minted_out,
      "reward": self.reward(),
      "next_bits": format!("{next_bits:08x}"),
      "pool": {
        "open": self.pool_open,
        "work": self.pool_work,
        "token": self.pool_token,
        "lp": self.lp_total,
        "locked_lp": self.locked_lp,
        "minted": self.pool_minted,
      }
    })
  }
}

/// Multi-token ledger extension over Ledger.
pub trait MultiLedger: Ledger {
  fn has_any_token_or_lp(&mut self, inputs: &[String]) -> bool;
  fn take_tokens(&mut self, outpoint: &str) -> Vec<(u64, u64)>;
  fn add_token(&mut self, tid: u64, outpoint: &str, amount: u64, address: &str);
  fn take_lp(&mut self, outpoint: &str) -> Vec<(u64, u64)>;
  fn add_lp(&mut self, tid: u64, outpoint: &str, amount: u64, address: &str);
  fn token_seen(&self, tid: u64, work_hash: &[u8; 32]) -> bool;
  fn mark_token_seen(&mut self, tid: u64, work_hash: [u8; 32]);
  fn get_token(&mut self, tid: u64) -> Option<TokenRecord>;
  fn get_token_by_ticker(&mut self, ticker: &str) -> Option<u64>;
  fn token_count(&mut self) -> u64;
  fn put_token(&mut self, tok: TokenRecord);
  fn all_token_ids(&mut self) -> Vec<u64>;
}

/// Pure in-memory multi-token ledger for unit tests and vector replay.
#[derive(Default, Debug, Clone)]
pub struct MemMultiLedger {
  pub work: MemLedger,
  pub tokens: BTreeMap<u64, TokenRecord>,
  pub by_ticker: HashMap<String, u64>,
  pub tok_bal: BTreeMap<u64, HashMap<String, u64>>,
  pub lp_bal: BTreeMap<u64, HashMap<String, u64>>,
  pub tok_seen: HashMap<u64, HashSet<[u8; 32]>>,
}

impl Ledger for MemMultiLedger {
  fn take(&mut self, op: &str) -> u64 {
    self.work.take(op)
  }
  fn add(&mut self, op: &str, amount: u64, address: &str) {
    self.work.add(op, amount, address)
  }
  fn seen(&self, h: &[u8; 32]) -> bool {
    self.work.seen(h)
  }
  fn mark_seen(&mut self, h: [u8; 32]) {
    self.work.mark_seen(h)
  }
}

impl MultiLedger for MemMultiLedger {
  fn has_any_token_or_lp(&mut self, inputs: &[String]) -> bool {
    inputs.iter().any(|op| {
      self.tok_bal.values().any(|b| b.contains_key(op))
        || self.lp_bal.values().any(|b| b.contains_key(op))
    })
  }
  fn take_tokens(&mut self, op: &str) -> Vec<(u64, u64)> {
    let mut out = Vec::new();
    for (&tid, b) in &mut self.tok_bal {
      if let Some(v) = b.remove(op)
        && v > 0
      {
        out.push((tid, v));
      }
    }
    out
  }
  fn add_token(&mut self, tid: u64, op: &str, amount: u64, _address: &str) {
    if amount > 0 {
      *self.tok_bal.entry(tid).or_default().entry(op.to_string()).or_default() += amount;
    }
  }
  fn take_lp(&mut self, op: &str) -> Vec<(u64, u64)> {
    let mut out = Vec::new();
    for (&tid, b) in &mut self.lp_bal {
      if let Some(v) = b.remove(op)
        && v > 0
      {
        out.push((tid, v));
      }
    }
    out
  }
  fn add_lp(&mut self, tid: u64, op: &str, amount: u64, _address: &str) {
    if amount > 0 {
      *self.lp_bal.entry(tid).or_default().entry(op.to_string()).or_default() += amount;
    }
  }
  fn token_seen(&self, tid: u64, h: &[u8; 32]) -> bool {
    self.tok_seen.get(&tid).is_some_and(|s| s.contains(h))
  }
  fn mark_token_seen(&mut self, tid: u64, h: [u8; 32]) {
    self.tok_seen.entry(tid).or_default().insert(h);
  }
  fn get_token(&mut self, tid: u64) -> Option<TokenRecord> {
    self.tokens.get(&tid).cloned()
  }
  fn get_token_by_ticker(&mut self, ticker: &str) -> Option<u64> {
    self.by_ticker.get(ticker).copied()
  }
  fn token_count(&mut self) -> u64 {
    self.tokens.len() as u64
  }
  fn put_token(&mut self, tok: TokenRecord) {
    self.by_ticker.insert(tok.ticker.clone(), tok.id);
    self.tokens.insert(tok.id, tok);
  }
  fn all_token_ids(&mut self) -> Vec<u64> {
    self.tokens.keys().copied().collect()
  }
}

// ---------- rules ----------

pub struct BlockState {
  pub work_claims: u64,
  pub token_claims: HashMap<u64, u64>,
}

impl BlockState {
  pub fn new() -> Self {
    BlockState { work_claims: 0, token_claims: HashMap::new() }
  }
}

impl Default for BlockState {
  fn default() -> Self {
    Self::new()
  }
}

impl<'p> Rules<'p> {
  pub fn tok_start_target(&self, start_difficulty: u64) -> U320 {
    rounded(&self.p.max_target.div_u64(start_difficulty).min(self.p.max_target))
  }

  pub fn tok_target_for_anchor(&self, tok: &TokenRecord, h: u64) -> Option<U320> {
    let e = self.epoch_of(h)? as usize;
    tok.target_bits.get(e).map(|b| bits_to_target(*b))
  }

  pub fn tok_claim_target(&self, tok: &TokenRecord, anchor: u64, height: u64) -> Option<U320> {
    Some(self.tok_target_for_anchor(tok, anchor)?.min(self.tok_target_for_anchor(tok, height)?))
  }

  fn check_token_claim(
    &self,
    ledger: &impl MultiLedger,
    tok: &TokenRecord,
    claim: &Claim,
    outputs: &[Vec<u8>],
    height: u64,
    anchor: &AnchorLookup,
  ) -> Result<[u8; 32], &'static str> {
    let Some((st, h160)) = payout_of(&outputs[claim.out as usize]) else {
      return Err("payout output is not P2PKH or P2SH");
    };
    let a = claim.anchor as u64;
    let min_anchor = self.p.launch.max(tok.deploy_height);
    if !(min_anchor <= a && a < height && height - a <= self.p.anchor_window) {
      return Err("anchor outside the window");
    }
    if !version_ok(claim.version) {
      return Err("version");
    }
    let Some((anchor_hash, anchor_time)) = anchor(a) else {
      return Err("anchor outside the window");
    };
    if !(anchor_time <= claim.time && claim.time as u64 <= anchor_time as u64 + TIME_WINDOW as u64) {
      return Err("time outside the window");
    }
    let Some(target) = self.tok_target_for_anchor(tok, a) else {
      return Err("anchor outside the window");
    };
    if self.tok_target_for_anchor(tok, height).is_none() {
      return Err("anchor outside the window");
    }
    let Ok(tid32) = u32::try_from(tok.id) else {
      return Err("no such token");
    };
    let root = token_merkle_root(tid32, self.p.network, st, &h160, &claim.en1, &claim.en2);
    let hdr = header(claim.version, &anchor_hash, &root, claim.time, target_to_bits(&target), claim.nonce);
    let h = sha256d(&hdr);
    let Some(need) = self.tok_claim_target(tok, a, height) else {
      return Err("anchor outside the window");
    };
    if !U320::from_le32(&h).le(&need) {
      return Err("work above target");
    }
    if ledger.token_seen(tok.id, &h) {
      return Err("solution already claimed");
    }
    Ok(h)
  }

  /// Apply one transaction (WORK-only or multi-token). Returns (event, touched_token_ids) if it
  /// touched WORK or any deployed token / LP share.
  pub fn apply_tx_any(
    &self,
    c: &mut Counters,
    ledger: &mut impl MultiLedger,
    tx: &Tx,
    height: u64,
    bs: &mut BlockState,
    anchor: &AnchorLookup,
  ) -> Option<(Value, Vec<u64>)> {
    if tx.coinbase {
      return None;
    }
    let found = find_message(&tx.outputs);
    let use_multi = found.is_some_and(|(_, body)| has_extended(body))
      || ledger.has_any_token_or_lp(&tx.inputs);
    if !use_multi {
      return self
        .apply_tx(c, ledger, tx, height, &mut bs.work_claims, anchor)
        .map(|ev| (ev, Vec::new()));
    }
    self.apply_tx_multi(c, ledger, tx, height, bs, found.map(|(_, b)| b), anchor)
  }

  #[allow(clippy::too_many_arguments)]
  fn apply_tx_multi(
    &self,
    c: &mut Counters,
    ledger: &mut impl MultiLedger,
    tx: &Tx,
    height: u64,
    bs: &mut BlockState,
    body: Option<&[u8]>,
    anchor: &AnchorLookup,
  ) -> Option<(Value, Vec<u64>)> {
    let outs = &tx.outputs;
    let n_out = outs.len();
    let first_plain = outs.iter().position(|s| !is_op_return(s));

    let mut held: BTreeMap<u64, u64> = BTreeMap::new();
    let mut held_lp: BTreeMap<u64, u64> = BTreeMap::new();
    let mut held_w: u64 = 0;
    for op in &tx.inputs {
      held_w += ledger.take(op);
      for (tid, amt) in ledger.take_tokens(op) {
        *held.entry(tid).or_default() += amt;
      }
      for (tid, amt) in ledger.take_lp(op) {
        *held_lp.entry(tid).or_default() += amt;
      }
    }
    held.insert(0, held_w);

    let mut ev = Map::new();
    ev.insert("height".into(), json!(height));
    ev.insert("txid".into(), json!(tx.txid));

    let ops: Option<Vec<Op>> = if let Some(b) = body {
      match parse_multi(b).and_then(|ops| {
        for o in out_refs(&ops) {
          if o >= n_out as u64 {
            return Err("output index does not exist".to_string());
          }
        }
        Ok(ops)
      }) {
        Ok(ops) => Some(ops),
        Err(e) => {
          ev.insert("malformed".into(), json!(e));
          None
        }
      }
    } else {
      None
    };

    let mut credit: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    let mut credit_lp: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    let mut burn: BTreeMap<u64, u64> = BTreeMap::new();
    let mut burn_lp: BTreeMap<u64, u64> = BTreeMap::new();

    let give = |tid: u64,
                o: usize,
                amt: u64,
                c: &mut Counters,
                credit: &mut BTreeMap<u64, Vec<u64>>,
                burn: &mut BTreeMap<u64, u64>| {
      if amt == 0 {
        return;
      }
      if is_op_return(&outs[o]) {
        if tid == 0 {
          c.burned += amt as u128;
        }
        *burn.entry(tid).or_default() += amt;
      } else {
        credit.entry(tid).or_insert_with(|| vec![0u64; n_out])[o] += amt;
      }
    };

    let give_lp = |tid: u64,
                   o: usize,
                   amt: u64,
                   credit_lp: &mut BTreeMap<u64, Vec<u64>>,
                   burn_lp: &mut BTreeMap<u64, u64>| {
      if amt == 0 {
        return;
      }
      if is_op_return(&outs[o]) {
        *burn_lp.entry(tid).or_default() += amt;
      } else {
        credit_lp.entry(tid).or_insert_with(|| vec![0u64; n_out])[o] += amt;
      }
    };

    let mut unalloc = held.clone();
    let mut unalloc_lp = held_lp.clone();
    let mut pointer: Option<usize> = None;
    let mut touched_tokens: BTreeSet<u64> = BTreeSet::new();
    let mut has_deploy_op = false;

    if let Some(ops) = &ops {
      let mut deploys: Vec<Value> = Vec::new();
      let mut token_claims: Vec<Value> = Vec::new();
      let mut swaps: Vec<Value> = Vec::new();
      let mut pool_adds: Vec<Value> = Vec::new();
      let mut pool_removes: Vec<Value> = Vec::new();
      let mut ignored_edicts: Vec<Value> = Vec::new();
      let mut opened: Vec<Value> = Vec::new();

      for op in ops {
        match op {
          Op::Claim(claim) => {
            let mut res = self.check_claim_pub(c, ledger, claim, outs, height, anchor);
            if res.is_ok() && bs.work_claims >= self.p.max_per_block {
              res = Err("block already has the maximum number of claims");
            }
            match res {
              Ok(h) => {
                let amount = self.reward(c.claims);
                c.claims += 1;
                c.epoch_claims += 1;
                bs.work_claims += 1;
                ledger.mark_seen(h);
                c.minted += amount as u128;
                give(0, claim.out as usize, amount, c, &mut credit, &mut burn);
                let mut disp = h;
                disp.reverse();
                ev.insert(
                  "claim".into(),
                  json!({"valid": true, "amount": amount, "out": claim.out, "work_hash": hex::encode(disp)}),
                );
              }
              Err(why) => {
                ev.insert("claim".into(), json!({"valid": false, "reason": why}));
              }
            }
          }
          Op::Edict { token, out, amount } => {
            let tid = *token;
            if tid != 0 && ledger.get_token(tid).is_none() {
              ignored_edicts.push(json!({"token": tid, "reason": "no such token"}));
              continue;
            }
            let free = unalloc.get(&tid).copied().unwrap_or(0);
            let moved = if *amount == 0 { free } else { (*amount).min(free) };
            give(tid, *out as usize, moved, c, &mut credit, &mut burn);
            unalloc.insert(tid, free - moved);
            if tid != 0 {
              touched_tokens.insert(tid);
            }
          }
          Op::Pointer(p) => {
            pointer = Some(*p as usize);
          }
          Op::Deploy(f) => {
            has_deploy_op = true;
            let (r, maybe_tid) = self.apply_deploy(f, tx.txid, height, ledger, &mut unalloc);
            if let Some(tid) = maybe_tid {
              touched_tokens.insert(tid);
            }
            deploys.push(r);
          }
          Op::TokenClaim { token, claim } => {
            let tid = *token;
            let r = self.apply_token_claim(
              tid,
              claim,
              outs,
              height,
              bs,
              ledger,
              &mut unalloc,
              &mut credit,
              &mut burn,
              &mut opened,
              anchor,
            );
            token_claims.push(r);
            if tid != 0 && ledger.get_token(tid).is_some() {
              touched_tokens.insert(tid);
            }
          }
          Op::Swap { token, direction, amount_in, min_out, out } => {
            let r = self.apply_swap(
              *token,
              *direction,
              *amount_in,
              *min_out,
              *out as usize,
              outs,
              ledger,
              &mut unalloc,
              c,
              &mut credit,
              &mut burn,
            );
            swaps.push(r);
            if *token != 0 && ledger.get_token(*token).is_some() {
              touched_tokens.insert(*token);
            }
          }
          Op::PoolAdd { token, work_in, token_in, min_lp, out } => {
            let r = self.apply_pool_add(
              *token,
              *work_in,
              *token_in,
              *min_lp,
              *out as usize,
              outs,
              ledger,
              &mut unalloc,
              &mut credit_lp,
              &mut burn_lp,
            );
            pool_adds.push(r);
            if *token != 0 && ledger.get_token(*token).is_some() {
              touched_tokens.insert(*token);
            }
          }
          Op::PoolRemove { token, lp_amount, min_work, min_token, out } => {
            let r = self.apply_pool_remove(
              *token,
              *lp_amount,
              *min_work,
              *min_token,
              *out as usize,
              outs,
              ledger,
              &mut unalloc_lp,
              c,
              &mut credit,
              &mut burn,
            );
            pool_removes.push(r);
            if *token != 0 && ledger.get_token(*token).is_some() {
              touched_tokens.insert(*token);
            }
          }
        }
      }

      if !deploys.is_empty() {
        ev.insert("deploys".into(), Value::Array(deploys));
      }
      if !token_claims.is_empty() {
        ev.insert("token_claims".into(), Value::Array(token_claims));
      }
      if !swaps.is_empty() {
        ev.insert("swaps".into(), Value::Array(swaps));
      }
      if !pool_adds.is_empty() {
        ev.insert("pool_adds".into(), Value::Array(pool_adds));
      }
      if !pool_removes.is_empty() {
        ev.insert("pool_removes".into(), Value::Array(pool_removes));
      }
      if !ignored_edicts.is_empty() {
        ev.insert("ignored_edicts".into(), Value::Array(ignored_edicts));
      }
      if !opened.is_empty() {
        ev.insert("pool_opened".into(), Value::Array(opened));
      }
    }

    // Remainders: POINTER for every token and LP, else first plain output, else burned.
    let dest = pointer.or(first_plain);
    for (&tid, &free) in &unalloc {
      if free == 0 {
        continue;
      }
      match dest {
        None => {
          if tid == 0 {
            c.burned += free as u128;
          }
          *burn.entry(tid).or_default() += free;
        }
        Some(d) => give(tid, d, free, c, &mut credit, &mut burn),
      }
    }
    for (&tid, &free) in &unalloc_lp {
      if free == 0 {
        continue;
      }
      match dest {
        None => {
          *burn_lp.entry(tid).or_default() += free;
        }
        Some(d) => give_lp(tid, d, free, &mut credit_lp, &mut burn_lp),
      }
    }

    for (&tid, &amt) in &burn {
      if tid != 0 && amt > 0 {
        if let Some(mut tok) = ledger.get_token(tid) {
          tok.burned = tok.burned.saturating_add(amt);
          ledger.put_token(tok);
        }
      }
    }

    for (&tid, vec) in &credit {
      for (i, &a) in vec.iter().enumerate() {
        if a == 0 {
          continue;
        }
        let op = format!("{}:{i}", tx.txid);
        let addr = tx.addresses.get(i).map_or("", String::as_str);
        if tid == 0 {
          ledger.add(&op, a, addr);
        } else {
          ledger.add_token(tid, &op, a, addr);
          touched_tokens.insert(tid);
        }
      }
    }
    for (&tid, vec) in &credit_lp {
      for (i, &a) in vec.iter().enumerate() {
        if a == 0 {
          continue;
        }
        let op = format!("{}:{i}", tx.txid);
        let addr = tx.addresses.get(i).map_or("", String::as_str);
        ledger.add_lp(tid, &op, a, addr);
        touched_tokens.insert(tid);
      }
    }
    for &tid in held.keys() {
      if tid != 0 {
        touched_tokens.insert(tid);
      }
    }
    for &tid in held_lp.keys() {
      touched_tokens.insert(tid);
    }

    let work_credit = credit.get(&0);
    let any_work_credit = work_credit.is_some_and(|v| v.iter().any(|&a| a > 0));
    let work_burn = burn.get(&0).copied().unwrap_or(0);
    let involved = body.is_some() || held_w > 0 || any_work_credit || work_burn > 0;
    let extra = !held_lp.is_empty()
      || !credit_lp.is_empty()
      || !burn_lp.is_empty()
      || held.keys().any(|&t| t != 0)
      || credit.keys().any(|&t| t != 0)
      || burn.keys().any(|&t| t != 0)
      || !touched_tokens.is_empty()
      || has_deploy_op;

    if involved || extra {
      ev.insert("in".into(), json!(held_w));
      let mut out_map = Map::new();
      if let Some(wc) = work_credit {
        for (i, &a) in wc.iter().enumerate() {
          if a > 0 {
            out_map.insert(i.to_string(), json!(a));
          }
        }
      }
      ev.insert("out".into(), Value::Object(out_map));
      if work_burn > 0 {
        ev.insert("burned".into(), json!(work_burn));
      }
      if extra {
        let mut tin = Map::new();
        for (&t, &v) in &held {
          if t != 0 && v > 0 {
            tin.insert(t.to_string(), json!(v));
          }
        }
        if !tin.is_empty() {
          ev.insert("tokens_in".into(), Value::Object(tin));
        }
        let mut tout = Map::new();
        for (&t, v) in &credit {
          if t != 0 {
            let mut m = Map::new();
            for (i, &a) in v.iter().enumerate() {
              if a > 0 {
                m.insert(i.to_string(), json!(a));
              }
            }
            if !m.is_empty() {
              tout.insert(t.to_string(), Value::Object(m));
            }
          }
        }
        if !tout.is_empty() {
          ev.insert("tokens_out".into(), Value::Object(tout));
        }
        let mut tb = Map::new();
        for (&t, &v) in &burn {
          if t != 0 && v > 0 {
            tb.insert(t.to_string(), json!(v));
          }
        }
        if !tb.is_empty() {
          ev.insert("tokens_burned".into(), Value::Object(tb));
        }
        if !held_lp.is_empty() {
          let mut m = Map::new();
          for (&t, &v) in &held_lp {
            m.insert(t.to_string(), json!(v));
          }
          ev.insert("lp_in".into(), Value::Object(m));
        }
        let mut lo = Map::new();
        for (&t, v) in &credit_lp {
          let mut m = Map::new();
          for (i, &a) in v.iter().enumerate() {
            if a > 0 {
              m.insert(i.to_string(), json!(a));
            }
          }
          if !m.is_empty() {
            lo.insert(t.to_string(), Value::Object(m));
          }
        }
        if !lo.is_empty() {
          ev.insert("lp_out".into(), Value::Object(lo));
        }
        if !burn_lp.is_empty() {
          let mut m = Map::new();
          for (&t, &v) in &burn_lp {
            m.insert(t.to_string(), json!(v));
          }
          ev.insert("lp_burned".into(), Value::Object(m));
        }
      }
      Some((Value::Object(ev), touched_tokens.into_iter().collect()))
    } else {
      None
    }
  }

  fn apply_deploy(
    &self,
    f: &DeployFields,
    txid: &str,
    height: u64,
    ledger: &mut impl MultiLedger,
    unalloc: &mut BTreeMap<u64, u64>,
  ) -> (Value, Option<u64>) {
    let tick_str = String::from_utf8_lossy(&f.ticker).into_owned();
    let valid_chars = (1..=12).contains(&f.ticker.len())
      && f.ticker.iter().all(|&ch| ch.is_ascii_uppercase() || ch.is_ascii_digit());
    let mut why: Option<&'static str> = None;
    if !valid_chars {
      why = Some("ticker must be 1 to 12 characters of A-Z or 0-9");
    } else if f.ticker == b"WORK" {
      why = Some("WORK is reserved");
    } else if ledger.get_token_by_ticker(&tick_str).is_some() {
      why = Some("ticker already deployed");
    } else if f.divisibility > 8 {
      why = Some("divisibility above 8");
    } else if f.per_claim == 0 || f.max_claims == 0 {
      why = Some("per_claim and max_claims must be above 0");
    } else if {
      let ms = (f.per_claim as u128) * (f.max_claims as u128);
      ms.saturating_add((ms / 10).max(1)) > u64::MAX as u128
    } {
      why = Some("max supply above 2^64-1");
    } else if f.start_difficulty < 1 {
      why = Some("start_difficulty below 1");
    } else if self.tok_start_target(f.start_difficulty.max(1)) == U320::default() {
      why = Some("start_difficulty too high");
    }
    let cost = deploy_cost(f.ticker.len(), self.p.reward);
    if why.is_none() && unalloc.get(&0).copied().unwrap_or(0) < cost {
      why = Some("not enough WORK");
    }
    if let Some(reason) = why {
      return (json!({"ticker": tick_str, "valid": false, "reason": reason}), None);
    }
    let tid = ledger.token_count() + 1;
    let e_now = self.epoch_of(height).unwrap_or(0) as usize;
    let st_bits = target_to_bits(&self.tok_start_target(f.start_difficulty));
    let tok = TokenRecord {
      id: tid,
      ticker: tick_str.clone(),
      divisibility: f.divisibility,
      per_claim: f.per_claim,
      max_claims: f.max_claims,
      start_difficulty: f.start_difficulty,
      halving_claims: f.halving_claims,
      claim_work: f.claim_work,
      deploy_height: height,
      deploy_txid: txid.to_string(),
      deploy_cost: cost,
      claims: 0,
      minted: 0,
      burned: 0,
      target_bits: vec![st_bits; e_now + 1],
      epoch_claims: 0,
      pool_work: cost,
      pool_token: 0,
      lp_total: 0,
      locked_lp: 0,
      pool_open: false,
      pool_minted: 0,
    };
    ledger.put_token(tok);
    *unalloc.entry(0).or_default() -= cost;
    (json!({"ticker": tick_str, "valid": true, "token": tid, "cost": cost}), Some(tid))
  }

  #[allow(clippy::too_many_arguments)]
  fn apply_token_claim(
    &self,
    tid: u64,
    claim: &Claim,
    outs: &[Vec<u8>],
    height: u64,
    bs: &mut BlockState,
    ledger: &mut impl MultiLedger,
    unalloc: &mut BTreeMap<u64, u64>,
    credit: &mut BTreeMap<u64, Vec<u64>>,
    burn: &mut BTreeMap<u64, u64>,
    opened: &mut Vec<Value>,
    anchor: &AnchorLookup,
  ) -> Value {
    let Some(mut tok) = (if tid == 0 { None } else { ledger.get_token(tid) }) else {
      return json!({"token": tid, "out": claim.out, "valid": false, "reason": "no such token"});
    };
    let mut res = self.check_token_claim(ledger, &tok, claim, outs, height, anchor);
    if res.is_ok() && tok.claims >= tok.max_claims {
      res = Err("token minted out");
    }
    if res.is_ok() && bs.token_claims.get(&tid).copied().unwrap_or(0) >= self.p.max_per_block {
      res = Err("block already has the maximum number of claims for this token");
    }
    if res.is_ok() && tok.claim_work > unalloc.get(&0).copied().unwrap_or(0) {
      res = Err("not enough WORK for the claim fee");
    }
    let h = match res {
      Ok(h) => h,
      Err(reason) => {
        return json!({"token": tid, "out": claim.out, "valid": false, "reason": reason});
      }
    };
    let amount = tok.reward();
    tok.claims += 1;
    tok.epoch_claims += 1;
    *bs.token_claims.entry(tid).or_default() += 1;
    ledger.mark_token_seen(tid, h);
    tok.minted += amount;
    if amount > 0 {
      if is_op_return(&outs[claim.out as usize]) {
        *burn.entry(tid).or_default() += amount;
      } else {
        credit.entry(tid).or_insert_with(|| vec![0u64; outs.len()])[claim.out as usize] += amount;
      }
    }
    let cw = tok.claim_work;
    if cw > 0 {
      *unalloc.entry(0).or_default() -= cw;
      tok.pool_work += cw;
    }
    let mut pool_mint = 0u64;
    if height >= self.p.pool_early_height {
      // SPEC §11.4 from POOL_EARLY_HEIGHT: a tenth of the reward goes into the pool, which opens with
      // the first such claim; the last claim tops the pool up to max(1, minted / 10) in all.
      let mut m = amount / 10;
      if tok.claims >= tok.max_claims {
        m = m.max((tok.minted / 10).max(1).saturating_sub(tok.pool_minted));
      }
      if m > 0 && tok.pool_work > 0 {
        tok.pool_token += m;
        tok.pool_minted += m;
        pool_mint = m;
        if !tok.pool_open {
          let locked = isqrt_u128(tok.pool_work as u128 * tok.pool_token as u128);
          if locked > 0 {
            tok.locked_lp = locked;
            tok.lp_total += locked;
            tok.pool_open = true;
            opened.push(json!({
              "token": tid,
              "floor": m,
              "pool_work": tok.pool_work,
              "pool_token": tok.pool_token,
              "locked_lp": tok.locked_lp,
            }));
          }
        }
      }
    } else if tok.claims >= tok.max_claims && !tok.pool_open && tok.pool_work > 0 {
      let floor = (tok.minted / 10).max(1);
      tok.pool_token += floor;
      let locked = isqrt_u128(tok.pool_work as u128 * tok.pool_token as u128);
      if locked == 0 {
        tok.pool_token -= floor;
      } else {
        tok.locked_lp = locked;
        tok.lp_total += locked;
        tok.pool_open = true;
        opened.push(json!({
          "token": tid,
          "floor": floor,
          "pool_work": tok.pool_work,
          "pool_token": tok.pool_token,
          "locked_lp": tok.locked_lp,
        }));
      }
    }
    ledger.put_token(tok);
    let mut disp = h;
    disp.reverse();
    let mut r = Map::new();
    r.insert("token".into(), json!(tid));
    r.insert("out".into(), json!(claim.out));
    r.insert("valid".into(), json!(true));
    r.insert("amount".into(), json!(amount));
    r.insert("work_hash".into(), json!(hex::encode(disp)));
    if cw > 0 {
      r.insert("claim_work".into(), json!(cw));
    }
    if pool_mint > 0 {
      r.insert("pool_mint".into(), json!(pool_mint));
    }
    Value::Object(r)
  }

  #[allow(clippy::too_many_arguments)]
  fn apply_swap(
    &self,
    tid: u64,
    direction: u8,
    amount_in: u64,
    min_out: u64,
    out: usize,
    outs: &[Vec<u8>],
    ledger: &mut impl MultiLedger,
    unalloc: &mut BTreeMap<u64, u64>,
    c: &mut Counters,
    credit: &mut BTreeMap<u64, Vec<u64>>,
    burn: &mut BTreeMap<u64, u64>,
  ) -> Value {
    let fail = |reason: &str| {
      json!({"token": tid, "direction": direction, "amount_in": amount_in, "ok": false, "reason": reason})
    };
    let Some(mut tok) = (if tid == 0 { None } else { ledger.get_token(tid) }) else {
      return fail("no such token");
    };
    if !tok.pool_open {
      return fail("pool not open");
    }
    let src = if direction == 0 { 0 } else { tid };
    if unalloc.get(&src).copied().unwrap_or(0) < amount_in {
      return fail("not enough input");
    }
    let (rin, rout) = if direction == 0 {
      (tok.pool_work as u128, tok.pool_token as u128)
    } else {
      (tok.pool_token as u128, tok.pool_work as u128)
    };
    let eff = (amount_in as u128) * 99 / 100;
    let o = if rin + eff > 0 { (eff * rout / (rin + eff)) as u64 } else { 0 };
    if o == 0 {
      return fail("output rounds to 0");
    }
    if o as u128 >= rout {
      return fail("output not below the reserve");
    }
    if o < min_out {
      return fail("below min_out");
    }
    let (next_w, next_t, dest_tid) = if direction == 0 {
      let Some(nw) = tok.pool_work.checked_add(amount_in) else {
        return fail("reserve overflow");
      };
      (nw, tok.pool_token - o, tid)
    } else {
      let Some(nt) = tok.pool_token.checked_add(amount_in) else {
        return fail("reserve overflow");
      };
      (tok.pool_work - o, nt, 0)
    };
    *unalloc.entry(src).or_default() -= amount_in;
    tok.pool_work = next_w;
    tok.pool_token = next_t;
    ledger.put_token(tok);
    if is_op_return(&outs[out]) {
      if dest_tid == 0 {
        c.burned += o as u128;
      }
      *burn.entry(dest_tid).or_default() += o;
    } else {
      credit.entry(dest_tid).or_insert_with(|| vec![0u64; outs.len()])[out] += o;
    }
    json!({"token": tid, "direction": direction, "amount_in": amount_in, "ok": true, "amount_out": o, "out": out})
  }

  #[allow(clippy::too_many_arguments)]
  fn apply_pool_add(
    &self,
    tid: u64,
    work_in: u64,
    token_in: u64,
    min_lp: u64,
    out: usize,
    outs: &[Vec<u8>],
    ledger: &mut impl MultiLedger,
    unalloc: &mut BTreeMap<u64, u64>,
    credit_lp: &mut BTreeMap<u64, Vec<u64>>,
    burn_lp: &mut BTreeMap<u64, u64>,
  ) -> Value {
    let fail = |reason: &str| {
      json!({"token": tid, "work_in": work_in, "token_in": token_in, "ok": false, "reason": reason})
    };
    let Some(mut tok) = (if tid == 0 { None } else { ledger.get_token(tid) }) else {
      return fail("no such token");
    };
    if unalloc.get(&0).copied().unwrap_or(0) < work_in || unalloc.get(&tid).copied().unwrap_or(0) < token_in {
      return fail("not enough input");
    }
    if !tok.pool_open && (tok.claims < tok.max_claims || (tok.lp_total == 0 && tok.pool_work > 0)) {
      return fail("pool opens at mint-out");
    }
    let (lp, used_w, used_t, opening) = if !tok.pool_open && tok.lp_total > 0 && tok.pool_work > 0 && tok.pool_token > 0 {
      let lp_w = (work_in as u128 * tok.lp_total as u128) / tok.pool_work as u128;
      let lp_t = (token_in as u128 * tok.lp_total as u128) / tok.pool_token as u128;
      let Ok(lp) = u64::try_from(lp_w.min(lp_t)) else {
        return fail("LP overflow");
      };
      let Ok(uw) = u64::try_from((lp as u128 * tok.pool_work as u128).div_ceil(tok.lp_total as u128)) else {
        return fail("reserve overflow");
      };
      let Ok(ut) = u64::try_from((lp as u128 * tok.pool_token as u128).div_ceil(tok.lp_total as u128)) else {
        return fail("reserve overflow");
      };
      (lp, uw, ut, false)
    } else if !tok.pool_open {
      let lp = isqrt_u128(work_in as u128 * token_in as u128);
      (lp, work_in, token_in, true)
    } else {
      if tok.pool_work == 0 || tok.pool_token == 0 || tok.lp_total == 0 {
        return fail("pool reserves are empty");
      }
      let lp_w = (work_in as u128 * tok.lp_total as u128) / tok.pool_work as u128;
      let lp_t = (token_in as u128 * tok.lp_total as u128) / tok.pool_token as u128;
      let Ok(lp) = u64::try_from(lp_w.min(lp_t)) else {
        return fail("LP overflow");
      };
      let Ok(uw) = u64::try_from((lp as u128 * tok.pool_work as u128).div_ceil(tok.lp_total as u128)) else {
        return fail("reserve overflow");
      };
      let Ok(ut) = u64::try_from((lp as u128 * tok.pool_token as u128).div_ceil(tok.lp_total as u128)) else {
        return fail("reserve overflow");
      };
      (lp, uw, ut, false)
    };
    if lp == 0 {
      return fail("LP rounds to 0");
    }
    if lp < min_lp {
      return fail("below min_lp");
    }
    if used_w > work_in || used_t > token_in {
      return fail("not enough input");
    }
    let Some(next_lp) = tok.lp_total.checked_add(lp) else {
      return fail("LP overflow");
    };
    let (Some(next_w), Some(next_t)) = (tok.pool_work.checked_add(used_w), tok.pool_token.checked_add(used_t)) else {
      return fail("reserve overflow");
    };
    *unalloc.entry(0).or_default() -= used_w;
    *unalloc.entry(tid).or_default() -= used_t;
    tok.pool_work = next_w;
    tok.pool_token = next_t;
    tok.lp_total = next_lp;
    tok.pool_open = true;
    ledger.put_token(tok);
    if is_op_return(&outs[out]) {
      *burn_lp.entry(tid).or_default() += lp;
    } else {
      credit_lp.entry(tid).or_insert_with(|| vec![0u64; outs.len()])[out] += lp;
    }
    json!({
      "token": tid,
      "work_in": work_in,
      "token_in": token_in,
      "ok": true,
      "lp": lp,
      "used_work": used_w,
      "used_token": used_t,
      "opened": opening,
      "out": out,
    })
  }

  #[allow(clippy::too_many_arguments)]
  fn apply_pool_remove(
    &self,
    tid: u64,
    lp_amount: u64,
    min_work: u64,
    min_token: u64,
    out: usize,
    outs: &[Vec<u8>],
    ledger: &mut impl MultiLedger,
    unalloc_lp: &mut BTreeMap<u64, u64>,
    c: &mut Counters,
    credit: &mut BTreeMap<u64, Vec<u64>>,
    burn: &mut BTreeMap<u64, u64>,
  ) -> Value {
    let fail = |reason: &str| json!({"token": tid, "lp": lp_amount, "ok": false, "reason": reason});
    let Some(mut tok) = (if tid == 0 { None } else { ledger.get_token(tid) }) else {
      return fail("no such token");
    };
    if !tok.pool_open || tok.lp_total == 0 {
      return fail("pool not open");
    }
    if unalloc_lp.get(&tid).copied().unwrap_or(0) < lp_amount {
      return fail("not enough LP");
    }
    let (w, k) = if lp_amount == tok.lp_total {
      (tok.pool_work, tok.pool_token)
    } else {
      (
        (lp_amount as u128 * tok.pool_work as u128 / tok.lp_total as u128) as u64,
        (lp_amount as u128 * tok.pool_token as u128 / tok.lp_total as u128) as u64,
      )
    };
    if w < min_work || k < min_token {
      return fail("below minimum");
    }
    if w == 0 && k == 0 {
      return fail("output rounds to 0");
    }
    *unalloc_lp.entry(tid).or_default() -= lp_amount;
    tok.lp_total -= lp_amount;
    tok.pool_work -= w;
    tok.pool_token -= k;
    if tok.lp_total == 0 || tok.pool_work == 0 || tok.pool_token == 0 {
      tok.pool_open = false;
    }
    ledger.put_token(tok);
    if w > 0 {
      if is_op_return(&outs[out]) {
        c.burned += w as u128;
        *burn.entry(0).or_default() += w;
      } else {
        credit.entry(0).or_insert_with(|| vec![0u64; outs.len()])[out] += w;
      }
    }
    if k > 0 {
      if is_op_return(&outs[out]) {
        *burn.entry(tid).or_default() += k;
      } else {
        credit.entry(tid).or_insert_with(|| vec![0u64; outs.len()])[out] += k;
      }
    }
    json!({"token": tid, "lp": lp_amount, "ok": true, "work_out": w, "token_out": k, "out": out})
  }

  /// After the last transaction of block h: close the epoch for every deployed token if it ends here.
  pub fn end_block_tokens(&self, ledger: &mut impl MultiLedger, h: u64) -> Vec<(u64, Value)> {
    let Some(since) = h.checked_add(1).and_then(|n| n.checked_sub(self.p.launch)) else {
      return Vec::new();
    };
    if since % self.p.epoch != 0 {
      return Vec::new();
    }
    let mut events = Vec::new();
    let ids = ledger.all_token_ids();
    for tid in ids {
      let Some(mut tok) = ledger.get_token(tid) else { continue };
      let cur = bits_to_target(*tok.target_bits.last().unwrap());
      let scaled = cur
        .mul_u64(self.p.epoch / self.p.blocks_per_claim)
        .unwrap_or(U320::MAX)
        .div_u64(tok.epoch_claims.max(1));
      let raw = scaled.max(cur.shr(2)).min(cur.shl(2)).min(self.p.max_target);
      let bits = target_to_bits(&rounded(&raw));
      tok.target_bits.push(bits);
      let ev = json!({
        "height": h,
        "event": "token_epoch",
        "token": tid,
        "claims": tok.epoch_claims,
        "next_bits": format!("{bits:08x}"),
      });
      tok.epoch_claims = 0;
      ledger.put_token(tok);
      events.push((tid, ev));
    }
    events
  }
}
