//! DogePoW rules (github.com/thedoginalsexplorer/dogepow/SPEC.md, draft 0.1): the message, claims, difficulty, rewards
//! and allocation. Pure: storage comes in through [`Ledger`], blocks through [`Tx`], anchors through
//! a lookup. Kept line for line with `github.com/thedoginalsexplorer/dogepow/reference/indexer.py`, which the tests replay.

use std::collections::{HashMap, HashSet};

use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};

pub const MAGIC: &[u8; 3] = b"DPW";
pub const PROTOCOL_VERSION: u8 = 1;
pub const SEC_CLAIM: u8 = 1;
pub const SEC_EDICT: u8 = 2;
pub const SEC_POINTER: u8 = 3;
pub const TIME_WINDOW: u32 = 7200;
const VERSION_BASE: u32 = 0x2000_0000;
const VERSION_ROLL_MASK: u32 = 0x1FFF_E000;
const COINB2: u8 = 0x00;

// ---------- 256-bit targets ----------

/// Unsigned 320-bit integer, little-endian limbs: wide enough for `target × epoch_claims`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct U320([u64; 5]);

// Ordered by value, not by the little-endian limbs (which would compare the lowest limb first),
// so `<`, `<=`, `cmp`, `Ord::min`/`max` and sorting agree with [`U320::lt`]/[`U320::le`].
impl Ord for U320 {
  fn cmp(&self, o: &Self) -> std::cmp::Ordering {
    self.cmp_key().cmp(&o.cmp_key())
  }
}

impl PartialOrd for U320 {
  fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
    Some(self.cmp(o))
  }
}

impl U320 {
  pub const MAX: Self = U320([u64::MAX; 5]);
  pub const fn from_u64(v: u64) -> Self {
    U320([v, 0, 0, 0, 0])
  }
  pub fn one_shl(bits: u32) -> Self {
    let mut l = [0u64; 5];
    l[(bits / 64) as usize] = 1u64 << (bits % 64);
    U320(l)
  }
  /// A hash or target from 32 little-endian bytes.
  pub fn from_le32(b: &[u8; 32]) -> Self {
    let mut l = [0u64; 5];
    for (i, c) in b.chunks(8).enumerate() {
      l[i] = u64::from_le_bytes(c.try_into().unwrap());
    }
    U320(l)
  }
  fn cmp_key(&self) -> [u64; 5] {
    let mut k = self.0;
    k.reverse();
    k
  }
  pub fn lt(&self, o: &Self) -> bool {
    self.cmp_key() < o.cmp_key()
  }
  pub fn le(&self, o: &Self) -> bool {
    self.cmp_key() <= o.cmp_key()
  }
  pub fn max(self, o: Self) -> Self {
    if self.lt(&o) { o } else { self }
  }
  pub fn min(self, o: Self) -> Self {
    if self.lt(&o) { self } else { o }
  }
  pub fn bit_len(&self) -> u32 {
    for i in (0..5).rev() {
      if self.0[i] != 0 {
        return i as u32 * 64 + 64 - self.0[i].leading_zeros();
      }
    }
    0
  }
  pub fn shl(&self, n: u32) -> Self {
    let mut out = [0u64; 5];
    let (w, b) = ((n / 64) as usize, n % 64);
    for i in (0..5).rev() {
      if i < w {
        continue;
      }
      let mut v = self.0[i - w] << b;
      if b > 0 && i > w {
        v |= self.0[i - w - 1] >> (64 - b);
      }
      out[i] = v;
    }
    U320(out)
  }
  pub fn shr(&self, n: u32) -> Self {
    let mut out = [0u64; 5];
    let (w, b) = ((n / 64) as usize, n % 64);
    for (i, o) in out.iter_mut().enumerate() {
      if i + w >= 5 {
        break;
      }
      let mut v = self.0[i + w] >> b;
      if b > 0 && i + w + 1 < 5 {
        v |= self.0[i + w + 1] << (64 - b);
      }
      *o = v;
    }
    U320(out)
  }
  /// Multiply by a small number; None on overflow past 320 bits.
  pub fn mul_u64(&self, m: u64) -> Option<Self> {
    let mut out = [0u64; 5];
    let mut carry = 0u128;
    for i in 0..5 {
      let v = self.0[i] as u128 * m as u128 + carry;
      out[i] = v as u64;
      carry = v >> 64;
    }
    (carry == 0).then_some(U320(out))
  }
  pub fn div_u64(&self, d: u64) -> Self {
    let mut out = [0u64; 5];
    let mut rem = 0u128;
    for i in (0..5).rev() {
      let cur = (rem << 64) | self.0[i] as u128;
      out[i] = (cur / d as u128) as u64;
      rem = cur % d as u128;
    }
    U320(out)
  }
  pub fn to_hex256(&self) -> String {
    let mut b = [0u8; 32];
    for i in 0..4 {
      b[i * 8..(i + 1) * 8].copy_from_slice(&self.0[i].to_le_bytes());
    }
    b.reverse();
    hex::encode(b)
  }
  pub fn to_f64(&self) -> f64 {
    self.0.iter().rev().fold(0f64, |acc, l| acc * 18446744073709551616.0 + *l as f64)
  }
  fn low_u64(&self) -> u64 {
    self.0[0]
  }
}

/// Bitcoin compact encoding of a target.
pub fn target_to_bits(t: &U320) -> u32 {
  let mut size = t.bit_len().div_ceil(8);
  let mut mant = if size <= 3 { t.shl(8 * (3 - size)).low_u64() as u32 } else { t.shr(8 * (size - 3)).low_u64() as u32 };
  if mant & 0x0080_0000 != 0 {
    mant >>= 8;
    size += 1;
  }
  (size << 24) | mant
}

pub fn bits_to_target(bits: u32) -> U320 {
  let (size, mant) = (bits >> 24, U320::from_u64((bits & 0x007F_FFFF) as u64));
  if size <= 3 { mant.shr(8 * (3 - size)) } else { mant.shl(8 * (size - 3)) }
}

pub fn rounded(t: &U320) -> U320 {
  bits_to_target(target_to_bits(t))
}

/// Bitcoin's difficulty-1 target.
pub fn diff1() -> U320 {
  U320::from_u64(0xFFFF).shl(208)
}

// ---------- parameters ----------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Network {
  Mainnet,
  Testnet,
  Regtest,
}

impl Network {
  pub fn byte(self) -> u8 {
    match self {
      Network::Mainnet => 1,
      Network::Testnet => 2,
      Network::Regtest => 3,
    }
  }
}

#[derive(Clone, Debug)]
pub struct Params {
  pub network: Network,
  pub launch: u64,
  pub epoch: u64,
  /// SPEC §2 BLOCKS_PER_CLAIM: the difficulty aims for one claim every this many blocks (divides `epoch`).
  pub blocks_per_claim: u64,
  pub max_per_block: u64,
  pub start_target: U320,
  pub max_target: U320,
  pub reward: u64,
  pub halving: u64,
  /// SPEC §2 ANCHOR_WINDOW: a claim must confirm within this many blocks of its anchor.
  pub anchor_window: u64,
  /// SPEC §11.4 POOL_EARLY_HEIGHT: from this block every token claim mints a tenth of its reward
  /// into the token's pool, which opens with the first of them (before it: only at mint-out).
  pub pool_early_height: u64,
}

impl Params {
  /// SPEC §2. The launch height is the operator's choice; mainnet has none yet.
  pub fn mainnet(launch: u64) -> Self {
    Params {
      network: Network::Mainnet,
      launch,
      epoch: 720,
      blocks_per_claim: 10,
      max_per_block: 20,
      start_target: diff1().div_u64(1_000_000),
      max_target: diff1(),
      reward: 2_500 * 100_000_000,
      halving: 200_000,
      pool_early_height: 6_505_500,
      anchor_window: 10_080,
    }
  }
  /// Short epochs, an easy target and a fast halving, so regtest exercises every rule quickly.
  pub fn regtest(launch: u64) -> Self {
    Params {
      network: Network::Regtest,
      launch,
      epoch: 20,
      blocks_per_claim: 2,
      max_per_block: 20,
      start_target: U320::one_shl(236),
      max_target: U320::default(), // set just below: (1 << 252) - 1, as in the reference
      reward: 100 * 100_000_000,
      halving: 50,
      pool_early_height: u64::MAX,
      anchor_window: 30,
    }
    .with_max_target_minus_one()
  }
  fn with_max_target_minus_one(mut self) -> Self {
    // (1 << 252) - 1, as in the reference
    let mut l = U320::one_shl(252).0;
    let mut i = 0;
    loop {
      if l[i] == 0 {
        l[i] = u64::MAX;
        i += 1;
      } else {
        l[i] -= 1;
        break;
      }
    }
    self.max_target = U320(l);
    self
  }
}

// ---------- hashing ----------

pub fn sha256d(b: &[u8]) -> [u8; 32] {
  Sha256::digest(Sha256::digest(b)).into()
}

pub fn version_ok(v: u32) -> bool {
  (v & !VERSION_ROLL_MASK) == VERSION_BASE
}

/// SPEC §3.1: coinb1 | extranonce1 | extranonce2 | coinb2.
pub fn preimage(net: Network, script_type: u8, hash160: &[u8; 20], en1: &[u8; 4], en2: &[u8; 4]) -> Vec<u8> {
  let mut v = Vec::with_capacity(35);
  v.extend_from_slice(MAGIC);
  v.extend_from_slice(&[PROTOCOL_VERSION, net.byte(), script_type]);
  v.extend_from_slice(hash160);
  v.extend_from_slice(en1);
  v.extend_from_slice(en2);
  v.push(COINB2);
  v
}

pub fn header(version: u32, prev_internal: &[u8; 32], merkle_root: &[u8; 32], time: u32, bits: u32, nonce: u32) -> [u8; 80] {
  let mut h = [0u8; 80];
  h[0..4].copy_from_slice(&version.to_le_bytes());
  h[4..36].copy_from_slice(prev_internal);
  h[36..68].copy_from_slice(merkle_root);
  h[68..72].copy_from_slice(&time.to_le_bytes());
  h[72..76].copy_from_slice(&bits.to_le_bytes());
  h[76..80].copy_from_slice(&nonce.to_le_bytes());
  h
}

// ---------- the message ----------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
  pub out: u8,
  pub version: u32,
  pub anchor: u32,
  pub time: u32,
  pub en1: [u8; 4],
  pub en2: [u8; 4],
  pub nonce: u32,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Message {
  pub claim: Option<Claim>,
  pub edicts: Vec<(u64, u64)>,
  pub pointer: Option<u64>,
}

/// The data of `OP_RETURN <one push>`, or None.
pub fn single_push(script: &[u8]) -> Option<&[u8]> {
  if script.len() < 2 || script[0] != 0x6A {
    return None;
  }
  let (n, data) = match script[1] {
    op @ 1..=0x4B => (op as usize, &script[2..]),
    0x4C if script.len() > 2 => (script[2] as usize, &script[3..]),
    _ => return None,
  };
  (data.len() == n).then_some(data)
}

pub(crate) fn read_varint(b: &[u8], i: usize) -> Result<(u64, usize), &'static str> {
  let mut n: u128 = 0;
  for k in 0..10 {
    let Some(&byte) = b.get(i + k) else { return Err("truncated varint") };
    n |= ((byte & 0x7F) as u128) << (7 * k);
    if byte & 0x80 == 0 {
      if k > 0 && byte == 0 {
        return Err("non-minimal varint");
      }
      if n > u64::MAX as u128 {
        return Err("varint above 2^64-1");
      }
      return Ok((n as u64, i + k + 1));
    }
  }
  Err("varint longer than 10 bytes")
}

/// Sections of a message body (after "DPW" 0x01), or the reason it is malformed.
pub fn parse_message(data: &[u8]) -> Result<Message, String> {
  let mut m = Message::default();
  let mut i = 0;
  while i < data.len() {
    let kind = data[i];
    i += 1;
    match kind {
      SEC_CLAIM => {
        if m.claim.is_some() {
          return Err("second CLAIM".into());
        }
        if i + 25 > data.len() {
          return Err("truncated CLAIM".into());
        }
        let u = |a: usize| u32::from_le_bytes(data[a..a + 4].try_into().unwrap());
        m.claim = Some(Claim {
          out: data[i],
          version: u(i + 1),
          anchor: u(i + 5),
          time: u(i + 9),
          en1: data[i + 13..i + 17].try_into().unwrap(),
          en2: data[i + 17..i + 21].try_into().unwrap(),
          nonce: u(i + 21),
        });
        i += 25;
      }
      SEC_EDICT => {
        let (out, j) = read_varint(data, i)?;
        let (amount, j) = read_varint(data, j)?;
        m.edicts.push((out, amount));
        i = j;
      }
      SEC_POINTER => {
        if m.pointer.is_some() {
          return Err("second POINTER".into());
        }
        let (p, j) = read_varint(data, i)?;
        m.pointer = Some(p);
        i = j;
      }
      k => return Err(format!("unknown section {k}")),
    }
  }
  Ok(m)
}

/// (index, body) of the first WORK message output.
pub fn find_message(outputs: &[Vec<u8>]) -> Option<(usize, &[u8])> {
  outputs.iter().enumerate().find_map(|(n, s)| {
    single_push(s).filter(|d| d.len() >= 4 && &d[..3] == MAGIC && d[3] == PROTOCOL_VERSION).map(|d| (n, &d[4..]))
  })
}

pub fn payout_of(script: &[u8]) -> Option<(u8, [u8; 20])> {
  if script.len() == 25 && script[..3] == [0x76, 0xA9, 0x14] && script[23..] == [0x88, 0xAC] {
    return Some((0, script[3..23].try_into().unwrap()));
  }
  if script.len() == 23 && script[..2] == [0xA9, 0x14] && script[22] == 0x87 {
    return Some((1, script[2..22].try_into().unwrap()));
  }
  None
}

pub fn is_op_return(script: &[u8]) -> bool {
  script.first() == Some(&0x6A)
}

// ---------- state ----------

/// Where balances and claimed solutions live. The live index backs it with the store and records
/// undo for reorgs; the tests use [`MemLedger`].
pub trait Ledger {
  fn take(&mut self, outpoint: &str) -> u64;
  /// `address` is the output's address as the node reports it (empty when it has none).
  fn add(&mut self, outpoint: &str, amount: u64, address: &str);
  fn seen(&self, work_hash: &[u8; 32]) -> bool;
  fn mark_seen(&mut self, work_hash: [u8; 32]);
}

#[derive(Default, Debug, Clone)]
pub struct MemLedger {
  pub balances: HashMap<String, u64>,
  pub seen: HashSet<[u8; 32]>,
}

impl Ledger for MemLedger {
  fn take(&mut self, op: &str) -> u64 {
    self.balances.remove(op).unwrap_or(0)
  }
  fn add(&mut self, op: &str, amount: u64, _address: &str) {
    *self.balances.entry(op.to_string()).or_default() += amount;
  }
  fn seen(&self, h: &[u8; 32]) -> bool {
    self.seen.contains(h)
  }
  fn mark_seen(&mut self, h: [u8; 32]) {
    self.seen.insert(h);
  }
}

/// Counters and difficulty: small, saved whole after every block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counters {
  pub height: u64, // last block applied
  pub claims: u64,
  pub minted: u128,
  pub burned: u128,
  pub epoch_claims: u64,
  /// Target bits per epoch (targets are always held rounded, so bits are exact).
  pub target_bits: Vec<u32>,
}

impl Counters {
  pub fn new(p: &Params) -> Self {
    Counters {
      height: p.launch - 1,
      claims: 0,
      minted: 0,
      burned: 0,
      epoch_claims: 0,
      target_bits: vec![target_to_bits(&p.start_target)],
    }
  }
  pub fn to_json(&self) -> Value {
    json!({"height": self.height, "claims": self.claims, "minted": self.minted.to_string(), "burned": self.burned.to_string(),
           "epoch_claims": self.epoch_claims, "target_bits": self.target_bits})
  }
  pub fn from_json(v: &Value) -> Option<Self> {
    Some(Counters {
      height: v["height"].as_u64()?,
      claims: v["claims"].as_u64()?,
      minted: v["minted"].as_str()?.parse().ok()?,
      burned: v["burned"].as_str()?.parse().ok()?,
      epoch_claims: v["epoch_claims"].as_u64()?,
      target_bits: v["target_bits"].as_array()?.iter().map(|b| b.as_u64().map(|b| b as u32)).collect::<Option<_>>()?,
    })
  }
}

pub struct Tx<'a> {
  pub txid: &'a str,
  pub coinbase: bool,
  pub inputs: Vec<String>,
  pub outputs: Vec<Vec<u8>>,
  /// Each output's address, empty when it has none (used only to index holders).
  pub addresses: Vec<String>,
}

/// (hash in internal byte order, time) of the block at a height of this chain.
pub type AnchorLookup<'a> = dyn Fn(u64) -> Option<([u8; 32], u32)> + 'a;

pub struct Rules<'p> {
  pub p: &'p Params,
}

impl<'p> Rules<'p> {
  pub fn epoch_of(&self, h: u64) -> Option<u64> {
    h.checked_sub(self.p.launch).map(|d| d / self.p.epoch)
  }
  /// The target of the epoch block `h` is in: what a header anchored at `h` carries in its bits.
  pub fn target_for_anchor(&self, c: &Counters, h: u64) -> Option<U320> {
    let e = self.epoch_of(h)? as usize;
    c.target_bits.get(e).map(|b| bits_to_target(*b))
  }
  /// SPEC §5: what a claim's work must meet — the harder (lower) of its anchor's target and the target
  /// of the epoch it is claimed in, so mining on an old anchor of an easier epoch gains nothing.
  pub fn claim_target(&self, c: &Counters, anchor: u64, height: u64) -> Option<U320> {
    Some(self.target_for_anchor(c, anchor)?.min(self.target_for_anchor(c, height)?))
  }
  pub fn reward(&self, n: u64) -> u64 {
    let halvings = n / self.p.halving;
    if halvings >= 64 { 0 } else { self.p.reward >> halvings }
  }

  pub(crate) fn check_claim_pub(&self, c: &Counters, ledger: &impl Ledger, claim: &Claim, outputs: &[Vec<u8>], height: u64, anchor: &AnchorLookup) -> Result<[u8; 32], &'static str> {
    self.check_claim(c, ledger, claim, outputs, height, anchor)
  }

  fn check_claim(&self, c: &Counters, ledger: &impl Ledger, claim: &Claim, outputs: &[Vec<u8>], height: u64, anchor: &AnchorLookup) -> Result<[u8; 32], &'static str> {
    let Some((st, h160)) = payout_of(&outputs[claim.out as usize]) else { return Err("payout output is not P2PKH or P2SH") };
    let a = claim.anchor as u64;
    if !(self.p.launch <= a && a < height && height - a <= self.p.anchor_window) {
      return Err("anchor outside the window");
    }
    if !version_ok(claim.version) {
      return Err("version");
    }
    let Some((anchor_hash, anchor_time)) = anchor(a) else { return Err("anchor outside the window") };
    if !(anchor_time <= claim.time && claim.time as u64 <= anchor_time as u64 + TIME_WINDOW as u64) {
      return Err("time outside the window");
    }
    let target = self.target_for_anchor(c, a).ok_or("anchor outside the window")?;
    let root = sha256d(&preimage(self.p.network, st, &h160, &claim.en1, &claim.en2));
    let hdr = header(claim.version, &anchor_hash, &root, claim.time, target_to_bits(&target), claim.nonce);
    let h = sha256d(&hdr);
    let need = self.claim_target(c, a, height).ok_or("anchor outside the window")?;
    if !U320::from_le32(&h).le(&need) {
      return Err("work above target");
    }
    if ledger.seen(&h) {
      return Err("solution already claimed");
    }
    Ok(h)
  }

  /// One transaction. Returns its event (SPEC §4, §6), or None when it touched no WORK.
  pub fn apply_tx(&self, c: &mut Counters, ledger: &mut impl Ledger, tx: &Tx, height: u64, block_claims: &mut u64, anchor: &AnchorLookup) -> Option<Value> {
    // A coinbase creates coins and spends nothing; the live index never passes one here, and neither may move WORK.
    if tx.coinbase {
      return None;
    }
    let held: u64 = tx.inputs.iter().map(|op| ledger.take(op)).sum();
    let outs = &tx.outputs;
    let n_out = outs.len();
    let first_plain = outs.iter().position(|s| !is_op_return(s));
    let mut alloc = vec![0u64; n_out];
    let mut burn: u128 = 0;
    let mut ev = Map::new();
    ev.insert("height".into(), json!(height));
    ev.insert("txid".into(), json!(tx.txid));
    let found = find_message(outs);
    let mut msg = Message::default();
    if let Some((_, body)) = found {
      let parsed = parse_message(body).and_then(|m| {
        let named = m.edicts.iter().map(|(o, _)| *o).chain(m.pointer).chain(m.claim.as_ref().map(|c| c.out as u64));
        for o in named {
          if o >= n_out as u64 {
            return Err("output index does not exist".to_string());
          }
        }
        Ok(m)
      });
      match parsed {
        Ok(m) => msg = m,
        Err(e) => {
          ev.insert("malformed".into(), json!(e));
        }
      }
    }
    if let Some(claim) = &msg.claim {
      let mut res = self.check_claim(c, ledger, claim, outs, height, anchor);
      if res.is_ok() && *block_claims >= self.p.max_per_block {
        res = Err("block already has the maximum number of claims");
      }
      match res {
        Ok(h) => {
          let amount = self.reward(c.claims);
          c.claims += 1;
          c.epoch_claims += 1;
          *block_claims += 1;
          ledger.mark_seen(h);
          c.minted += amount as u128;
          alloc[claim.out as usize] += amount;
          let mut disp = h;
          disp.reverse();
          ev.insert("claim".into(), json!({"valid": true, "amount": amount, "out": claim.out, "work_hash": hex::encode(disp)}));
        }
        Err(why) => {
          ev.insert("claim".into(), json!({"valid": false, "reason": why}));
        }
      }
    }
    let mut free = held;
    for (o, amount) in &msg.edicts {
      let moved = if *amount == 0 { free } else { (*amount).min(free) };
      alloc[*o as usize] += moved;
      free -= moved;
    }
    match msg.pointer.map(|p| p as usize).or(first_plain) {
      Some(dest) => alloc[dest] += free,
      None => burn += free as u128,
    }
    let mut out = Map::new();
    for (i, a) in alloc.iter().enumerate() {
      if *a == 0 {
        continue;
      }
      if is_op_return(&outs[i]) {
        burn += *a as u128;
      } else {
        ledger.add(&format!("{}:{i}", tx.txid), *a, tx.addresses.get(i).map_or("", String::as_str));
        out.insert(i.to_string(), json!(a));
      }
    }
    c.burned += burn;
    if held > 0 || found.is_some() || !out.is_empty() {
      ev.insert("in".into(), json!(held));
      ev.insert("out".into(), Value::Object(out));
      if burn > 0 {
        ev.insert("burned".into(), json!(burn as u64));
      }
      Some(Value::Object(ev))
    } else {
      None
    }
  }

  /// After the last transaction of block `h`: close the epoch if it ends here.
  pub fn end_block(&self, c: &mut Counters, h: u64) -> Option<Value> {
    c.height = h;
    // Below the launch height no epoch ends here (checked, so this can never underflow).
    let Some(since) = h.checked_add(1).and_then(|n| n.checked_sub(self.p.launch)) else {
      return None;
    };
    if since % self.p.epoch != 0 {
      return None;
    }
    let t = bits_to_target(*c.target_bits.last().unwrap());
    let scaled = t.mul_u64(self.p.epoch / self.p.blocks_per_claim).unwrap_or(U320([u64::MAX; 5])).div_u64(c.epoch_claims.max(1));
    let raw = scaled.max(t.shr(2)).min(t.shl(2)).min(self.p.max_target);
    let bits = target_to_bits(&rounded(&raw));
    c.target_bits.push(bits);
    let ev = json!({"height": h, "event": "epoch", "claims": c.epoch_claims, "next_bits": format!("{bits:08x}")});
    c.epoch_claims = 0;
    Some(ev)
  }
}
