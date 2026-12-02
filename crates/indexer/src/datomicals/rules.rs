//! The stateless Datomicals rules: script pushes and the committed lock (§4), payloads (§5), ids
//! (§6), bitwork (§8), names and rule patterns (§10), the transfer engine (§11), `mod` folding
//! (§12.1), the `0xD3` payment marker (§10.5), block fingerprints (§13), name status (§10.2, §10.4)
//! and container proofs (§10.7). A port of `reference/datomicals.py` (github.com/jonheaven/datomicals);
//! every function here gives what that file gives for the same input.

use std::collections::BTreeMap;

use ripemd::Ripemd160;
use sha2::{Digest, Sha256};

use super::cbor::{self, Value};

// ---------------------------------------------------------------------------
// Constants (spec §3)

pub const MARKER: &[u8] = b"atom";
/// Mainnet activation (§2). A spec constant: never configurable on mainnet.
pub const ACTIVATION_HEIGHT: u64 = 6_479_550;
pub const MAX_CONTINUATIONS: usize = 63;
pub const GENERAL_REVEAL_WINDOW: u64 = 1000;
pub const NAME_WINDOW: u64 = 30;
pub const SUBNAME_PAYMENT_WINDOW: u64 = 150;
pub const NAME_MIN_BITWORKC_PREFIX: usize = 4;
pub const RULES_DELAY: u64 = 1;
pub const DFT_MINT_AMOUNT_MIN: i128 = 100_000;
pub const DFT_MINT_AMOUNT_MAX: i128 = 1_000_000_000_000;
pub const DFT_MAX_MINTS_MAX: i128 = 21_000_000;
pub const DFT_PERPETUAL_MAX_MINTS_MAX: i128 = 100_000;
pub const DFT_MINT_HEIGHT_MAX: i128 = 100_000_000;
pub const MAX_SCRIPT_ELEMENT_SIZE: usize = 520;
pub const PAYMENT_CODE: u8 = 0xD3;
pub const PAYMENT_VERSION: u8 = 0x01;
pub const PAYMENT_KIND_SUBREALM: u8 = 0x70;
pub const PAYMENT_KIND_DMITEM: u8 = 0x64;

pub const OPS_ALL: [&str; 11] = ["nft", "ft", "dft", "dmt", "dat", "mod", "evt", "sl", "x", "y", "z"];
pub const OP_CONTINUATION: &str = "+";

const OP_0: u8 = 0x00;
const OP_PUSHDATA1: u8 = 0x4c;
const OP_PUSHDATA2: u8 = 0x4d;
const OP_PUSHDATA4: u8 = 0x4e;
const OP_1NEGATE: u8 = 0x4f;
const OP_1: u8 = 0x51;
const OP_16: u8 = 0x60;
const OP_RETURN: u8 = 0x6a;
const OP_EQUAL: u8 = 0x87;
const OP_EQUALVERIFY: u8 = 0x88;
const OP_HASH160: u8 = 0xa9;
const OP_CHECKSIGVERIFY: u8 = 0xad;

// ---------------------------------------------------------------------------
// Hashes

pub fn sha256(b: &[u8]) -> [u8; 32] {
  Sha256::digest(b).into()
}

pub fn sha256d(b: &[u8]) -> [u8; 32] {
  sha256(&sha256(b))
}

pub fn hash160(b: &[u8]) -> [u8; 20] {
  Ripemd160::digest(sha256(b)).into()
}

/// Display hex (what explorers print) of a hash held in internal byte order.
pub fn display_hex(internal: &[u8]) -> String {
  let mut b = internal.to_vec();
  b.reverse();
  hex::encode(b)
}

/// Internal byte order from display hex.
pub fn internal_of(display: &str) -> Option<[u8; 32]> {
  let mut b: [u8; 32] = hex::decode(display).ok()?.try_into().ok()?;
  b.reverse();
  Some(b)
}

// ---------------------------------------------------------------------------
// Script pushes

/// Minimal push of `data` (SCRIPT_VERIFY_MINIMALDATA), or None above 520 bytes.
pub fn push(data: &[u8]) -> Option<Vec<u8>> {
  let n = data.len();
  Some(match n {
    0 => vec![OP_0],
    1 if (1..=16).contains(&data[0]) => vec![OP_1 + data[0] - 1],
    1 if data[0] == 0x81 => vec![OP_1NEGATE],
    _ if n <= 75 => [&[n as u8][..], data].concat(),
    _ if n <= 255 => [&[OP_PUSHDATA1, n as u8][..], data].concat(),
    _ if n <= MAX_SCRIPT_ELEMENT_SIZE => [&[OP_PUSHDATA2][..], &(n as u16).to_le_bytes(), data].concat(),
    _ => return None,
  })
}

/// The data of every push, or None when the script is not push-only or any push is not minimal.
pub fn parse_pushes(script: &[u8]) -> Option<Vec<Vec<u8>>> {
  let mut out = Vec::new();
  let mut i = 0;
  while i < script.len() {
    let op = script[i];
    i += 1;
    let data = match op {
      OP_0 => Vec::new(),
      1..=75 => {
        let d = script.get(i..i + op as usize)?.to_vec();
        i += op as usize;
        d
      }
      OP_PUSHDATA1 => {
        let n = *script.get(i)? as usize;
        let d = script.get(i + 1..i + 1 + n)?.to_vec();
        i += 1 + n;
        d
      }
      OP_PUSHDATA2 => {
        let n = u16::from_le_bytes([*script.get(i)?, *script.get(i + 1)?]) as usize;
        let d = script.get(i + 2..i + 2 + n)?.to_vec();
        i += 2 + n;
        d
      }
      OP_PUSHDATA4 => return None,
      OP_1NEGATE => vec![0x81],
      OP_1..=OP_16 => vec![op - OP_1 + 1],
      _ => return None,
    };
    if data.len() > MAX_SCRIPT_ELEMENT_SIZE {
      return None; // above the 520-byte element limit: not a valid push
    }
    out.push(data);
  }
  // minimality: re-encode and compare
  let mut again = Vec::with_capacity(script.len());
  for d in &out {
    again.extend(push(d)?);
  }
  (again == script).then_some(out)
}

// ---------------------------------------------------------------------------
// Committed lock and envelope (§4)

fn literal_check(data: &[u8]) -> Option<Vec<u8>> {
  if data.len() <= 20 {
    let mut v = push(data)?;
    v.push(OP_EQUALVERIFY);
    Some(v)
  } else {
    let mut v = vec![OP_HASH160, 20];
    v.extend(hash160(data));
    v.push(OP_EQUALVERIFY);
    Some(v)
  }
}

/// The committed lock for `pushes` (§4.1), or None if the key is not compressed or the redeem
/// would pass 520 bytes.
pub fn build_committed_redeem(pubkey33: &[u8], pushes: &[Vec<u8>]) -> Option<Vec<u8>> {
  if pubkey33.len() != 33 || !matches!(pubkey33[0], 2 | 3) {
    return None;
  }
  let mut r = vec![33];
  r.extend(pubkey33);
  r.push(OP_CHECKSIGVERIFY);
  for p in pushes.iter().rev() {
    r.extend(literal_check(p)?);
  }
  r.push(OP_1);
  (r.len() <= MAX_SCRIPT_ELEMENT_SIZE).then_some(r)
}

/// Whether `redeem` is exactly the committed lock for these pushes, with any compressed key.
pub fn redeem_binds(redeem: &[u8], pushes: &[Vec<u8>]) -> bool {
  if redeem.len() < 36 || redeem[0] != 33 || !matches!(redeem[1], 2 | 3) || redeem[34] != OP_CHECKSIGVERIFY {
    return false;
  }
  build_committed_redeem(&redeem[1..34], pushes).is_some_and(|e| e == redeem)
}

pub fn p2sh_script(redeem: &[u8]) -> Vec<u8> {
  let mut s = vec![OP_HASH160, 20];
  s.extend(hash160(redeem));
  s.push(OP_EQUAL);
  s
}

#[derive(Debug, Clone, PartialEq)]
pub struct Envelope {
  pub op: String,
  pub chunks: Vec<Vec<u8>>,
  pub redeem: Vec<u8>,
}

/// §4.3 rules 1–3 on one scriptSig (rules 4 and 5 need the commit index).
pub fn parse_envelope(script_sig: &[u8]) -> Option<Envelope> {
  // cheap gate: every envelope starts with the 4-byte push "atom"
  if !script_sig.starts_with(&[4, b'a', b't', b'o', b'm']) {
    return None;
  }
  let pushes = parse_pushes(script_sig)?;
  if pushes.len() < 4 {
    return None;
  }
  let redeem = pushes[pushes.len() - 1].clone();
  let env = &pushes[..pushes.len() - 2];
  if env[0] != MARKER {
    return None;
  }
  let op = std::str::from_utf8(&env[1]).ok()?;
  if !OPS_ALL.contains(&op) && op != OP_CONTINUATION {
    return None;
  }
  if !redeem_binds(&redeem, env) {
    return None;
  }
  Some(Envelope { op: op.to_string(), chunks: env[2..].to_vec(), redeem })
}

// ---------------------------------------------------------------------------
// Payload (§5)

/// One item in the strict profile, a map, `args`/`meta`/`ctx`/`init` maps, no byte strings in
/// `meta`/`ctx`. An empty payload is the empty map.
pub fn decode_payload(payload: &[u8]) -> Result<Value, String> {
  if payload.is_empty() {
    return Ok(Value::Map(Vec::new()));
  }
  let v = cbor::decode(payload).map_err(|e| match e.0 {
    "trailing bytes after CBOR item" | "duplicate map key" => e.0.to_string(),
    other => format!("malformed CBOR: {other}"),
  })?;
  if !v.is_map() {
    return Err("payload is not a map".into());
  }
  for name in ["meta", "args", "ctx", "init"] {
    if let Some(x) = v.get(name)
      && !x.is_map()
    {
      return Err(format!("{name} is not a map"));
    }
  }
  for name in ["meta", "ctx"] {
    if v.get(name).is_some_and(Value::contains_bytes) {
      return Err(format!("{name} contains a byte string"));
    }
  }
  Ok(v)
}

// ---------------------------------------------------------------------------
// Ids (§6)

/// 36 bytes: commit txid in internal order, then the vout little-endian.
pub type Id36 = [u8; 36];

pub fn id36(commit_txid_internal: &[u8; 32], vout: u32) -> Id36 {
  let mut id = [0u8; 36];
  id[..32].copy_from_slice(commit_txid_internal);
  id[32..].copy_from_slice(&vout.to_le_bytes());
  id
}

pub fn compact_id(id: &Id36) -> String {
  format!("{}i{}", display_hex(&id[..32]), u32::from_le_bytes(id[32..].try_into().unwrap()))
}

/// `<64 lower-case hex>i<vout>`, vout 0..=100000 in decimal with no leading zeros.
pub fn parse_compact_id(s: &str) -> Option<Id36> {
  let (t, v) = (s.get(..64)?, s.get(64..)?);
  if !t.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) {
    return None;
  }
  let v = v.strip_prefix('i')?;
  if v.is_empty() || v.len() > 6 || !v.bytes().all(|c| c.is_ascii_digit()) || (v.len() > 1 && v.starts_with('0')) {
    return None;
  }
  let n: u32 = v.parse().ok()?;
  if n > 100_000 {
    return None;
  }
  Some(id36(&internal_of(t)?, n))
}

// ---------------------------------------------------------------------------
// Bitwork (§8)

/// `prefix[.ext]`: 1–64 lower-case hex digits, an extension of 1–2 ASCII digits worth 0..15, and
/// no extension above 0 after a 64-digit prefix.
pub fn parse_bitwork(s: &str) -> Option<(String, u32)> {
  if s.matches('.').count() > 1 {
    return None;
  }
  let (prefix, ext) = match s.split_once('.') {
    Some((p, e)) => (p, Some(e)),
    None => (s, None),
  };
  if prefix.is_empty() || prefix.len() > 64 || !prefix.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) {
    return None;
  }
  let mut e = 0;
  if let Some(ext) = ext {
    if ext.is_empty() || ext.len() > 2 || !ext.bytes().all(|c| c.is_ascii_digit()) {
      return None;
    }
    e = ext.parse().ok()?;
    if e > 15 || (e > 0 && prefix.len() == 64) {
      return None;
    }
  }
  Some((prefix.to_string(), e))
}

pub fn bitwork_matches(txid_display: &str, rule: &str) -> bool {
  let Some((prefix, ext)) = parse_bitwork(rule) else { return false };
  if !txid_display.starts_with(&prefix) {
    return false;
  }
  if ext == 0 {
    return true;
  }
  match txid_display.as_bytes().get(prefix.len()).and_then(|c| (*c as char).to_digit(16)) {
    Some(d) => d >= ext,
    None => false,
  }
}

fn padded(vec: &str) -> String {
  format!("{vec:0<32}")
}

/// Perpetual target (in sixteenths of a hex digit) to a bitwork string (§8.4).
pub fn bitwork_from_target(vec: &str, target: u128) -> String {
  let p = padded(vec);
  let (full, rem) = (target / 16, target % 16);
  let prefix = if full < 32 { &p[..full as usize] } else { &p[..] };
  if rem > 0 { format!("{prefix}.{rem}") } else { prefix.to_string() }
}

pub fn perpetual_expected_bitwork(vec: &str, mints_so_far: u64, max_mints: u64, inc: u64, start: u64) -> String {
  let target = start as u128 + (mints_so_far / max_mints.max(1)) as u128 * inc as u128;
  bitwork_from_target(vec, target)
}

/// The roll-over: the next longer prefix also passes (§8.4).
pub fn perpetual_next_bitwork(vec: &str, current: &str) -> String {
  let len = parse_bitwork(current).map(|(p, _)| p.len()).unwrap_or(0);
  let p = padded(vec);
  if len >= 31 { p } else { p[..len + 1].to_string() }
}

pub fn perpetual_txid_ok(txid_display: &str, vec: &str, mints_so_far: u64, max_mints: u64, inc: u64, start: u64) -> bool {
  let need = perpetual_expected_bitwork(vec, mints_so_far, max_mints, inc, start);
  bitwork_matches(txid_display, &need) || bitwork_matches(txid_display, &perpetual_next_bitwork(vec, &need))
}

pub fn bitwork_expected_tries(rule: &str) -> Option<f64> {
  let (prefix, ext) = parse_bitwork(rule)?;
  Some(16f64.powi(prefix.len() as i32) * 16.0 / (16 - ext) as f64)
}

// ---------------------------------------------------------------------------
// Names (§10.1)

fn name_char(c: u8) -> bool {
  c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'-'
}

pub fn valid_ticker(s: &str) -> bool {
  (1..=21).contains(&s.len()) && s.bytes().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit())
}

fn namebase(s: &str) -> bool {
  (1..=64).contains(&s.len()) && !s.starts_with('-') && !s.ends_with('-') && s.bytes().all(name_char)
}

pub fn valid_realm(s: &str) -> bool {
  namebase(s) && s.as_bytes()[0].is_ascii_lowercase()
}

/// Subrealm, container and container item names.
pub fn valid_subname(s: &str) -> bool {
  namebase(s)
}

// ---------------------------------------------------------------------------
// Rule patterns (§10.6)

#[derive(Debug, Clone)]
enum Atom {
  Lit(u8),
  Any,
  Set(Vec<(u8, u8)>),
}

impl Atom {
  fn hit(&self, c: u8) -> bool {
    match self {
      Atom::Lit(x) => *x == c,
      // Python `.` matches any character but a newline; names never hold one
      Atom::Any => c != b'\n',
      Atom::Set(r) => r.iter().any(|(lo, hi)| (*lo..=*hi).contains(&c)),
    }
  }
}

/// The pattern's atoms with their repeat bounds, or None when the pattern is not in the subset.
///
/// Validity follows `valid_rule_pattern` in the reference. A class is then read the way Python's
/// `re` reads it (left to right, `x-y` is a range when a character follows the `-`), and a pattern
/// whose class `re` would refuse (a reversed range such as `[z-a]` or `[a--]`) is not valid here:
/// the reference's validator accepts those, and its `rule_matches` then raises.
fn compile_pattern(p: &str) -> Option<Vec<(Atom, usize, usize)>> {
  if !(1..=100).contains(&p.len()) || !p.is_ascii() {
    return None;
  }
  let mut body = p.as_bytes();
  if body.first() == Some(&b'^') {
    body = &body[1..];
  }
  if body.last() == Some(&b'$') {
    body = &body[..body.len() - 1];
  }
  if body.is_empty() {
    return None;
  }
  let mut out = Vec::new();
  let mut i = 0;
  while i < body.len() {
    let atom = match body[i] {
      b'[' => {
        let close = body[i + 1..].iter().position(|c| *c == b']')? + i + 1;
        let inner = &body[i + 1..close];
        if inner.is_empty() || !inner.iter().all(|c| name_char(*c)) {
          return None;
        }
        let mut set = Vec::new();
        let mut j = 0;
        while j < inner.len() {
          let lo = inner[j];
          // `x-y` is a range when a character follows the `-`; a `-` before `]` is a literal
          if j + 2 < inner.len() && inner[j + 1] == b'-' {
            let hi = inner[j + 2];
            if hi < lo {
              return None;
            }
            set.push((lo, hi));
            j += 3;
          } else {
            set.push((lo, lo));
            j += 1;
          }
        }
        i = close + 1;
        Atom::Set(set)
      }
      b'.' => {
        i += 1;
        Atom::Any
      }
      c if name_char(c) => {
        i += 1;
        Atom::Lit(c)
      }
      _ => return None,
    };
    let (min, max) = match body.get(i) {
      Some(b'*') => {
        i += 1;
        (0, usize::MAX)
      }
      Some(b'+') => {
        i += 1;
        (1, usize::MAX)
      }
      Some(b'?') => {
        i += 1;
        (0, 1)
      }
      Some(b'{') => {
        let close = body[i..].iter().position(|c| *c == b'}')? + i;
        let inner = std::str::from_utf8(&body[i + 1..close]).ok()?;
        let (m, n) = match inner.split_once(',') {
          Some((m, n)) => (m, Some(n)),
          None => (inner, None),
        };
        let digits = |s: &str, lo: usize| (lo..=2).contains(&s.len()) && s.bytes().all(|c| c.is_ascii_digit());
        if !digits(m, 1) || n.is_some_and(|n| !digits(n, 0)) {
          return None;
        }
        let m: usize = m.parse().ok()?;
        let n: usize = match n {
          None => m,
          Some("") => usize::MAX,
          Some(n) => n.parse().ok()?,
        };
        if n < m {
          return None;
        }
        i = close + 1;
        (m, n)
      }
      _ => (1, 1),
    };
    out.push((atom, min, max));
  }
  Some(out)
}

pub fn valid_rule_pattern(p: &str) -> bool {
  compile_pattern(p).is_some()
}

/// Full match of `name` against a valid pattern.
pub fn rule_matches(p: &str, name: &str) -> bool {
  let Some(atoms) = compile_pattern(p) else { return false };
  let s = name.as_bytes();
  // reach[pos]: the name's first pos characters are matched by the atoms so far
  let mut reach = vec![false; s.len() + 1];
  reach[0] = true;
  for (atom, min, max) in &atoms {
    let mut next = vec![false; s.len() + 1];
    for start in 0..=s.len() {
      if !reach[start] {
        continue;
      }
      let mut k = 0;
      loop {
        if k >= *min {
          next[start + k] = true;
        }
        if k == *max || start + k >= s.len() || !atom.hit(s[start + k]) {
          break;
        }
        k += 1;
      }
    }
    reach = next;
  }
  reach[s.len()]
}

// ---------------------------------------------------------------------------
// Transfers (§11)

pub fn is_op_return(script: &[u8]) -> bool {
  script.first() == Some(&OP_RETURN) || script.starts_with(&[0x00, OP_RETURN])
}

#[derive(Debug, Clone)]
pub struct TxOut {
  pub value: u64,
  pub script: Vec<u8>,
}

/// One atomical on a spent input; `units` = what it carries there (1 for an NFT).
#[derive(Debug, Clone)]
pub struct Held {
  pub id: Id36,
  pub nft: bool,
  pub units: u128,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct TransferResult {
  pub outputs: BTreeMap<usize, BTreeMap<Id36, u128>>,
  pub burned: BTreeMap<Id36, u128>,
  pub sealed: Vec<Id36>,
}

impl TransferResult {
  fn add(&mut self, i: usize, id: Id36, units: u128) {
    if units == 0 {
      return;
    }
    *self.outputs.entry(i).or_default().entry(id).or_default() += units;
  }
}

/// An output key in a `z` map: a decimal of at most 5 digits with no leading zero.
fn out_key(k: &str) -> Option<usize> {
  if k.is_empty() || k.len() > 5 || !k.bytes().all(|c| c.is_ascii_digit()) || (k.len() > 1 && k.starts_with('0')) {
    return None;
  }
  k.parse().ok()
}

fn pos_int(v: &Value) -> Option<u128> {
  match v.int() {
    Some(n) if n > 0 => Some(n as u128),
    _ => None,
  }
}

fn assign_from(total: u128, outs: &[TxOut], start: usize) -> (Vec<(usize, u128)>, u128) {
  let (mut got, mut remaining) = (Vec::new(), total);
  for (i, o) in outs.iter().enumerate().skip(start) {
    if remaining == 0 {
      break;
    }
    if is_op_return(&o.script) {
      continue;
    }
    let take = (o.value as u128).min(remaining);
    got.push((i, take));
    remaining -= take;
  }
  (got, remaining)
}

/// Where the atomicals on the spent inputs go (§11). `inputs` maps input index to what it held;
/// `op`/`payload` are the input-0 operation when it is `x`, `y`, `z` or `sl`.
pub fn transfer(inputs: &BTreeMap<usize, Vec<Held>>, outs: &[TxOut], op: Option<&str>, payload: Option<&Value>) -> TransferResult {
  let mut res = TransferResult::default();
  let empty = Value::Map(Vec::new());
  let payload = payload.unwrap_or(&empty);
  let spec_of = |id: &Id36| payload.get(&compact_id(id));
  let usable = |i: usize| i < outs.len() && !is_op_return(&outs[i].script);
  let mut ft_totals: BTreeMap<Id36, u128> = BTreeMap::new();
  for hs in inputs.values() {
    for h in hs.iter().filter(|h| !h.nft) {
      *ft_totals.entry(h.id).or_default() += h.units;
    }
  }
  let nft_inputs: Vec<Vec<Id36>> = inputs
    .values()
    .map(|hs| {
      let mut v: Vec<Id36> = hs.iter().filter(|h| h.nft).map(|h| h.id).collect();
      v.sort();
      v
    })
    .filter(|v| !v.is_empty())
    .collect();

  // NFTs (§11.1, §11.2)
  match op {
    Some("sl") => {
      for l in &nft_inputs {
        res.sealed.extend(l.iter().copied());
      }
    }
    Some("x") => {
      let mut all: Vec<Id36> = nft_inputs.iter().flatten().copied().collect();
      all.sort();
      all.dedup();
      for (n, id) in all.into_iter().enumerate() {
        res.add(if usable(n) { n } else { 0 }, id, 1);
      }
    }
    Some("z") => {
      for l in &nft_inputs {
        for id in l {
          let Some(Value::Map(spec)) = spec_of(id) else { continue };
          let targets: Vec<usize> = spec
            .iter()
            .filter_map(|(k, v)| {
              let ki = out_key(k)?;
              (pos_int(v).is_some() && usable(ki)).then_some(ki)
            })
            .collect();
          if let Some(first) = targets.first() {
            // more than one entry in the map (whatever the values) -> output 0
            res.add(if spec.len() > 1 { 0 } else { *first }, *id, 1);
          }
        }
      }
    }
    _ => {
      for (n, l) in nft_inputs.iter().enumerate() {
        let mut target = if op == Some("y") { 0 } else { n };
        if !usable(target) {
          target = 0;
        }
        for id in l {
          res.add(target, *id, 1);
        }
      }
    }
  }
  // an NFT routed to output 0 when output 0 is unusable is burned
  if !usable(0) {
    res.outputs.remove(&0);
  }
  for id in nft_inputs.iter().flatten() {
    let placed = res.outputs.values().any(|o| o.contains_key(id));
    if !placed && !res.sealed.contains(id) {
      res.burned.insert(*id, 1);
    }
  }

  // FTs (§11.3, §11.4): order by first input holding them, then by id
  let mut order: Vec<Id36> = Vec::new();
  for hs in inputs.values() {
    let mut here: Vec<Id36> = hs.iter().filter(|h| !h.nft).map(|h| h.id).collect();
    here.sort();
    here.dedup();
    for id in here {
      if !order.contains(&id) {
        order.push(id);
      }
    }
  }
  if order.is_empty() {
    return res;
  }
  let mut by_id = order.clone();
  by_id.sort();
  match op {
    Some("y") => {
      for id in &by_id {
        let skip = match spec_of(id).and_then(Value::int) {
          Some(n) if n >= 0 => n as u128,
          _ => 0,
        };
        let (mut skipped, mut start) = (0u128, outs.len());
        for (i, o) in outs.iter().enumerate() {
          if is_op_return(&o.script) {
            continue;
          }
          if skipped >= skip {
            start = i;
            break;
          }
          skipped += o.value as u128;
        }
        let (got, _) = assign_from(ft_totals[id], outs, start);
        for (i, u) in got {
          res.add(i, *id, u);
        }
      }
    }
    Some("z") => {
      for id in &by_id {
        let mut remaining = ft_totals[id];
        let Some(Value::Map(spec)) = spec_of(id) else { continue };
        for i in 0..outs.len() {
          if remaining == 0 {
            break;
          }
          // the last entry naming this output wins, as a Python dict loop would leave it
          let v = spec.iter().filter(|(k, _)| out_key(k) == Some(i)).map(|(_, v)| v).last();
          let Some(want) = v.and_then(pos_int) else { continue };
          if !usable(i) {
            continue;
          }
          let take = want.min(outs[i].value as u128).min(remaining);
          res.add(i, *id, take);
          remaining -= take;
        }
      }
    }
    _ => {
      // regular (also x, mod, evt, mints, no op)
      let mut plan: Vec<(Id36, Vec<(usize, u128)>)> = Vec::new();
      let mut start = 0;
      let mut fallback = false;
      for id in &order {
        let (got, _) = assign_from(ft_totals[id], outs, start);
        let Some(last) = got.last() else {
          fallback = true;
          break;
        };
        start = last.0 + 1;
        plan.push((*id, got));
      }
      if fallback {
        plan = order.iter().map(|id| (*id, assign_from(ft_totals[id], outs, 0).0)).collect();
      }
      for (id, got) in plan {
        for (i, u) in got {
          res.add(i, id, u);
        }
      }
    }
  }
  for (id, total) in &ft_totals {
    let out: u128 = res.outputs.values().map(|o| o.get(id).copied().unwrap_or(0)).sum();
    if out < *total {
      res.burned.insert(*id, total - out);
    }
  }
  res
}

// ---------------------------------------------------------------------------
// Dynamic state (§12.1)

fn apply_set(cur: &mut Vec<(String, Value)>, upd: &Value, top: bool) {
  let Value::Map(upd) = upd else { return };
  for (k, v) in upd {
    if k == "$a" || (top && k == "args") {
      continue;
    }
    match cur.iter_mut().find(|(x, _)| x == k) {
      None => cur.push((k.clone(), v.clone())),
      Some((_, c)) => {
        if c.falsy() || !c.is_map() {
          *c = v.clone();
        } else if let Value::Map(inner) = c {
          apply_set(inner, v, false);
        }
      }
    }
  }
}

fn apply_delete(cur: &mut Vec<(String, Value)>, upd: &Value, top: bool) {
  let Value::Map(upd) = upd else { return };
  for (k, v) in upd {
    if k == "$a" || (top && k == "args") {
      continue;
    }
    if *v == Value::Bool(true) {
      cur.retain(|(x, _)| x != k);
    } else if v.is_map()
      && let Some((_, Value::Map(inner))) = cur.iter_mut().find(|(x, _)| x == k)
    {
      apply_delete(inner, v, false);
    }
  }
}

/// The latest state from updates in chain order, oldest first.
pub fn fold_state<'a>(updates: impl IntoIterator<Item = &'a Value>) -> Value {
  let mut state: Vec<(String, Value)> = Vec::new();
  for u in updates {
    if u.get("$a").and_then(Value::int) == Some(1) {
      apply_delete(&mut state, u, true);
    } else {
      apply_set(&mut state, u, true);
    }
  }
  Value::Map(state)
}

// ---------------------------------------------------------------------------
// Payment marker (§10.5)

pub fn payment_marker_script(kind: u8, id: &Id36) -> Vec<u8> {
  let mut s = vec![OP_RETURN, 39, PAYMENT_CODE, PAYMENT_VERSION, kind];
  s.extend(id);
  s
}

/// `6a 27 d3 01 <kind> <id36>`: ("subrealm" | "dmitem", id).
pub fn parse_payment_marker(script: &[u8]) -> Option<(&'static str, Id36)> {
  if script.len() != 41 || script[0] != OP_RETURN || script[1] != 39 || script[2] != PAYMENT_CODE || script[3] != PAYMENT_VERSION {
    return None;
  }
  let kind = match script[4] {
    PAYMENT_KIND_SUBREALM => "subrealm",
    PAYMENT_KIND_DMITEM => "dmitem",
    _ => return None,
  };
  Some((kind, script[5..].try_into().unwrap()))
}

// ---------------------------------------------------------------------------
// Block fingerprint (§13)

/// sha256d(block hash ‖ previous fingerprint ‖ txids), all in internal byte order. As the
/// reference computes it, the txids count at the activation block too.
pub fn block_fingerprint(block_hash_internal: &[u8; 32], prev: Option<&[u8; 32]>, txids_internal: &[[u8; 32]]) -> [u8; 32] {
  let mut data = block_hash_internal.to_vec();
  if let Some(p) = prev {
    data.extend(p);
  }
  for t in txids_internal {
    data.extend(t);
  }
  sha256d(&data)
}

// ---------------------------------------------------------------------------
// Name status (§10.2, §10.4)

/// A claim's place in commit order.
pub type CommitKey = (u64, u32, u32);

/// Candidates in commit order -> (status, leading id).
pub fn name_status(candidates: &[(CommitKey, Id36)], height: u64) -> Option<(&'static str, Id36)> {
  let (k, id) = candidates.iter().min()?;
  Some((if k.0 + NAME_WINDOW <= height { "verified" } else { "pending" }, *id))
}

/// Candidates (commit key, id, paid by `height`) -> (status, id).
pub fn subname_status(candidates: &[(CommitKey, Id36, bool)], height: u64) -> Option<(&'static str, Id36)> {
  let mut c = candidates.to_vec();
  c.sort();
  for (n, (k, id, paid)) in c.iter().enumerate() {
    let age = height as i128 - k.0 as i128;
    if age >= SUBNAME_PAYMENT_WINDOW as i128 {
      if *paid {
        return Some(("verified", *id));
      }
      continue;
    }
    if *paid {
      if age >= NAME_WINDOW as i128 {
        return Some((if n == 0 { "verified" } else { "pending_previous_candidate_payment" }, *id));
      }
      return Some(("pending", *id));
    }
    return Some((if age >= NAME_WINDOW as i128 { "pending_awaiting_payment" } else { "pending" }, *id));
  }
  None
}

// ---------------------------------------------------------------------------
// Container items (§10.7)

pub fn dmitem_leaf(name: &str, bitworkc: Option<&str>, bitworkr: Option<&str>, main: &str, main_bytes: &[u8]) -> [u8; 32] {
  let s = format!("{name}:{}:{}:{main}:{}", bitworkc.unwrap_or("any"), bitworkr.unwrap_or("any"), hex::encode(sha256d(main_bytes)));
  sha256(s.as_bytes())
}

fn proof_steps(proof: &Value) -> Option<Vec<(bool, [u8; 32])>> {
  let Value::Array(items) = proof else { return None };
  if items.is_empty() {
    return None;
  }
  items
    .iter()
    .map(|it| {
      let Some(Value::Bool(p)) = it.get("p") else { return None };
      let d = it.get("d")?.text()?;
      if d.len() != 64 || !d.bytes().all(|c| c.is_ascii_hexdigit()) {
        return None;
      }
      Some((*p, hex::decode(d).ok()?.try_into().ok()?))
    })
    .collect()
}

pub fn merkle_root_from_proof(leaf: [u8; 32], steps: &[(bool, [u8; 32])]) -> [u8; 32] {
  let mut h = leaf;
  for (p, d) in steps {
    h = if *p { sha256(&[&h[..], &d[..]].concat()) } else { sha256(&[&d[..], &h[..]].concat()) };
  }
  h
}

/// Tries the four leaf forms (any/any, c/any, any/r, c/r); returns the pair the container
/// committed to.
pub fn verify_dmitem(root_hex: &str, name: &str, bitworkc: Option<&str>, bitworkr: Option<&str>, main: &str, main_bytes: &[u8], proof: &Value) -> Option<(String, String)> {
  let steps = proof_steps(proof)?;
  if !valid_subname(name) || main_bytes.is_empty() {
    return None;
  }
  let mut combos: Vec<(Option<&str>, Option<&str>)> = vec![(None, None)];
  if bitworkc.is_some() {
    combos.push((bitworkc, None));
  }
  if bitworkr.is_some() {
    combos.push((None, bitworkr));
  }
  if bitworkc.is_some() && bitworkr.is_some() {
    combos.push((bitworkc, bitworkr));
  }
  for (c, r) in combos {
    if hex::encode(merkle_root_from_proof(dmitem_leaf(name, c, r, main, main_bytes), &steps)) == root_hex {
      return Some((c.unwrap_or("any").to_string(), r.unwrap_or("any").to_string()));
    }
  }
  None
}
