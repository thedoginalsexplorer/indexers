use super::core::*;

#[test]
fn mainnet_supply_is_one_billion_work() {
  let p = Params::mainnet(1000);
  let rules = Rules { p: &p };
  assert_eq!((p.reward, p.halving), (2_500 * 100_000_000, 200_000));
  assert_eq!(p.pool_early_height, 6_505_500, "token pools open early from block 6,505,500");
  // the reward of the first claim of each era, and that it halves exactly at the boundary
  assert_eq!(rules.reward(0), 2_500 * 100_000_000);
  assert_eq!(rules.reward(199_999), 2_500 * 100_000_000);
  assert_eq!(rules.reward(200_000), 1_250 * 100_000_000);
  assert_eq!(rules.reward(400_000), 625 * 100_000_000);
  // the whole series: just under 1,000,000,000 WORK, like Bitcoin's 21M
  let mut total: u128 = 0;
  let mut era = 0u64;
  while rules.reward(era * p.halving) > 0 {
    total += rules.reward(era * p.halving) as u128 * p.halving as u128;
    era += 1;
  }
  assert_eq!(era, 38);
  assert_eq!(total, 99_999_999_997_400_000);
  assert!(total <= 1_000_000_000 * 100_000_000);
  assert_eq!(rules.reward(38 * p.halving), 0);
  // deploy costs are claim rewards: 10 / 5 / 1 / 1/2 / 1/10
  let costs: Vec<u64> = [1, 2, 3, 4, 5, 12].iter().map(|&n| super::multi::deploy_cost(n, p.reward) / 100_000_000).collect();
  assert_eq!(costs, vec![25_000, 12_500, 2_500, 1_250, 250, 250]);
}

#[test]
fn mainnet_aims_for_one_claim_every_ten_blocks() {
  let p = Params::mainnet(1000);
  assert_eq!((p.epoch, p.blocks_per_claim, p.epoch % p.blocks_per_claim), (720, 10, 0));
  assert_eq!(target_to_bits(&p.start_target), target_to_bits(&diff1().div_u64(1_000_000)));
  let rules = Rules { p: &p };
  let run = |claims: u64| {
    let mut c = Counters::new(&p);
    c.epoch_claims = claims;
    for h in p.launch..p.launch + p.epoch {
      rules.end_block(&mut c, h);
    }
    bits_to_target(c.target_bits[1])
  };
  let t0 = bits_to_target(c0_bits(&p));
  // 72 claims in 720 blocks is on target: unchanged
  assert_eq!(run(72), t0);
  // 144 claims: twice as hard (target halves, within compact rounding)
  let half = run(144);
  assert!(half.le(&t0.shr(1)) && t0.shr(1).shr(1).lt(&half));
  // none at all: at most 4x easier
  assert_eq!(target_to_bits(&run(0)), target_to_bits(&t0.shl(2)));
  // 720 claims (one a block): at most 4x harder
  assert_eq!(target_to_bits(&run(720)), target_to_bits(&t0.shr(2)));
}

fn c0_bits(p: &Params) -> u32 {
  Counters::new(p).target_bits[0]
}

#[test]
fn compact_bits_match_the_reference() {
  assert_eq!(target_to_bits(&diff1()), 0x1d00ffff);
  assert_eq!(target_to_bits(&diff1().div_u64(100_000)), 0x1b00a7c5);
  assert_eq!(target_to_bits(&U320::one_shl(244)), 0x1f100000);
  for bits in [0x1d00ffffu32, 0x1b00a7c5, 0x1f100000, 0x207fffff, 0x1e1387ec] {
    assert_eq!(target_to_bits(&bits_to_target(bits)), bits);
  }
  let t = U320::one_shl(236);
  assert_eq!(t.mul_u64(20).unwrap().div_u64(20), t);
  assert!(t.shr(2).lt(&t) && t.lt(&t.shl(2)));
}

#[test]
fn spec_worked_example() {
  // SPEC §7: anchor 6,502,600, dummy P2PKH payout of twenty 0x11 bytes, bits 1f100000.
  let pre = preimage(Network::Mainnet, 0, &[0x11; 20], &[0, 0, 0, 1], &[0, 0, 0, 0]);
  assert_eq!(hex::encode(&pre), "4450570101001111111111111111111111111111111111111111000000010000000000");
  let root = sha256d(&pre);
  assert_eq!(hex::encode(root), "d23219532f658c247874978066206613cf52bd1858edbd089de51a0342512df1");
  let mut anchor: [u8; 32] = hex::decode("4d6ed106c2e982b2d98ebf005b2efe6785b129c60ba42bedcac14855e643c1a1").unwrap().try_into().unwrap();
  anchor.reverse();
  let hdr = header(0x2000_0000, &anchor, &root, 1797532282, 0x1f100000, 2136);
  let mut h = sha256d(&hdr);
  assert!(U320::from_le32(&h).le(&bits_to_target(0x1f100000)));
  h.reverse();
  assert_eq!(hex::encode(h), "000c08c1f50b8cfce879ff304141716e80fdbd514e914160595b9d089db7ad2e");
  let claim = hex::decode("6a1e44505701010100000020c83863007a2a246b000000010000000058080000").unwrap();
  let outs = [claim];
  let (_, body) = find_message(&outs).unwrap();
  let m = parse_message(body).unwrap();
  assert_eq!(m.claim, Some(Claim { out: 1, version: 0x2000_0000, anchor: 6_502_600, time: 1797532282, en1: [0, 0, 0, 1], en2: [0; 4], nonce: 2136 }));
}

#[test]
fn malformed_messages_are_named() {
  let e = |b: &[u8]| parse_message(b).unwrap_err();
  assert_eq!(e(&[9]), "unknown section 9");
  assert_eq!(e(&[2, 0x80]), "truncated varint");
  assert_eq!(e(&[2, 0x80, 0x00, 1]), "non-minimal varint");
  assert_eq!(e(&[3, 1, 3, 1]), "second POINTER");
  assert_eq!(e(&[1, 0, 0]), "truncated CLAIM");
  assert_eq!(e(&[2, 1, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f]), "varint above 2^64-1");
  assert_eq!(parse_message(&[2, 1, 0, 3, 2]).unwrap().edicts, vec![(1, 0)]);
  // Only an exact single push counts as a message.
  assert!(find_message(&[hex::decode("6a0444505701").unwrap()]).is_some());
  assert!(find_message(&[hex::decode("6a044450570100").unwrap()]).is_none());
  assert!(find_message(&[hex::decode("6a0444505702").unwrap()]).is_none());
}

/// Replays a regtest chain exported by `github.com/thedoginalsexplorer/dogepow/regtest/export_fixture.py` and checks every
/// event, the counters and every balance against the reference indexer's.
///   DOGEPOW_FIXTURE=<dir> cargo test -p dogeord-indexer --lib dogepow::tests::regtest_replay -- --ignored --nocapture
#[test]
#[ignore]
fn regtest_replay() {
  use serde_json::Value;
  let dir = std::env::var("DOGEPOW_FIXTURE").expect("set DOGEPOW_FIXTURE");
  let chain: Value = serde_json::from_str(&std::fs::read_to_string(format!("{dir}/chain.json")).unwrap()).unwrap();
  let want: Value = serde_json::from_str(&std::fs::read_to_string(format!("{dir}/expected.json")).unwrap()).unwrap();
  let launch = chain["launch"].as_u64().unwrap();
  let p = Params::regtest(launch);
  let rules = Rules { p: &p };
  let anchors = chain["anchors"].as_object().unwrap();
  let lookup = |h: u64| {
    let a = anchors.get(&h.to_string())?;
    let mut hash: [u8; 32] = hex::decode(a["hash"].as_str()?).ok()?.try_into().ok()?;
    hash.reverse();
    Some((hash, a["time"].as_u64()? as u32))
  };
  let mut c = Counters::new(&p);
  let mut ledger = MemLedger::default();
  let mut events = Vec::new();
  for b in chain["blocks"].as_array().unwrap() {
    let h = b["height"].as_u64().unwrap();
    let mut block_claims = 0;
    for t in b["tx"].as_array().unwrap() {
      if t["coinbase"].as_bool().unwrap() {
        continue;
      }
      let tx = Tx {
        txid: t["txid"].as_str().unwrap(),
        coinbase: false,
        inputs: t["inputs"].as_array().unwrap().iter().map(|v| v.as_str().unwrap().to_string()).collect(),
        outputs: t["outputs"].as_array().unwrap().iter().map(|v| hex::decode(v.as_str().unwrap()).unwrap()).collect(),
        addresses: Vec::new(),
      };
      events.extend(rules.apply_tx(&mut c, &mut ledger, &tx, h, &mut block_claims, &lookup));
    }
    events.extend(rules.end_block(&mut c, h));
  }
  let want_events = want["events"].as_array().unwrap();
  assert_eq!(events.len(), want_events.len(), "event count");
  for (i, (got, exp)) in events.iter().zip(want_events).enumerate() {
    assert_eq!(got, exp, "event {i} differs");
  }
  let s = &want["summary"];
  assert_eq!(c.claims, s["claims"].as_u64().unwrap());
  assert_eq!(c.minted, s["minted"].as_u64().unwrap() as u128);
  assert_eq!(c.burned, s["burned"].as_u64().unwrap() as u128);
  assert_eq!(format!("{:08x}", c.target_bits.last().unwrap()), s["next_bits"].as_str().unwrap());
  let want_bal: std::collections::HashMap<String, u64> =
    want["balances"].as_object().unwrap().iter().map(|(k, v)| (k.clone(), v.as_u64().unwrap())).collect();
  assert_eq!(ledger.balances, want_bal, "balances");
  println!("replayed {} blocks: {} events, {} claims, {} minted, {} burned — identical to the reference",
           chain["blocks"].as_array().unwrap().len(), events.len(), c.claims, c.minted, c.burned);
}

/// The live index's storage path on the same fixture (raw `getblock <hash> 2` blocks in
/// raw_blocks.json): every balance must match the reference, and taking back the last blocks then
/// applying them again (a reorg to the same chain) must land on the same state.
#[test]
#[ignore]
fn regtest_live_store_and_undo() {
  use super::live::{self, Trees};
  use serde_json::Value;
  let dir = std::env::var("DOGEPOW_FIXTURE").expect("set DOGEPOW_FIXTURE");
  let blocks: Vec<crate::RpcBlock> = serde_json::from_str(&std::fs::read_to_string(format!("{dir}/raw_blocks.json")).unwrap()).unwrap();
  let want: Value = serde_json::from_str(&std::fs::read_to_string(format!("{dir}/expected.json")).unwrap()).unwrap();
  let launch: u64 = serde_json::from_str::<Value>(&std::fs::read_to_string(format!("{dir}/chain.json")).unwrap()).unwrap()["launch"].as_u64().unwrap();
  let db = crate::store::Db::temporary().unwrap();
  let t = Trees::open(&db).unwrap();
  let p = Params::regtest(launch);
  let mut c = Counters::new(&p);
  let mut hashes = std::collections::VecDeque::new();
  let snapshot = |t: &Trees| {
    let mut all = Vec::new();
    for tree in [&t.bal, &t.addr, &t.seen, &t.ev, &t.tx, &t.meta] {
      tree.for_each_from(b"", |k, v| {
        if !k.starts_with(b"undo:") {
          all.push((k.to_vec(), v.to_vec()));
        }
        Ok(true)
      }).unwrap();
    }
    all
  };
  let mut h = launch;
  for b in &blocks {
    live::index_block(&t, &p, &mut c, &mut hashes, h, b).unwrap();
    h += 1;
  }
  let mut got = std::collections::HashMap::new();
  t.bal.for_each_from(b"", |k, v| {
    got.insert(String::from_utf8(k.to_vec()).unwrap(), u64::from_be_bytes(v[..8].try_into().unwrap()));
    Ok(true)
  }).unwrap();
  let want_bal: std::collections::HashMap<String, u64> =
    want["balances"].as_object().unwrap().iter().map(|(k, v)| (k.clone(), v.as_u64().unwrap())).collect();
  assert_eq!(got, want_bal, "store balances");
  assert_eq!(c.claims, want["summary"]["claims"].as_u64().unwrap());
  // anchors kept in the store: exactly the blocks the next block may still anchor to
  let last = h - 1;
  let mut kept = Vec::new();
  t.meta.for_each_from(b"anchor:", |k, v| {
    if !k.starts_with(b"anchor:") {
      return Ok(false);
    }
    assert_eq!(v.len(), 36, "anchor value is hash + time");
    kept.push(u64::from_be_bytes(k[7..15].try_into().unwrap()));
    Ok(true)
  }).unwrap();
  let first = (last + 1).saturating_sub(p.anchor_window).max(launch);
  assert_eq!(kept, (first..=last).collect::<Vec<_>>(), "anchors kept");
  let before = snapshot(&t);

  let back = 8.min(blocks.len() as u64);
  for i in 0..back {
    live::undo_block(&t, h - 1 - i).unwrap();
  }
  let mut c2 = live::load_counters(&t).unwrap().unwrap();
  assert_eq!(c2.height, h - 1 - back);
  let mut hashes2: std::collections::VecDeque<(u64, String, u32)> = serde_json::from_slice(&t.meta.get(b"hashes").unwrap().unwrap()).unwrap();
  for (i, b) in blocks[blocks.len() - back as usize..].iter().enumerate() {
    live::index_block(&t, &p, &mut c2, &mut hashes2, h - back + i as u64, b).unwrap();
  }
  assert_eq!(snapshot(&t), before, "undo then redo gives the same state");
  println!("live store: {} blocks, {} claims, balances match the reference; {back} blocks undone and redone identically", blocks.len(), c.claims);
}

// ---------- hardening (2026-12-18) ----------

#[test]
fn u320_ordering_follows_the_value_across_limbs() {
  let lo = U320::from_u64(5);
  let hi_limb = U320::one_shl(64); // limb 1 = 1, limb 0 = 0: larger, though its lowest limb is smaller
  assert!(lo < hi_limb && hi_limb > lo && lo <= hi_limb && hi_limb >= lo);
  assert!(lo.lt(&hi_limb) && !hi_limb.le(&lo));
  let top = U320::one_shl(256);
  let below = U320::one_shl(255);
  assert!(below < top && top > below);
  assert_eq!(std::cmp::min(lo, hi_limb), lo);
  assert_eq!(std::cmp::max(lo, hi_limb), hi_limb);
  assert_eq!(lo.min(hi_limb), lo);
  assert_eq!(hi_limb.max(lo), hi_limb);
  let mut v = vec![top, lo, below, hi_limb, U320::default()];
  v.sort();
  assert_eq!(v, vec![U320::default(), lo, hi_limb, below, top]);
  assert_eq!(lo.cmp(&lo), std::cmp::Ordering::Equal);
  // the difficulty-1 target and a start target keep their order
  assert!(diff1().div_u64(1_000_000) < diff1());
}

fn p2pkh(h160: u8) -> Vec<u8> {
  let mut s = vec![0x76, 0xA9, 0x14];
  s.extend_from_slice(&[h160; 20]);
  s.extend_from_slice(&[0x88, 0xAC]);
  s
}

#[test]
fn coinbase_transactions_never_move_work() {
  let p = Params::regtest(200);
  let rules = Rules { p: &p };
  let mut ledger = MemLedger::default();
  ledger.balances.insert("aa:0".into(), 500);
  let tx = |coinbase: bool| Tx {
    txid: "bb",
    coinbase,
    inputs: vec!["aa:0".into()],
    outputs: vec![p2pkh(1)],
    addresses: vec!["mAddr".into()],
  };
  let no_anchor = |_: u64| None;
  let mut c = Counters::new(&p);
  let mut block_claims = 0;
  // the same transaction moves the WORK when it is not a coinbase ...
  let mut probe = ledger.clone();
  assert!(rules.apply_tx(&mut c, &mut probe, &tx(false), 200, &mut block_claims, &no_anchor).is_some());
  assert_eq!(probe.balances.get("bb:0"), Some(&500));
  // ... and is ignored entirely as a coinbase
  let before = ledger.balances.clone();
  assert_eq!(rules.apply_tx(&mut c, &mut ledger, &tx(true), 200, &mut block_claims, &no_anchor), None);
  assert_eq!(ledger.balances, before);
  assert_eq!((c.claims, block_claims), (0, 0));
}

#[test]
fn end_block_below_launch_never_ends_an_epoch() {
  for launch in [1u64, 200] {
    let p = Params::regtest(launch);
    let rules = Rules { p: &p };
    let mut c = Counters::new(&p);
    let bits = c.target_bits.clone();
    for h in 0..launch.saturating_sub(1) {
      assert_eq!(rules.end_block(&mut c, h), None, "height {h} below launch {launch}");
      assert_eq!(c.target_bits, bits);
    }
    // the last block of epoch 0 still closes it, as before
    let mut c = Counters::new(&p);
    assert!(rules.end_block(&mut c, launch + p.epoch - 1).is_some());
  }
}

#[test]
fn store_reads_and_deep_reorgs_fail_loudly() {
  use super::live::{self, Trees};
  let db = crate::store::Db::temporary().unwrap();
  let t = Trees::open(&db).unwrap();
  let p = Params::regtest(200);
  let mut c = Counters::new(&p);
  let mut hashes = std::collections::VecDeque::new();
  // a block with no undo stored (as after a reorg deeper than KEEP) is reported, and nothing changes
  let cb = serde_json::json!({"txid": "00", "vin": [{"coinbase": "00"}], "vout": []});
  for h in 200..203u64 {
    let b: crate::RpcBlock = serde_json::from_value(serde_json::json!({
      "hash": format!("{:064x}", h), "height": h, "time": 1_700_000_000u64 + h, "tx": [cb.clone()]
    }))
    .unwrap();
    live::index_block(&t, &p, &mut c, &mut hashes, h, &b).unwrap();
  }
  for h in 200..203u64 {
    assert!(live::undo_missing(&t, h).unwrap().is_none(), "undo for {h} is stored");
  }
  let why = live::undo_missing(&t, 150).unwrap().expect("no undo for a block long gone");
  assert!(why.contains("deeper than"), "{why}");
  // taking the last block back still works and restores the height before it
  live::undo_block(&t, 202).unwrap();
  assert_eq!(live::load_counters(&t).unwrap().unwrap().height, 201);
  assert!(live::undo_missing(&t, 202).unwrap().is_some(), "its undo is used up");
}

#[test]
fn tip_check_spots_a_replaced_tip() {
  use super::live::tip_replaced;
  let hashes: std::collections::VecDeque<(u64, String, u32)> = [(9, "aa".to_string(), 0), (10, "bb".to_string(), 0)].into();
  assert!(!tip_replaced(&hashes, 10, "bb"), "same hash: no reorg");
  assert!(tip_replaced(&hashes, 10, "cc"), "another block at the same height: reorg");
  assert!(!tip_replaced(&hashes, 11, "cc"), "not the height of the last block applied");
  assert!(!tip_replaced(&Default::default(), 10, "cc"), "nothing applied yet");
}

#[test]
fn multitoken_vector_parity() {
  for f in ["multitoken.json", "multitoken-early.json", "multitoken-early-mid.json"] {
    multitoken_vector_parity_at(&format!(r"C:\Users\dogeserver\projects\dogepow\vectors\{f}"));
  }
}

fn multitoken_vector_parity_at(path: &str) {
  use super::multi::*;
  use serde_json::Value;
  use std::collections::{BTreeMap, HashMap};

  assert!(
    std::path::Path::new(path).exists(),
    "missing vector file {path} — run reference/multitoken.py to generate it"
  );
  let v: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
  let launch = v["launch"].as_u64().unwrap();
  let mut p = Params::regtest(launch);
  if let Some(e) = v["pool_early_height"].as_u64() {
    p.pool_early_height = e;
  }
  let rules = Rules { p: &p };
  let anchors: HashMap<u64, ([u8; 32], u32)> = v["anchors"]
    .as_object()
    .unwrap()
    .iter()
    .map(|(h, a)| {
      let mut hash: [u8; 32] = hex::decode(a["hash"].as_str().unwrap()).unwrap().try_into().unwrap();
      hash.reverse();
      (h.parse().unwrap(), (hash, a["time"].as_u64().unwrap() as u32))
    })
    .collect();
  let lookup = |h: u64| anchors.get(&h).copied();

  let mut c = Counters::new(&p);
  let mut ledger = MemMultiLedger::default();
  let mut events: Vec<Value> = Vec::new();
  for b in v["blocks"].as_array().unwrap() {
    let h = b["height"].as_u64().unwrap();
    let mut bs = BlockState::new();
    for t in b["tx"].as_array().unwrap() {
      let coinbase = t["coinbase"].as_bool().unwrap();
      let inputs: Vec<String> = t["inputs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| i.as_str().unwrap().to_string())
        .collect();
      let outputs: Vec<Vec<u8>> = t["outputs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|o| hex::decode(o.as_str().unwrap()).unwrap())
        .collect();
      let tx = Tx {
        txid: t["txid"].as_str().unwrap(),
        coinbase,
        inputs,
        outputs,
        addresses: Vec::new(),
      };
      if let Some((ev, _)) = rules.apply_tx_any(&mut c, &mut ledger, &tx, h, &mut bs, &lookup) {
        events.push(ev);
      }
    }
    if let Some(ev) = rules.end_block(&mut c, h) {
      events.push(ev);
    }
    for (_, ev) in rules.end_block_tokens(&mut ledger, h) {
      events.push(ev);
    }
  }

  let exp = &v["expected"];
  let want_events = exp["events"].as_array().unwrap();
  assert_eq!(events.len(), want_events.len(), "event count");
  for (i, (got, want)) in events.iter().zip(want_events).enumerate() {
    assert_eq!(got, want, "event {i} differs");
  }

  let s = &exp["summary"];
  assert_eq!(c.height, s["height"].as_u64().unwrap());
  assert_eq!(c.claims, s["claims"].as_u64().unwrap());
  assert_eq!(c.minted, s["minted"].as_u64().unwrap() as u128);
  assert_eq!(c.burned, s["burned"].as_u64().unwrap() as u128);
  assert_eq!(format!("{:08x}", c.target_bits.last().unwrap()), s["next_bits"].as_str().unwrap());

  let want_bal: HashMap<String, u64> = exp["balances"]
    .as_object()
    .unwrap()
    .iter()
    .map(|(k, v)| (k.clone(), v.as_u64().unwrap()))
    .collect();
  assert_eq!(ledger.work.balances, want_bal, "WORK balances");

  let got_tokens: Vec<Value> = ledger.tokens.values().map(|t| t.to_reference_view()).collect();
  assert_eq!(Value::Array(got_tokens), exp["multi"]["tokens"], "tokens");

  let got_tok_bal: BTreeMap<String, BTreeMap<String, u64>> = ledger
    .tok_bal
    .iter()
    .filter(|(_, m)| !m.is_empty())
    .map(|(tid, m)| (tid.to_string(), m.iter().map(|(k, &v)| (k.clone(), v)).collect()))
    .collect();
  assert_eq!(serde_json::to_value(got_tok_bal).unwrap(), exp["multi"]["token_balances"], "token_balances");

  let got_lp_bal: BTreeMap<String, BTreeMap<String, u64>> = ledger
    .lp_bal
    .iter()
    .filter(|(_, m)| !m.is_empty())
    .map(|(tid, m)| (tid.to_string(), m.iter().map(|(k, &v)| (k.clone(), v)).collect()))
    .collect();
  assert_eq!(serde_json::to_value(got_lp_bal).unwrap(), exp["multi"]["lp_balances"], "lp_balances");
}

#[test]
fn multi_section_malformed_messages() {
  use super::multi::*;
  assert!(has_extended(&[9]));
  assert_eq!(parse_multi(&[9]).unwrap_err(), "truncated varint");
  assert_eq!(parse_multi(&[10]).unwrap_err(), "unknown section 10");
  assert_eq!(parse_multi(&[SEC_SWAP, 1, 2, 1, 0, 1]).unwrap_err(), "SWAP direction must be 0 or 1");
  assert_eq!(parse_multi(&[SEC_SWAP, 1, 0, 0, 0, 1]).unwrap_err(), "SWAP amount_in is 0");
  assert_eq!(parse_multi(&[SEC_POOL_ADD, 1, 0, 1, 0, 1]).unwrap_err(), "POOL_ADD amounts must be above 0");
  assert_eq!(parse_multi(&[SEC_POOL_REMOVE, 1, 0, 0, 0, 1]).unwrap_err(), "POOL_REMOVE lp_amount is 0");
}

#[test]
fn multitoken_live_store_and_undo() {
  for f in ["multitoken.json", "multitoken-early.json", "multitoken-early-mid.json"] {
    multitoken_live_store_and_undo_at(&format!(r"C:\Users\dogeserver\projects\dogepow\vectors\{f}"));
  }
}

fn multitoken_live_store_and_undo_at(path: &str) {
  use super::live::{self, Trees};
  use super::multi::TokenRecord;
  use serde_json::{Value, json};
  use std::collections::{BTreeMap, HashMap};

  assert!(
    std::path::Path::new(path).exists(),
    "missing vector file {path} — run reference/multitoken.py to generate it"
  );
  let v: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
  let launch = v["launch"].as_u64().unwrap();
  let mut p = Params::regtest(launch);
  if let Some(e) = v["pool_early_height"].as_u64() {
    p.pool_early_height = e;
  }
  let db = crate::store::Db::temporary().unwrap();
  let t = Trees::open(&db).unwrap();
  let mut c = Counters::new(&p);
  let mut hashes = std::collections::VecDeque::new();

  let rpc_blocks: Vec<(u64, crate::RpcBlock)> = v["blocks"]
    .as_array()
    .unwrap()
    .iter()
    .map(|b| {
      let h = b["height"].as_u64().unwrap();
      let a = &v["anchors"][h.to_string()];
      let txs: Vec<Value> = b["tx"]
        .as_array()
        .unwrap()
        .iter()
        .map(|tx| {
          let vin: Vec<Value> = if tx["coinbase"].as_bool().unwrap() {
            vec![json!({"coinbase": "00"})]
          } else {
            tx["inputs"]
              .as_array()
              .unwrap()
              .iter()
              .map(|i| {
                let s = i.as_str().unwrap();
                let (id, vo) = s.split_once(':').unwrap();
                json!({"txid": id, "vout": vo.parse::<u32>().unwrap()})
              })
              .collect()
          };
          let vout: Vec<Value> = tx["outputs"]
            .as_array()
            .unwrap()
            .iter()
            .enumerate()
            .map(|(n, hex)| json!({"value": 1.0, "n": n, "scriptPubKey": {"hex": hex.as_str().unwrap()}}))
            .collect();
          json!({"txid": tx["txid"].as_str().unwrap(), "vin": vin, "vout": vout})
        })
        .collect();
      let rb: crate::RpcBlock = serde_json::from_value(json!({
        "hash": a["hash"].as_str().unwrap(),
        "height": h,
        "time": a["time"].as_u64().unwrap(),
        "tx": txs,
      }))
      .unwrap();
      (h, rb)
    })
    .collect();

  let snapshot = |t: &Trees| {
    let mut all = Vec::new();
    for tree in [&t.bal, &t.addr, &t.seen, &t.ev, &t.tx, &t.meta] {
      tree
        .for_each_from(b"", |k, val| {
          if !k.starts_with(b"undo:") {
            all.push((k.to_vec(), val.to_vec()));
          }
          Ok(true)
        })
        .unwrap();
    }
    all
  };

  for (h, rb) in &rpc_blocks {
    live::index_block(&t, &p, &mut c, &mut hashes, *h, rb).unwrap();
  }

  let exp = &v["expected"];
  let mut got_work: HashMap<String, u64> = HashMap::new();
  let mut got_tok: BTreeMap<String, BTreeMap<String, u64>> = BTreeMap::new();
  let mut got_lp: BTreeMap<String, BTreeMap<String, u64>> = BTreeMap::new();
  t.bal
    .for_each_from(b"", |k, val| {
      let amt = u64::from_be_bytes(val[..8].try_into().unwrap());
      if k.starts_with(b"t|") {
        let tid = u64::from_be_bytes(k[k.len() - 8..].try_into().unwrap());
        let op = String::from_utf8(k[2..k.len() - 9].to_vec()).unwrap();
        got_tok.entry(tid.to_string()).or_default().insert(op, amt);
      } else if k.starts_with(b"l|") {
        let tid = u64::from_be_bytes(k[k.len() - 8..].try_into().unwrap());
        let op = String::from_utf8(k[2..k.len() - 9].to_vec()).unwrap();
        got_lp.entry(tid.to_string()).or_default().insert(op, amt);
      } else {
        got_work.insert(String::from_utf8(k.to_vec()).unwrap(), amt);
      }
      Ok(true)
    })
    .unwrap();
  let want_work: HashMap<String, u64> = exp["balances"]
    .as_object()
    .unwrap()
    .iter()
    .map(|(k, v)| (k.clone(), v.as_u64().unwrap()))
    .collect();
  assert_eq!(got_work, want_work, "live store WORK balances");
  assert_eq!(serde_json::to_value(got_tok).unwrap(), exp["multi"]["token_balances"], "live store token_balances");
  assert_eq!(serde_json::to_value(got_lp).unwrap(), exp["multi"]["lp_balances"], "live store lp_balances");

  let mut got_tokens = Vec::new();
  let tok_count = u64::from_be_bytes(t.meta.get(b"tok_count").unwrap().unwrap().as_ref().try_into().unwrap());
  for tid in 1..=tok_count {
    let raw = t.meta.get([b"tok:".as_slice(), &tid.to_be_bytes()].concat()).unwrap().unwrap();
    let tok: TokenRecord = serde_json::from_slice(&raw).unwrap();
    got_tokens.push(tok.to_reference_view());
  }
  assert_eq!(Value::Array(got_tokens), exp["multi"]["tokens"], "live store tokens");

  // Full 8-block reorg undo & redo parity across deploys, claims, swaps, and pool ops!
  let before = snapshot(&t);
  let last_h = rpc_blocks.last().unwrap().0;
  let back = 8usize.min(rpc_blocks.len());
  for i in 0..back {
    live::undo_block(&t, last_h - i as u64).unwrap();
  }
  let mut c2 = live::load_counters(&t).unwrap().unwrap();
  assert_eq!(c2.height, last_h - back as u64);
  let mut hashes2: std::collections::VecDeque<(u64, String, u32)> =
    serde_json::from_slice(&t.meta.get(b"hashes").unwrap().unwrap()).unwrap();
  for (h, rb) in &rpc_blocks[rpc_blocks.len() - back..] {
    live::index_block(&t, &p, &mut c2, &mut hashes2, *h, rb).unwrap();
  }
  assert_eq!(snapshot(&t), before, "multi-token undo + redo matches byte-for-byte");
}

#[test]
fn invalid_token_ops_do_not_pollute_touched_tokens() {
  use super::multi::{BlockState, MemMultiLedger, SEC_SWAP};
  let p = Params::regtest(200);
  let rules = Rules { p: &p };
  let mut c = Counters::new(&p);
  let mut ledger = MemMultiLedger::default();
  let mut bs = BlockState::new();
  let anchor = |_h: u64| None;
  let p2pkh = [vec![0x76, 0xA9, 0x14], vec![0x11; 20], vec![0x88, 0xAC]].concat();

  // SWAP targeting non-existent token 999 and token 0: must not pollute touched_tokens.
  for tid in [0u8, 99u8] {
    let payload = vec![b'D', b'P', b'W', 1, SEC_SWAP, tid, 0, 10, 0, 1];
    let mut opret = vec![0x6A, payload.len() as u8];
    opret.extend_from_slice(&payload);
    let tx = Tx {
      txid: "aa",
      coinbase: false,
      inputs: vec![],
      outputs: vec![opret, p2pkh.clone()],
      addresses: vec![String::new(), "DAddr".into()],
    };
    let (_, touched) = rules.apply_tx_any(&mut c, &mut ledger, &tx, 201, &mut bs, &anchor).unwrap();
    assert!(touched.is_empty(), "invalid tid {tid} must not appear in touched_tokens: {touched:?}");
  }
}


#[test]
fn assets_on_detects_work_tokens_and_lp() {
  use super::live::{self, Trees};
  use super::multi::TokenRecord;

  let db = crate::store::Db::temporary().unwrap();
  let t = Trees::open(&db).unwrap();

  // Seed token #1 metadata ("CAT")
  let tok = TokenRecord {
    id: 1,
    ticker: "CAT".to_string(),
    divisibility: 8,
    per_claim: 100,
    max_claims: 10,
    start_difficulty: 0,
    halving_claims: 0,
    claim_work: 0,
    deploy_height: 100,
    deploy_txid: String::new(),
    deploy_cost: 0,
    claims: 0,
    minted: 0,
    burned: 0,
    target_bits: vec![0x1f00ffff],
    epoch_claims: 0,
    pool_work: 0,
    pool_token: 0,
    lp_total: 0,
    locked_lp: 0,
    pool_open: false,
    pool_minted: 0,
  };
  let mut mk = Vec::from(b"tok:".as_slice());
  mk.extend_from_slice(&1u64.to_be_bytes());
  t.meta.insert(mk, serde_json::to_vec(&tok).unwrap()).unwrap();

  let val = |amt: u64| -> Vec<u8> { [amt.to_be_bytes().as_slice(), b"Daddr"].concat() };
  // op1: WORK only
  t.bal.insert(b"tx1:0", val(500)).unwrap();
  // op2: deployed token #1 only (no WORK)
  let mut k2 = Vec::from(b"t|tx2:1|".as_slice());
  k2.extend_from_slice(&1u64.to_be_bytes());
  t.bal.insert(k2, val(777)).unwrap();
  // op3: LP share #1 only (no WORK)
  let mut k3 = Vec::from(b"l|tx3:2|".as_slice());
  k3.extend_from_slice(&1u64.to_be_bytes());
  t.bal.insert(k3, val(333)).unwrap();
  // op4: plain DOGE outpoint (no assets)

  let got = live::assets_on(&db, &["tx1:0", "tx2:1", "tx3:2", "tx4:0"]).unwrap();
  assert_eq!(got.len(), 4);
  assert!(!got[0].is_empty());
  assert_eq!(got[0].work, 500);
  assert!(got[0].tokens.is_empty() && got[0].lp.is_empty());

  assert!(!got[1].is_empty());
  assert_eq!(got[1].work, 0);
  assert_eq!(got[1].tokens.len(), 1);
  assert_eq!(got[1].tokens[0].id, 1);
  assert_eq!(got[1].tokens[0].ticker.as_deref(), Some("CAT"));
  assert_eq!(got[1].tokens[0].amount, 777);

  assert!(!got[2].is_empty());
  assert_eq!(got[2].work, 0);
  assert_eq!(got[2].lp.len(), 1);
  assert_eq!(got[2].lp[0].id, 1);
  assert_eq!(got[2].lp[0].ticker.as_deref(), Some("CAT"));
  assert_eq!(got[2].lp[0].amount, 333);

  assert!(got[3].is_empty());
}
