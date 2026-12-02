//! Every vector file of github.com/jonheaven/datomicals (v1.0), loaded as published: the
//! stateless rules, and `ledger.json` replayed block by block (with rewinds) through the real
//! ledger and store, compared with the reference snapshot after every step.

use std::collections::BTreeMap;

use serde_json::{Value as Json, json};

use super::cbor::{self, Value};
use super::rules::{self, Held, TxOut, compact_id, parse_compact_id};
use super::*;

fn vec_file(name: &str) -> Json {
  let path = format!("{}/src/datomicals/vectors/{name}", env!("CARGO_MANIFEST_DIR"));
  serde_json::from_str(&std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"))).unwrap()
}

fn h(s: &Json) -> Vec<u8> {
  hex::decode(s.as_str().unwrap()).unwrap()
}

/// JSON (as the vectors write payloads) to a CBOR value.
fn val(j: &Json) -> Value {
  match j {
    Json::Null => Value::Null,
    Json::Bool(b) => Value::Bool(*b),
    Json::Number(n) => match n.as_i64() {
      Some(i) => Value::Int(i as i128),
      None => match n.as_u64() {
        Some(u) => Value::Int(u as i128),
        None => Value::Float(n.as_f64().unwrap()),
      },
    },
    Json::String(s) => Value::Text(s.clone()),
    Json::Array(a) => Value::Array(a.iter().map(val).collect()),
    Json::Object(m) => Value::Map(m.iter().map(|(k, v)| (k.clone(), val(v))).collect()),
  }
}

#[test]
fn ids() {
  let v = vec_file("ids.json");
  for c in v["ids"].as_array().unwrap() {
    let id = rules::id36(&rules::internal_of(c["commit_txid"].as_str().unwrap()).unwrap(), c["vout"].as_u64().unwrap() as u32);
    assert_eq!(hex::encode(id), c["id36"].as_str().unwrap());
    assert_eq!(compact_id(&id), c["compact"].as_str().unwrap());
    assert_eq!(parse_compact_id(c["compact"].as_str().unwrap()), Some(id));
  }
  for c in v["invalid_compact"].as_array().unwrap() {
    assert_eq!(parse_compact_id(c["compact"].as_str().unwrap()).is_some(), c["valid"].as_bool().unwrap(), "{c}");
  }
  // §6: any other form is not a compact id (the reference's `$` also takes a trailing newline)
  let ok = "4b4a7d3d6e1f0c2b9a8877665544332211ffeeddccbbaa009988776655443322i0";
  assert!(parse_compact_id(ok).is_some());
  assert!(parse_compact_id(&format!("{ok}\n")).is_none());
}

#[test]
fn envelopes() {
  let v = vec_file("envelope.json");
  for b in v["builds"].as_array().unwrap().iter().chain(v["doginals_committed_envelope"].as_array().unwrap()) {
    let pushes: Vec<Vec<u8>> = b["pushes_hex"].as_array().unwrap().iter().map(h).collect();
    let redeem = rules::build_committed_redeem(&h(&b["pubkey"]), &pushes).unwrap();
    assert_eq!(hex::encode(&redeem), b["redeem_hex"].as_str().unwrap());
    assert!(rules::redeem_binds(&redeem, &pushes));
    assert_eq!(hex::encode(rules::hash160(&redeem)), b["p2sh_hash160"].as_str().unwrap());
    if let Some(s) = b["p2sh_script"].as_str() {
      assert_eq!(hex::encode(rules::p2sh_script(&redeem)), s);
    }
  }
  for c in v["parse"].as_array().unwrap() {
    let prevout = h(&c["prevout_script"]);
    let got = rules::parse_envelope(&h(&c["script_sig"])).filter(|e| rules::p2sh_script(&e.redeem) == prevout);
    match &c["result"] {
      Json::Null => assert!(got.is_none(), "{}", c["name"]),
      r => {
        let e = got.unwrap_or_else(|| panic!("{}", c["name"]));
        assert_eq!(e.op, r["op"].as_str().unwrap());
        let chunks: Vec<String> = e.chunks.iter().map(hex::encode).collect();
        assert_eq!(json!(chunks), r["chunks_hex"]);
      }
    }
  }
}

/// A legacy transaction's input scriptSigs (enough of a parser for `regtest.json`).
fn script_sigs(raw: &[u8]) -> Vec<Vec<u8>> {
  let mut i = 4;
  let varint = |i: &mut usize| -> usize {
    let b = raw[*i];
    *i += 1;
    match b {
      0xfd => {
        let v = u16::from_le_bytes([raw[*i], raw[*i + 1]]) as usize;
        *i += 2;
        v
      }
      0xfe => {
        let v = u32::from_le_bytes(raw[*i..*i + 4].try_into().unwrap()) as usize;
        *i += 4;
        v
      }
      b => b as usize,
    }
  };
  let n = varint(&mut i);
  let mut out = Vec::new();
  for _ in 0..n {
    i += 36;
    let len = varint(&mut i);
    out.push(raw[i..i + len].to_vec());
    i += len + 4;
  }
  out
}

#[test]
fn regtest_reveals_parse() {
  let v = vec_file("regtest.json");
  for c in v["cases"].as_array().unwrap() {
    let (Some(parsed), Some(raw)) = (c["parsed"].as_array(), c["reveal_hex"].as_str()) else { continue };
    let sigs = script_sigs(&hex::decode(raw).unwrap());
    for p in parsed {
      let e = rules::parse_envelope(&sigs[p["input"].as_u64().unwrap() as usize]).unwrap_or_else(|| panic!("{}", c["name"]));
      assert_eq!(e.op, p["op"].as_str().unwrap());
      assert_eq!(e.chunks.len() as u64, p["chunks"].as_u64().unwrap());
    }
  }
}

#[test]
fn payloads() {
  let v = vec_file("payload.json");
  for c in v["cases"].as_array().unwrap() {
    let got = rules::decode_payload(&h(&c["cbor"]));
    assert_eq!(got.is_ok(), c["valid"].as_bool().unwrap(), "{}", c["name"]);
    if let (Ok(p), Some(d)) = (&got, c.get("decoded")) {
      assert!(same_json(&p.to_json(), d), "{}: {} vs {}", c["name"], p.to_json(), d);
    }
  }
}

/// Equal JSON, where an integer we render as text (outside i64/u64) may be a JSON number in the
/// vectors, which serde_json reads as f64 (±2^64 are exact there).
fn same_json(got: &serde_json::Value, want: &serde_json::Value) -> bool {
  use serde_json::Value as J;
  match (got, want) {
    (J::String(s), J::Number(n)) if n.is_f64() => s.parse::<i128>().is_ok_and(|i| Some(i as f64) == n.as_f64()),
    (J::Array(a), J::Array(b)) => a.len() == b.len() && a.iter().zip(b).all(|(x, y)| same_json(x, y)),
    (J::Object(a), J::Object(b)) => a.len() == b.len() && a.iter().all(|(k, x)| b.get(k).is_some_and(|y| same_json(x, y))),
    _ => got == want,
  }
}

#[test]
fn bitwork() {
  let v = vec_file("bitwork.json");
  let txid = v["txid"].as_str().unwrap();
  for c in v["rules"].as_array().unwrap() {
    let r = c["rule"].as_str().unwrap();
    assert_eq!(rules::parse_bitwork(r).is_some(), c["valid"].as_bool().unwrap(), "{r}");
    assert_eq!(rules::bitwork_matches(txid, r), c["matches"].as_bool().unwrap_or(false), "{r}");
    if let Some(t) = c["expected_tries"].as_f64() {
      let got = rules::bitwork_expected_tries(r).unwrap_or_else(|| panic!("no tries for {r}"));
      assert!(((got - t) / t).abs() < 1e-12, "{r}: {got} vs {t}");
    }
  }
  for c in v["perpetual"].as_array().unwrap() {
    let (vec, m, mm, inc, start) = (
      c["vec"].as_str().unwrap(),
      c["mints"].as_u64().unwrap(),
      c["max_mints"].as_u64().unwrap(),
      c["inc"].as_u64().unwrap(),
      c["start"].as_u64().unwrap(),
    );
    let need = rules::perpetual_expected_bitwork(vec, m, mm, inc, start);
    assert_eq!(need, c["expected"].as_str().unwrap(), "{c}");
    assert_eq!(rules::perpetual_next_bitwork(vec, &need), c["next"].as_str().unwrap(), "{c}");
    assert_eq!(rules::perpetual_txid_ok(txid, vec, m, mm, inc, start), c["txid_ok"].as_bool().unwrap(), "{c}");
  }
}

#[test]
fn names_patterns_and_status() {
  let v = vec_file("names.json");
  for c in v["names"].as_array().unwrap() {
    let (k, n) = (c["kind"].as_str().unwrap(), c["name"].as_str().unwrap());
    let ok = match k {
      "ticker" => rules::valid_ticker(n),
      "realm" => rules::valid_realm(n),
      _ => rules::valid_subname(n),
    };
    assert_eq!(ok, c["valid"].as_bool().unwrap(), "{k} {n:?}");
  }
  for c in v["rule_patterns"].as_array().unwrap() {
    let p = c["pattern"].as_str().unwrap();
    assert_eq!(rules::valid_rule_pattern(p), c["valid"].as_bool().unwrap(), "{p}");
    if let Some(m) = c["matches"].as_object() {
      for (name, want) in m {
        assert_eq!(rules::rule_matches(p, name), want.as_bool().unwrap(), "{p} {name}");
      }
    }
  }
  let key = |c: &Json| ((c[0].as_u64().unwrap(), c[1].as_u64().unwrap() as u32, c[2].as_u64().unwrap() as u32), parse_compact_id(c[3].as_str().unwrap()).unwrap());
  for c in v["name_status"].as_array().unwrap() {
    let cands: Vec<_> = c["candidates"].as_array().unwrap().iter().map(key).collect();
    let got = rules::name_status(&cands, c["height"].as_u64().unwrap());
    assert_eq!(json!(got.map(|(s, _)| s)), c["status"], "{}", c["name"]);
    assert_eq!(json!(got.map(|(_, id)| compact_id(&id))), c["leader"], "{}", c["name"]);
  }
  for c in v["subname_status"].as_array().unwrap() {
    let cands: Vec<_> = c["candidates"]
      .as_array()
      .unwrap()
      .iter()
      .map(|x| {
        let (k, id) = key(x);
        (k, id, x[4].as_bool().unwrap())
      })
      .collect();
    let got = rules::subname_status(&cands, c["height"].as_u64().unwrap());
    assert_eq!(json!(got.map(|(s, _)| s)), c["status"], "{}", c["name"]);
    assert_eq!(json!(got.map(|(_, id)| compact_id(&id))), c["leader"], "{}", c["name"]);
  }
}

#[test]
fn rule_patterns_beyond_the_vectors() {
  // the subset, full match, as Python's `re.fullmatch` reads it
  assert!(rules::rule_matches("^[a-z0-9]{1,3}$", "wow"));
  assert!(!rules::rule_matches("^[a-z0-9]{1,3}$", "such"));
  assert!(rules::rule_matches("^.*$", "anything-at-all"));
  assert!(rules::rule_matches("^00[0-9]$", "007"));
  assert!(rules::rule_matches("[a-]+", "a-a"));
  assert!(rules::rule_matches("[--0]", "-"));
  assert!(rules::rule_matches("[--0]", "0"));
  assert!(!rules::rule_matches("[--0]", "a"));
  assert!(rules::rule_matches("a{2,}", "aaaa"));
  assert!(!rules::rule_matches("a{2,}", "a"));
  assert!(rules::rule_matches("a{0}b", "b"));
  assert!(!rules::valid_rule_pattern("a{3,2}"));
  assert!(!rules::valid_rule_pattern("a{100}"));
  assert!(!rules::valid_rule_pattern("^$"));
  assert!(!rules::valid_rule_pattern("a**"));
  // ranges Python's `re` refuses (the reference validator accepts them, then `re` raises)
  assert!(!rules::valid_rule_pattern("[z-a]"));
  assert!(!rules::valid_rule_pattern("[a--]"));
  assert!(!rules::valid_rule_pattern("[0--]"));
}

#[test]
fn transfers() {
  let v = vec_file("transfers.json");
  for c in v["cases"].as_array().unwrap() {
    let mut inputs: BTreeMap<usize, Vec<Held>> = BTreeMap::new();
    for (i, list) in c["inputs"].as_object().unwrap() {
      inputs.insert(
        i.parse().unwrap(),
        list
          .as_array()
          .unwrap()
          .iter()
          .map(|x| Held { id: parse_compact_id(x[0].as_str().unwrap()).unwrap(), nft: x[1] == "NFT", units: x[2].as_u64().unwrap() as u128 })
          .collect(),
      );
    }
    let outs: Vec<TxOut> = c["outputs"].as_array().unwrap().iter().map(|o| TxOut { value: o["value"].as_u64().unwrap(), script: h(&o["script"]) }).collect();
    // the strict-CBOR bytes when given (exact for floats, `true` and 2^64 - 1), as the indexer reads them
    let payload = match c["payload_cbor"].as_str() {
      Some(_) => Some(rules::decode_payload(&h(&c["payload_cbor"])).unwrap_or_else(|e| panic!("{}: {e:?}", c["name"]))),
      None => (!c["payload"].is_null()).then(|| val(&c["payload"])),
    };
    let r = rules::transfer(&inputs, &outs, c["op"].as_str(), payload.as_ref());
    let mut sealed: Vec<String> = r.sealed.iter().map(compact_id).collect();
    sealed.sort();
    let got = json!({
      "outputs": r.outputs.iter().map(|(i, m)| (i.to_string(), json!(m.iter().map(|(id, u)| (compact_id(id), json!(*u as u64))).collect::<serde_json::Map<_, _>>()))).collect::<serde_json::Map<_, _>>(),
      "burned": r.burned.iter().map(|(id, u)| (compact_id(id), json!(*u as u64))).collect::<serde_json::Map<_, _>>(),
      "sealed": sealed,
    });
    assert_eq!(got, c["result"], "{}", c["name"]);
  }
}

#[test]
fn mod_folding() {
  let v = vec_file("mod.json");
  for c in v["cases"].as_array().unwrap() {
    let ups: Vec<Value> = c["updates"].as_array().unwrap().iter().map(val).collect();
    assert_eq!(rules::fold_state(ups.iter()).to_json(), c["state"], "{}", c["name"]);
  }
}

#[test]
fn payment_markers() {
  let v = vec_file("payment-marker.json");
  for c in v["markers"].as_array().unwrap() {
    let (kind, id) = rules::parse_payment_marker(&h(&c["script"])).unwrap();
    assert_eq!(kind, c["parsed"].as_str().unwrap());
    assert_eq!(compact_id(&id), c["for"].as_str().unwrap());
    let byte = if kind == "subrealm" { rules::PAYMENT_KIND_SUBREALM } else { rules::PAYMENT_KIND_DMITEM };
    assert_eq!(hex::encode(rules::payment_marker_script(byte, &id)), c["script"].as_str().unwrap());
  }
  for c in v["not_markers"].as_array().unwrap() {
    assert!(rules::parse_payment_marker(&h(&c["script"])).is_none(), "{}", c["name"]);
  }
}

#[test]
fn container_items() {
  let v = vec_file("dmitems.json");
  let root = v["merkle_root"].as_str().unwrap();
  for l in v["leaves"].as_array().unwrap() {
    let leaf_str = l["leaf_string"].as_str().unwrap();
    assert_eq!(hex::encode(rules::sha256(leaf_str.as_bytes())), l["leaf"].as_str().unwrap());
  }
  for c in v["claims"].as_array().unwrap() {
    let got = rules::verify_dmitem(
      root,
      c["request_dmitem"].as_str().unwrap(),
      c["bitworkc"].as_str(),
      c["bitworkr"].as_str(),
      c["main"].as_str().unwrap(),
      &h(&c["main_bytes"]),
      &val(&c["proof"]),
    );
    assert_eq!(got.is_some(), c["valid"].as_bool().unwrap(), "{}", c["label"]);
    if let Some((bc, br)) = got {
      assert_eq!(json!([bc, br]), c["committed_bitwork"], "{}", c["label"]);
    }
  }
}

#[test]
fn fingerprints() {
  let v = vec_file("fingerprint.json");
  for b in v["blocks"].as_array().unwrap() {
    let bh = rules::internal_of(b["block_hash"].as_str().unwrap()).unwrap();
    let prev: Option<[u8; 32]> = b["prev_fingerprint"].as_str().map(|s| hex::decode(s).unwrap().try_into().unwrap());
    let txids: Vec<[u8; 32]> = b["op_txids"].as_array().unwrap().iter().map(|t| rules::internal_of(t.as_str().unwrap()).unwrap()).collect();
    // the vector prints fingerprints in internal byte order, block hash and txids in display order
    assert_eq!(hex::encode(rules::block_fingerprint(&bh, prev.as_ref(), &txids)), b["fingerprint"].as_str().unwrap());
  }
}

// ---------------------------------------------------------------------------
// ledger.json

fn block_of(b: &Json) -> DBlock {
  DBlock {
    height: b["height"].as_u64().unwrap(),
    hash: b["hash"].as_str().unwrap().to_string(),
    time: 0,
    txs: b["txs"]
      .as_array()
      .unwrap()
      .iter()
      .map(|tx| DTx {
        txid: tx["txid"].as_str().unwrap().to_string(),
        inputs: tx["inputs"]
          .as_array()
          .unwrap()
          .iter()
          .map(|i| {
            let (t, v) = i["prev"].as_str().unwrap().split_once(':').unwrap();
            DIn { prev: Some((t.to_string(), v.parse().unwrap())), script_sig: h(&i["script_sig"]) }
          })
          .collect(),
        outputs: tx["outputs"].as_array().unwrap().iter().map(|o| DOut { value: o["value"].as_u64().unwrap(), script: h(&o["script"]), address: None }).collect(),
      })
      .collect(),
  }
}

fn num(u: u128) -> Json {
  json!(u as u64)
}

/// `Ledger.snapshot` of the reference, from the stored trees.
fn snapshot(t: &Trees, height: u64) -> Json {
  let mut atoms = serde_json::Map::new();
  for (k, v) in t.scan(T_ATOM, b"").unwrap() {
    let id: Id36 = k.as_slice().try_into().unwrap();
    let r: AtomRec = serde_json::from_slice(&v).unwrap();
    let mut a = json!({ "number": r.number, "type": r.kind, "subtype": r.subtype });
    if let Some(n) = &r.name {
      a["name"] = json!(n);
    }
    if let Some(p) = &r.parent {
      a["parent"] = json!(p);
    }
    if let Some(s) = &r.sealed {
      a["sealed"] = json!(s.height);
    }
    if r.kind == "FT" && r.subtype.as_deref() == Some("decentralized") {
      a["mints"] = json!(mint_count(t, &id).unwrap());
    }
    if !mods_of(t, &id).unwrap().is_empty() {
      a["state"] = state_at(t, &id, height).unwrap().to_json();
    }
    let ev = t.scan(T_DATA, &cat(&[b"e", &id])).unwrap().len();
    if ev > 0 {
      a["events"] = json!(ev);
    }
    atoms.insert(r.id.clone(), a);
  }
  let mut utxos = serde_json::Map::new();
  for (k, v) in t.scan(T_UTXO, b"").unwrap() {
    let u: UtxoRec = serde_json::from_slice(&v).unwrap();
    utxos.insert(String::from_utf8(k).unwrap(), json!(u.atoms.iter().map(|(id, _, n)| (id.clone(), num(n.parse().unwrap()))).collect::<serde_json::Map<_, _>>()));
  }
  let kind_of = |b: u8| match b {
    b't' => "ticker",
    b'r' => "realm",
    b'c' => "container",
    b'p' => "subrealm",
    _ => "dmitem",
  };
  let mut names = serde_json::Map::new();
  let mut groups: BTreeMap<(u8, String), ()> = BTreeMap::new();
  for (k, _) in t.scan(T_IDX, b"n").unwrap() {
    let body = &k[2..k.len() - 17];
    groups.insert((k[1], String::from_utf8(body.to_vec()).unwrap()), ());
  }
  for ((kb, name), _) in groups {
    let kind = kind_of(kb);
    let st = rules::name_status(&name_cands(t, kind, &name).unwrap(), height);
    names.insert(format!("{kind}:{name}"), json!({ "status": st.map(|(s, _)| s), "id": st.map(|(_, id)| compact_id(&id)) }));
  }
  let mut subs: BTreeMap<(u8, Id36, String), ()> = BTreeMap::new();
  for (k, _) in t.scan(T_IDX, b"s").unwrap() {
    let parent: Id36 = k[2..38].try_into().unwrap();
    let name = String::from_utf8(k[38..k.len() - 17].to_vec()).unwrap();
    subs.insert((k[1], parent, name), ());
  }
  for ((kb, parent, name), _) in subs {
    let kind = kind_of(kb);
    let st = subname_status(t, kind, &parent, &name, height).unwrap();
    names.insert(format!("{kind}:{}:{name}", compact_id(&parent)), json!({ "status": st.map(|(s, _)| s), "id": st.map(|(_, id)| compact_id(&id)) }));
  }
  let mut payments = serde_json::Map::new();
  for (k, v) in t.scan(T_IDX, b"p").unwrap() {
    let p: Payment = serde_json::from_slice(&v).unwrap();
    payments.insert(compact_id(&k[1..].try_into().unwrap()), json!(p.height));
  }
  let mut dat: Vec<String> = t.scan(T_IDX, b"D").unwrap().into_iter().map(|(k, _)| compact_id(&k[1..].try_into().unwrap())).collect();
  dat.sort();
  let mut out = json!({ "height": height, "atomicals": atoms, "utxos": utxos, "names": names, "payments": payments, "dat": dat });
  if let Some(f) = get_json::<FpRec>(t, T_IDX, &k_fp(height)).unwrap() {
    out["fingerprint"] = json!(f.fingerprint);
  }
  out
}

/// The first difference between two JSON values, for a readable failure.
fn diff(path: &str, a: &Json, b: &Json) -> Option<String> {
  match (a, b) {
    (Json::Object(x), Json::Object(y)) => {
      for k in x.keys().chain(y.keys()) {
        let (va, vb) = (x.get(k).unwrap_or(&Json::Null), y.get(k).unwrap_or(&Json::Null));
        if let Some(d) = diff(&format!("{path}.{k}"), va, vb) {
          return Some(d);
        }
      }
      None
    }
    _ if a == b => None,
    _ => Some(format!("{path}: got {a}, want {b}")),
  }
}

#[test]
fn ledger_scenarios() {
  let v = vec_file("ledger.json");
  for sc in v["scenarios"].as_array().unwrap() {
    let name = sc["name"].as_str().unwrap();
    let activation = sc["activation"].as_u64().unwrap();
    let db = store::Db::temporary().unwrap();
    let t = Trees::open(&db).unwrap();
    let mut states: Vec<State> = Vec::new();
    let mut st = State::default();
    for (n, step) in sc["steps"].as_array().unwrap().iter().enumerate() {
      if step["rewind"].as_bool() == Some(true) {
        let tip = st.next_height - 1;
        st = states.pop().unwrap();
        undo_block(&t, tip, &st).unwrap();
      } else {
        let b = block_of(&step["block"]);
        let mut next = st.clone();
        next.next_height = b.height + 1;
        next.hashes.push_back((b.height, b.hash.clone()));
        index_block(&t, &b, activation, &next).unwrap();
        states.push(st);
        st = next;
      }
      if let Some(want) = step.get("expect") {
        let got = snapshot(&t, st.next_height - 1);
        if let Some(d) = diff("", &got, want) {
          panic!("{name} step {n} ({}): {d}", step["note"].as_str().unwrap_or(""));
        }
      }
    }
  }
}

#[test]
fn strict_cbor_matches_the_payload_vectors_and_bytes_survive() {
  // a file field and nested maps decode and re-encode unchanged
  let p = Value::Map(vec![
    ("args".into(), Value::Map(vec![("request_realm".into(), Value::Text("wow".into()))])),
    ("image.png".into(), Value::Map(vec![("$ct".into(), Value::Text("image/png".into())), ("$d".into(), Value::Bytes(vec![0x89, 0x50]))])),
  ]);
  let raw = cbor::encode(&p);
  assert_eq!(rules::decode_payload(&raw).unwrap(), p);
  let files = files_of(&p);
  assert_eq!(files.len(), 1);
  assert_eq!(files[0].content_type, "image/png");
}

/// Reads mainnet from activation to the node's tip into a temporary store and writes what it found
/// to `DATOM_DUMP` (a JSON file), for comparing with another indexer. Needs the node:
/// `DOGECOIN_CONF=… DATOM_DUMP=out.json cargo test -p dogeord-indexer --lib datomicals::tests::mainnet_from_activation -- --ignored --nocapture`
#[tokio::test(flavor = "multi_thread")]
#[ignore]
async fn mainnet_from_activation() {
  let config = dogeord_core::Config::from_env();
  let client = crate::indexer_rpc_client().unwrap();
  let tip: u64 = crate::rpc_call(client, &config, "getblockcount", json!([])).await.unwrap();
  let stop = std::env::var("DATOM_STOP").ok().and_then(|s| s.parse().ok()).unwrap_or(tip);
  let db = store::Db::temporary().unwrap();
  let t = Trees::open(&db).unwrap();
  let mut st = State { next_height: ACTIVATION, ..Default::default() };
  let mut touched = Vec::new();
  for h in ACTIVATION..=stop {
    let raw = crate::repair::fetch_block(client, &config, h).await.unwrap();
    let b = dblock(h, &raw).unwrap();
    let mut next = st.clone();
    next.next_height = h + 1;
    let n = index_block(&t, &b, ACTIVATION, &next).unwrap();
    if n > 0 {
      touched.push((h, n));
    }
    st = next;
  }
  let mut atoms = Vec::new();
  for (k, v) in t.scan(T_ATOM, b"").unwrap() {
    let id: Id36 = k.as_slice().try_into().unwrap();
    let r: AtomRec = serde_json::from_slice(&v).unwrap();
    let s = summary(&t, r, stop).unwrap();
    atoms.push(json!({ "summary": s, "mints": mint_count(&t, &id).unwrap() }));
  }
  let mut txs = Vec::new();
  for (_, v) in t.scan(T_TX, b"").unwrap() {
    txs.push(serde_json::from_slice::<Json>(&v).unwrap());
  }
  let mut fps = serde_json::Map::new();
  for (k, v) in t.scan(T_IDX, b"f").unwrap() {
    let f: FpRec = serde_json::from_slice(&v).unwrap();
    fps.insert(u64_of(&k[1..]).to_string(), json!(f));
  }
  let out = json!({ "from": ACTIVATION, "to": stop, "touched": touched, "atomicals": atoms, "txs": txs, "fingerprints": fps });
  let path = std::env::var("DATOM_DUMP").unwrap_or_else(|_| "datomicals-mainnet.json".into());
  std::fs::write(&path, serde_json::to_vec_pretty(&out).unwrap()).unwrap();
  println!("blocks {ACTIVATION}..={stop}: {} atomicals, {} transactions, written to {path}", out["atomicals"].as_array().unwrap().len(), out["txs"].as_array().unwrap().len());
}

/// A corpus of random patterns and names with the reference's answers (`DATOM_PATTERN_CORPUS`,
/// a JSON list of {p, valid, m: {name: matches}}), compared with ours.
#[test]
#[ignore]
fn rule_patterns_agree_with_a_reference_corpus() {
  let path = std::env::var("DATOM_PATTERN_CORPUS").expect("DATOM_PATTERN_CORPUS");
  let corpus: Json = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
  let mut n = 0;
  for c in corpus.as_array().unwrap() {
    let p = c["p"].as_str().unwrap();
    assert_eq!(rules::valid_rule_pattern(p), c["valid"].as_bool().unwrap(), "{p}");
    for (name, want) in c["m"].as_object().unwrap() {
      assert_eq!(rules::rule_matches(p, name), want.as_bool().unwrap(), "{p} {name}");
      n += 1;
    }
  }
  println!("{} patterns, {n} matches agree", corpus.as_array().unwrap().len());
}
