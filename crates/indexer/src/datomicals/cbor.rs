//! The strict CBOR profile Datomicals payloads must meet (spec §5.1, rules C1–C11), and the value
//! type the rest of the module reads. A port of `reference/cbor_strict.py`: it accepts exactly the
//! bytes that decoder accepts, and nothing else.

use serde_json::{Value as Json, json};

/// C9: the top-level item is depth 1; nothing may sit deeper than this.
pub const MAX_DEPTH: usize = 32;

/// A decoded payload value. Map keys are always text (C7) and keep the order they were written in,
/// as a Python dict does.
#[derive(Debug, Clone, PartialEq)]
pub enum Value {
  /// Major types 0 and 1: −2^64 … 2^64 − 1 (C11), held without loss.
  Int(i128),
  Bytes(Vec<u8>),
  Text(String),
  Array(Vec<Value>),
  Map(Vec<(String, Value)>),
  Bool(bool),
  Null,
  /// Half, single or double width; never NaN or ±infinity (C5).
  Float(f64),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CborError(pub &'static str);

impl std::fmt::Display for CborError {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.write_str(self.0)
  }
}

impl std::error::Error for CborError {}

fn arg(buf: &[u8], i: usize, ai: u8) -> Result<(u64, usize), CborError> {
  let need = |n: usize| if buf.len() < i + n { Err(CborError("truncated")) } else { Ok(()) };
  match ai {
    0..=23 => Ok((ai as u64, i)),
    24 => {
      need(1)?;
      let v = buf[i] as u64;
      if v < 24 {
        return Err(CborError("non-shortest argument"));
      }
      Ok((v, i + 1))
    }
    25 => {
      need(2)?;
      let v = u16::from_be_bytes([buf[i], buf[i + 1]]) as u64;
      if v <= 0xff {
        return Err(CborError("non-shortest argument"));
      }
      Ok((v, i + 2))
    }
    26 => {
      need(4)?;
      let v = u32::from_be_bytes(buf[i..i + 4].try_into().unwrap()) as u64;
      if v <= 0xffff {
        return Err(CborError("non-shortest argument"));
      }
      Ok((v, i + 4))
    }
    27 => {
      need(8)?;
      let v = u64::from_be_bytes(buf[i..i + 8].try_into().unwrap());
      if v <= 0xffff_ffff {
        return Err(CborError("non-shortest argument"));
      }
      Ok((v, i + 8))
    }
    31 => Err(CborError("indefinite length")),
    _ => Err(CborError("reserved additional information")),
  }
}

/// IEEE 754 half precision to f64.
fn f16_to_f64(h: u16) -> f64 {
  let sign = if h & 0x8000 != 0 { -1.0 } else { 1.0 };
  let exp = ((h >> 10) & 0x1f) as i32;
  let frac = (h & 0x3ff) as f64;
  match exp {
    0 => sign * frac * 2f64.powi(-24),
    31 => {
      if frac == 0.0 {
        sign * f64::INFINITY
      } else {
        f64::NAN
      }
    }
    _ => sign * (1.0 + frac / 1024.0) * 2f64.powi(exp - 15),
  }
}

fn item(buf: &[u8], i: usize, depth: usize) -> Result<(Value, usize), CborError> {
  if depth > MAX_DEPTH {
    return Err(CborError("nesting too deep"));
  }
  if i >= buf.len() {
    return Err(CborError("truncated"));
  }
  let ib = buf[i];
  let (mt, ai) = (ib >> 5, ib & 0x1f);
  let i = i + 1;
  if mt == 7 {
    return match ai {
      20 => Ok((Value::Bool(false), i)),
      21 => Ok((Value::Bool(true), i)),
      22 => Ok((Value::Null, i)),
      25 | 26 | 27 => {
        let n = match ai {
          25 => 2,
          26 => 4,
          _ => 8,
        };
        if buf.len() < i + n {
          return Err(CborError("truncated"));
        }
        let raw = &buf[i..i + n];
        let f = match n {
          2 => f16_to_f64(u16::from_be_bytes([raw[0], raw[1]])),
          4 => f32::from_be_bytes(raw.try_into().unwrap()) as f64,
          _ => f64::from_be_bytes(raw.try_into().unwrap()),
        };
        if f.is_nan() || f.is_infinite() {
          return Err(CborError("NaN or infinity"));
        }
        Ok((Value::Float(f), i + n))
      }
      _ => Err(CborError("simple value not allowed")),
    };
  }
  if mt == 6 {
    return Err(CborError("tag not allowed"));
  }
  let (n, i) = arg(buf, i, ai)?;
  let left = (buf.len() - i) as u64;
  match mt {
    0 => Ok((Value::Int(n as i128), i)),
    1 => Ok((Value::Int(-1 - n as i128), i)),
    2 | 3 => {
      if n > left {
        return Err(CborError("truncated"));
      }
      let raw = buf[i..i + n as usize].to_vec();
      let end = i + n as usize;
      if mt == 2 {
        return Ok((Value::Bytes(raw), end));
      }
      match String::from_utf8(raw) {
        Ok(s) => Ok((Value::Text(s), end)),
        Err(_) => Err(CborError("invalid UTF-8")),
      }
    }
    4 => {
      // every element takes at least one byte
      if n > left {
        return Err(CborError("truncated"));
      }
      let mut out = Vec::with_capacity(n as usize);
      let mut i = i;
      for _ in 0..n {
        let (v, j) = item(buf, i, depth + 1)?;
        out.push(v);
        i = j;
      }
      Ok((Value::Array(out), i))
    }
    5 => {
      if n.saturating_mul(2) > left {
        return Err(CborError("truncated"));
      }
      let mut out: Vec<(String, Value)> = Vec::with_capacity(n as usize);
      let mut i = i;
      for _ in 0..n {
        if i >= buf.len() {
          return Err(CborError("truncated"));
        }
        if buf[i] >> 5 != 3 {
          return Err(CborError("map key is not a text string"));
        }
        let (k, j) = item(buf, i, depth + 1)?;
        let Value::Text(k) = k else { unreachable!("a major type 3 item is text") };
        if out.iter().any(|(x, _)| *x == k) {
          return Err(CborError("duplicate map key"));
        }
        let (v, j) = item(buf, j, depth + 1)?;
        out.push((k, v));
        i = j;
      }
      Ok((Value::Map(out), i))
    }
    _ => Err(CborError("bad major type")),
  }
}

/// Exactly one item in the strict profile, with no bytes after it (C10).
pub fn decode(buf: &[u8]) -> Result<Value, CborError> {
  let (v, i) = item(buf, 0, 1)?;
  if i != buf.len() {
    return Err(CborError("trailing bytes after CBOR item"));
  }
  Ok(v)
}

fn head(out: &mut Vec<u8>, mt: u8, n: u64) {
  let m = mt << 5;
  if n < 24 {
    out.push(m | n as u8);
  } else if n <= 0xff {
    out.extend([m | 24, n as u8]);
  } else if n <= 0xffff {
    out.push(m | 25);
    out.extend((n as u16).to_be_bytes());
  } else if n <= 0xffff_ffff {
    out.push(m | 26);
    out.extend((n as u32).to_be_bytes());
  } else {
    out.push(m | 27);
    out.extend(n.to_be_bytes());
  }
}

/// The encoder `reference/cbor_strict.py` uses for vectors (maps in insertion order, floats as f64).
pub fn encode(v: &Value) -> Vec<u8> {
  let mut out = Vec::new();
  encode_into(&mut out, v);
  out
}

fn encode_into(out: &mut Vec<u8>, v: &Value) {
  match v {
    Value::Bool(false) => out.push(0xf4),
    Value::Bool(true) => out.push(0xf5),
    Value::Null => out.push(0xf6),
    Value::Int(n) if *n >= 0 => head(out, 0, *n as u64),
    Value::Int(n) => head(out, 1, (-1 - *n) as u64),
    Value::Float(f) => {
      out.push(0xfb);
      out.extend(f.to_be_bytes());
    }
    Value::Bytes(b) => {
      head(out, 2, b.len() as u64);
      out.extend(b);
    }
    Value::Text(s) => {
      head(out, 3, s.len() as u64);
      out.extend(s.as_bytes());
    }
    Value::Array(a) => {
      head(out, 4, a.len() as u64);
      for x in a {
        encode_into(out, x);
      }
    }
    Value::Map(m) => {
      head(out, 5, m.len() as u64);
      for (k, x) in m {
        head(out, 3, k.len() as u64);
        out.extend(k.as_bytes());
        encode_into(out, x);
      }
    }
  }
}

impl Value {
  pub fn get(&self, key: &str) -> Option<&Value> {
    match self {
      Value::Map(m) => m.iter().find(|(k, _)| k == key).map(|(_, v)| v),
      _ => None,
    }
  }
  pub fn get_mut(&mut self, key: &str) -> Option<&mut Value> {
    match self {
      Value::Map(m) => m.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v),
      _ => None,
    }
  }
  pub fn map(&self) -> Option<&Vec<(String, Value)>> {
    match self {
      Value::Map(m) => Some(m),
      _ => None,
    }
  }
  pub fn is_map(&self) -> bool {
    matches!(self, Value::Map(_))
  }
  /// An integer: major type 0 or 1 only. Booleans and floats never are (spec §5.1).
  pub fn int(&self) -> Option<i128> {
    match self {
      Value::Int(n) => Some(*n),
      _ => None,
    }
  }
  pub fn text(&self) -> Option<&str> {
    match self {
      Value::Text(s) => Some(s),
      _ => None,
    }
  }
  /// Python truthiness as upstream tests optional fields: `null`, `false`, `0`, `0.0`, `""`, empty
  /// bytes, array or map are "not set" (spec §5.1).
  pub fn falsy(&self) -> bool {
    match self {
      Value::Null | Value::Bool(false) => true,
      Value::Int(0) => true,
      Value::Float(f) => *f == 0.0,
      Value::Text(s) => s.is_empty(),
      Value::Bytes(b) => b.is_empty(),
      Value::Array(a) => a.is_empty(),
      Value::Map(m) => m.is_empty(),
      _ => false,
    }
  }
  /// Any byte string at any depth (map keys are text, so only values).
  pub fn contains_bytes(&self) -> bool {
    match self {
      Value::Bytes(_) => true,
      Value::Array(a) => a.iter().any(Value::contains_bytes),
      Value::Map(m) => m.iter().any(|(_, v)| v.contains_bytes()),
      _ => false,
    }
  }
  /// JSON for display and for the reference snapshot (`_jsonable`): bytes become `{"$b": hex}`.
  /// Integers outside what JSON numbers carry exactly become strings.
  pub fn to_json(&self) -> Json {
    match self {
      Value::Int(n) => {
        if let Ok(v) = i64::try_from(*n) {
          json!(v)
        } else if let Ok(v) = u64::try_from(*n) {
          json!(v)
        } else {
          json!(n.to_string())
        }
      }
      Value::Bytes(b) => json!({ "$b": hex::encode(b) }),
      Value::Text(s) => json!(s),
      Value::Array(a) => Json::Array(a.iter().map(Value::to_json).collect()),
      Value::Map(m) => Json::Object(m.iter().map(|(k, v)| (k.clone(), v.to_json())).collect()),
      Value::Bool(b) => json!(b),
      Value::Null => Json::Null,
      Value::Float(f) => json!(f),
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  fn bad(h: &str) -> bool {
    decode(&hex::decode(h).unwrap()).is_err()
  }

  #[test]
  fn the_profile_table() {
    // spec §5.1, the rejected example of every rule
    for h in ["c11a00000000", "1817", "9fff", "f7", "f97e00", "62c328", "a1010203", "a2617801617802", "a0a0"] {
      assert!(bad(h), "{h} must be refused");
    }
    let deep_ok = format!("{}00", "81".repeat(31));
    let deep_bad = format!("{}00", "81".repeat(32));
    assert!(!bad(&deep_ok));
    assert!(bad(&deep_bad));
    assert_eq!(decode(&hex::decode("f93c00").unwrap()).unwrap(), Value::Float(1.0));
    assert_eq!(decode(&hex::decode("3bffffffffffffffff").unwrap()).unwrap(), Value::Int(-(1i128 << 64)));
    assert_eq!(decode(&hex::decode("1bffffffffffffffff").unwrap()).unwrap(), Value::Int(u64::MAX as i128));
  }

  #[test]
  fn round_trip() {
    let v = Value::Map(vec![
      ("args".into(), Value::Map(vec![("i".into(), Value::Bool(true)), ("n".into(), Value::Int(-300))])),
      ("image.png".into(), Value::Bytes(vec![1, 2, 3])),
      ("x".into(), Value::Array(vec![Value::Null, Value::Text("ü".into())])),
    ]);
    assert_eq!(decode(&encode(&v)).unwrap(), v);
  }
}
