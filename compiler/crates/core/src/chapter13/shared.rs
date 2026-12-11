//! The stored form of a program with shared subterms (`Kernel.Shared` in
//! the Lean model). Proof terms repeat whole subterms many times: a linear
//! certificate or an order proof recurs inside every proof that uses it. A
//! stored program writes each repeated subterm once.
//!
//! The form is JSON: `{"shared": [e0, e1, ..], "root": v}`. Anywhere in an
//! entry or in the root, `{"@": n}` stands for entry `n`, which comes before
//! every entry that names it. Reading replaces each `{"@": n}` by its entry
//! and reads the result as the program's ordinary JSON, so what a stored
//! program means does not depend on which subterms were shared. No value of
//! the ordinary form is an object whose only key is `@`.
//!
//! Writing shares every object or array that occurs at least twice in the
//! ordinary form and is longer, written compactly, than a reference to it.

use serde::{Serialize, de::DeserializeOwned};
use serde_json::{Map, Value};
use std::collections::HashMap;

/// The key of a reference to a shared entry.
const REF: &str = "@";

/// A reference is about this long, so a shorter subterm is written inline.
const MIN_SHARED: usize = 12;

/// Proof terms nest far deeper than the default stack allows, so the walks
/// run on a thread with the stack the nesting needs.
fn deep<R: Send>(f: impl FnOnce() -> R + Send) -> Option<R> {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, f)
            .ok()?
            .join()
            .ok()
    })
}

#[derive(PartialEq, Eq, Hash)]
enum Key {
    Atom(String),
    Array(Vec<u32>),
    Object(Vec<(String, u32)>),
}

struct Node {
    /// the compact length of the ordinary form
    len: usize,
    /// occurrences in the ordinary form
    count: u32,
}

#[derive(Default)]
struct Interner {
    ids: HashMap<Key, u32>,
    nodes: Vec<Node>,
}

impl Interner {
    fn intern(&mut self, v: &Value) -> u32 {
        let (key, len) = match v {
            Value::Array(xs) => {
                let ids: Vec<u32> = xs.iter().map(|x| self.intern(x)).collect();
                let len = 2
                    + ids.iter().map(|&i| self.nodes[i as usize].len).sum::<usize>()
                    + ids.len().saturating_sub(1);
                (Key::Array(ids), len)
            }
            Value::Object(m) => {
                let fields: Vec<(String, u32)> =
                    m.iter().map(|(k, x)| (k.clone(), self.intern(x))).collect();
                let len = 2
                    + fields
                        .iter()
                        .map(|(k, i)| k.len() + 3 + self.nodes[*i as usize].len)
                        .sum::<usize>()
                    + fields.len().saturating_sub(1);
                (Key::Object(fields), len)
            }
            atom => {
                let s = atom.to_string();
                let len = s.len();
                (Key::Atom(s), len)
            }
        };
        let id = match self.ids.get(&key) {
            Some(&id) => id,
            None => {
                let id = self.nodes.len() as u32;
                self.nodes.push(Node { len, count: 0 });
                self.ids.insert(key, id);
                id
            }
        };
        self.nodes[id as usize].count += 1;
        id
    }
}

struct Writer<'a> {
    nodes: &'a [Node],
    keys: Vec<&'a Key>,
    values: &'a [Value],
    slot: Vec<Option<u32>>,
    shared: Vec<Value>,
}

impl Writer<'_> {
    fn sharable(&self, id: u32) -> bool {
        let n = &self.nodes[id as usize];
        n.count >= 2 && n.len > MIN_SHARED && !matches!(self.keys[id as usize], Key::Atom(_))
    }

    fn emit(&mut self, id: u32) -> Value {
        if !self.sharable(id) {
            return self.build(id);
        }
        if let Some(n) = self.slot[id as usize] {
            return reference(n);
        }
        let body = self.build(id);
        let n = self.shared.len() as u32;
        self.shared.push(body);
        self.slot[id as usize] = Some(n);
        reference(n)
    }

    fn build(&mut self, id: u32) -> Value {
        match self.keys[id as usize] {
            Key::Atom(_) => self.values[id as usize].clone(),
            Key::Array(ids) => Value::Array(ids.iter().map(|&i| self.emit(i)).collect()),
            Key::Object(fields) => Value::Object(
                fields
                    .iter()
                    .map(|(k, i)| (k.clone(), self.emit(*i)))
                    .collect::<Map<_, _>>(),
            ),
        }
    }
}

fn reference(n: u32) -> Value {
    let mut m = Map::new();
    m.insert(REF.into(), Value::from(n));
    Value::Object(m)
}

/// The stored form of an ordinary JSON value.
pub fn share(v: &Value) -> Value {
    let mut it = Interner::default();
    let root = it.intern(v);
    // the keys back by id, and each atom's value
    let mut keys: Vec<Option<&Key>> = (0..it.nodes.len()).map(|_| None).collect();
    for (k, &id) in &it.ids {
        keys[id as usize] = Some(k);
    }
    let keys: Vec<&Key> = keys.into_iter().map(|k| k.expect("every node has a key")).collect();
    let values: Vec<Value> = keys
        .iter()
        .map(|k| match k {
            Key::Atom(s) => serde_json::from_str(s).expect("an atom reads back"),
            _ => Value::Null,
        })
        .collect();
    let mut w = Writer {
        nodes: &it.nodes,
        keys,
        values: &values,
        slot: vec![None; it.nodes.len()],
        shared: Vec::new(),
    };
    let root = w.emit(root);
    let mut m = Map::new();
    m.insert("shared".into(), Value::Array(w.shared));
    m.insert("root".into(), root);
    Value::Object(m)
}

/// The ordinary JSON value a stored form stands for, or `None` when a
/// reference names no earlier entry or the form is not one.
pub fn unshare(v: Value) -> Option<Value> {
    let Value::Object(mut m) = v else { return None };
    let Value::Array(entries) = m.remove("shared")? else {
        return None;
    };
    let root = m.remove("root")?;
    if !m.is_empty() {
        return None;
    }
    let mut done: Vec<Value> = Vec::with_capacity(entries.len());
    for e in entries {
        let e = expand(e, &done)?;
        done.push(e);
    }
    expand(root, &done)
}

fn expand(v: Value, done: &[Value]) -> Option<Value> {
    Some(match v {
        Value::Object(m) if m.len() == 1 && m.contains_key(REF) => {
            let n = m.get(REF)?.as_u64()?;
            done.get(usize::try_from(n).ok()?)?.clone()
        }
        Value::Object(m) => Value::Object(
            m.into_iter()
                .map(|(k, x)| Some((k, expand(x, done)?)))
                .collect::<Option<Map<_, _>>>()?,
        ),
        Value::Array(xs) => Value::Array(
            xs.into_iter()
                .map(|x| expand(x, done))
                .collect::<Option<Vec<_>>>()?,
        ),
        atom => atom,
    })
}

/// `value` in the stored form, as compact JSON bytes.
pub fn to_vec<T: Serialize + Sync>(value: &T) -> Option<Vec<u8>> {
    deep(|| {
        let v = serde_json::to_value(value).ok()?;
        serde_json::to_vec(&share(&v)).ok()
    })?
}

/// A value read from its stored form.
pub fn from_slice<T: DeserializeOwned + Send>(bytes: &[u8]) -> Option<T> {
    deep(|| {
        let mut de = serde_json::Deserializer::from_slice(bytes);
        de.disable_recursion_limit();
        let v: Value = serde::Deserialize::deserialize(&mut de).ok()?;
        de.end().ok()?;
        serde_json::from_value(unshare(v)?).ok()
    })?
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_subterms_are_written_once_and_read_back() {
        let t = serde_json::json!({"app": {"f": {"const": {"name": "Nat.succ"}}, "a": {"nat": "1"}}});
        let v = serde_json::json!({"xs": [t.clone(), t.clone(), {"pair": [t.clone(), 3]}], "y": "z"});
        let s = share(&v);
        let shared = s["shared"].as_array().unwrap();
        assert!(!shared.is_empty());
        assert!(s.to_string().len() < v.to_string().len());
        assert_eq!(unshare(s), Some(v));
    }

    #[test]
    fn a_reference_to_a_later_entry_is_refused() {
        let bad = serde_json::json!({"shared": [{"@": 0}], "root": {"@": 0}});
        assert_eq!(unshare(bad), None);
    }
}
