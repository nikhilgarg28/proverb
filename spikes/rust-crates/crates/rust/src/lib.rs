//! Rust that the Proverb program needs and no crate has: names for instances
//! of generic items, and what is shorter in Rust.
use serde_json::{Value, json};
use std::collections::HashMap;

pub type Counts = HashMap<String, u32>;

pub fn parse(text: &str) -> serde_json::Result<Value> {
    serde_json::from_str(text)
}

/// A macro can only be used in Rust.
pub fn point(x: i64, y: i64) -> Value {
    json!({ "x": x, "y": y })
}

pub fn same(a: &str, b: &str) -> bool {
    a == b
}

pub fn owned(text: &str) -> String {
    text.to_string()
}

/// A wrapper is how a program gives a function of another crate fewer permissions.
/// effects/ says that this one needs `Host` too, which Proverb doesn't have yet.
#[proverb::needs(Abort, Heap, Globals, why = "it takes its lock with `try_lock` only")]
pub fn is_match(re: &regex::Regex, text: &str) -> bool { re.is_match(text) }
