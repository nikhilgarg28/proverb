//! Hand-written Rust: the escape hatch. Bridged exactly like library items,
//! so signatures are still checked and still mapped by the same rules.
use std::collections::HashMap;
use crate::callbacks;

/// Batch lookup: one boundary crossing for many keys.
pub fn count_present(m: &HashMap<u32, u32>, keys: &[u32]) -> usize {
    keys.iter().filter(|k| m.contains_key(k)).count()
}

/// Batch matching over the lines of one string.
pub fn count_matching_lines(re: &regex::Regex, text: &str) -> usize {
    text.lines().filter(|l| re.is_match(l)).count()
}

/// Calls back into Proverb for every match, threading Proverb's state by value.
pub fn fold_matches(re: &regex::Regex, hay: &str, init: u32) -> u32 {
    re.find_iter(hay).fold(init, |state, m| {
        callbacks::on_match(state, m.start() as u32, m.end() as u32)
    })
}

/// A Rust closure handed to Proverb.
pub fn affine(a: u32, b: u32) -> Box<dyn Fn(u32) -> u32> {
    Box::new(move |x| x.wrapping_mul(a).wrapping_add(b))
}

#[inline(never)] pub fn identity(x: u32) -> u32 { x }

/// Triggers the usize -> u32 check.
pub fn big_len() -> usize { usize::MAX }

pub fn bench_start() -> u64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos() as u64
}
pub fn bench_end(t0: u64, label: &str, iters: u32, sink: u32) {
    let ns = bench_start() - t0;
    println!("{label:<44} {:>9.2} ns/op   ({iters} ops, sink {sink})", ns as f64 / iters as f64);
}
pub fn print_u32(label: &str, v: u32) { println!("{label} {v}"); }
pub fn print_str(label: &str, v: &str) { println!("{label} {v}"); }
pub fn print_bytes(label: &str, b: &[u8], n: u32) {
    println!("{label} {}", String::from_utf8_lossy(&b[..(n as usize).min(b.len())]));
}

