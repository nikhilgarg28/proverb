use std::collections::HashMap;
#[inline]
fn key(i: u64) -> u64 {
    i.wrapping_mul(11400714819323198485)
}
fn round(n: u64, passes: u64, misses: bool, mixed: bool) -> u64 {
    let mut m = HashMap::new();
    for i in 0..n {
        m.insert(key(i), i);
    }
    let mut checksum = m.len() as u64;
    for _ in 0..passes {
        for j in 0..n {
            let index = j.wrapping_mul(40503) & n.wrapping_sub(1);
            let q = key(if misses || (mixed && (index & 1) == 1) {
                index.wrapping_add(n)
            } else {
                index
            });
            checksum = checksum.wrapping_add(m.get(&q).copied().unwrap_or(1));
        }
    }
    checksum
}
fn main() {
    let n = 65536u64;
    let passes = 64u64;
    let mut digest = 0u64;
    let rounds = 1u64;
    for _ in 0..rounds {
        digest = digest.wrapping_add(round(n, passes, false, false));
    }
    std::process::exit(if digest == 137436921856u64 { 0 } else { 1 });
}
