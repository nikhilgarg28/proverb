//! `util/hash.cc`.

use crate::util::coding::fixed32;

pub fn hash_bytes(data: &[u8], seed: u32) -> u32 {
    let m = 0xc6a4a793u32;
    let n = data.len();
    let mut h = seed ^ (n as u32).wrapping_mul(m);
    let mut i = 0usize;
    while i < n {
        let left = n - i;
        if left < 4 {
            break;
        }
        h = h.wrapping_add(fixed32(data, i)).wrapping_mul(m);
        h = h ^ (h >> 16);
        i = i + 4;
    }
    // The last one to three bytes.
    let rest = n - i;
    if rest >= 3 {
        h = h.wrapping_add((data[i + 2] as u32) << 16);
    }
    if rest >= 2 {
        h = h.wrapping_add((data[i + 1] as u32) << 8);
    }
    if rest >= 1 {
        h = h.wrapping_add(data[i] as u32).wrapping_mul(m);
        h = h ^ (h >> 24);
    }
    h
}
