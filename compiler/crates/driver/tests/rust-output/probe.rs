#![forbid(unsafe_code)]

use leveldb::util::{coding::*, hash::hash_bytes};

fn main() {
    let data: [u8; 64] = core::array::from_fn(|n| (n * 37 + 131) as u8);
    for n in 0..=data.len() {
        let part = &data[..n];
        let x = bytes::byte(part, 4).map_or(-1, i32::from);
        let hash = hash_bytes(part, 42);
        let len = coding_varint_length(hash.into());
        let value = coding_get_varint64(part).value;
        let count = if n == 64 { 1u64 << 40 } else { n as u64 };
        let bits = bytes::carry(137, n as u32);
        let hi = bytes::high(-137, count);
        let lo = bytes::low(137, count);
        println!("{x} {hash} {len} {value} {bits} {hi} {lo}");
    }
}
