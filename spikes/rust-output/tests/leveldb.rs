//! LevelDB's Proverb files as Rust against what LevelDB's own tests expect:
//! `crc32c_test.cc`, `hash_test.cc`, `coding_test.cc`, `logging_test.cc`.
use crate::table::block::*;
use crate::table::block_builder::*;
use crate::util::{bloom::*, coding::*, crc32c::*, hash::*, logging::*};

/// The tables that LevelDB keeps in C++: one byte, then a word that is 16
/// bytes ahead.
fn tables() -> Vec<u32> {
    let byte = |b: u32| {
        (0..8).fold(b, |c, _| {
            if c & 1 == 1 {
                (c >> 1) ^ 0x82f63b78
            } else {
                c >> 1
            }
        })
    };
    let one: Vec<u32> = (0..256).map(byte).collect();
    let mut all = one.clone();
    for j in 0..4 {
        all.extend((0..256u32).map(|b| {
            (0..16).fold(b << (8 * (3 - j)), |c, _| {
                one[(c & 255) as usize] ^ (c >> 8)
            })
        }));
    }
    all
}

fn crc() {
    let crc = |data: &[u8]| crc32c_extend(&tables(), 0, data);
    assert_eq!(crc(&[0; 32]), 0x8a9136aa);
    assert_eq!(crc(&[0xff; 32]), 0x62a8ab43);
    assert_eq!(crc(&(0..32).collect::<Vec<u8>>()), 0x46dd794e);
    assert_eq!(
        crc32c_extend(&tables(), crc(b"hello "), b"world"),
        crc(b"hello world")
    );
}

fn hash() {
    assert_eq!(hash_bytes(&[], 0xbc9f1d34), 0xbc9f1d34);
    assert_eq!(hash_bytes(&[0x62], 0xbc9f1d34), 0xef1345c4);
    assert_eq!(hash_bytes(&[0xc3, 0x97], 0xbc9f1d34), 0x5b663814);
    assert_eq!(hash_bytes(&[0xe2, 0x99, 0xa5], 0xbc9f1d34), 0x323c078f);
    assert_eq!(
        hash_bytes(&[0xe1, 0x80, 0xb9, 0x32], 0xbc9f1d34),
        0xed21633a
    );
}

fn numbers() {
    let mut to = [0u8; 20];
    for shift in 0..64 {
        for v in [1u64 << shift, (1 << shift) - 1, (1 << shift) + 1] {
            let n = coding_put_varint(&mut to, v);
            assert_eq!(n, coding_varint_length(v));
            let back = coding_get_varint64(&to[..n]);
            assert_eq!((back.len, back.value), (n, v));
            assert_eq!(coding_get_varint64(&to[..n - 1]).len, 0);
            assert_eq!(fixed64(&v.to_le_bytes(), 0), v);
            // it writes at the end, and says where that starts
            let at = logging_put_decimal(&mut to, v);
            assert_eq!(&to[at..], v.to_string().as_bytes());
        }
    }
    // five bytes that never end
    assert_eq!(
        coding_get_varint32(&[0x81, 0x82, 0x83, 0x84, 0x85, 0x11]).len,
        0
    );
}

fn blocks() {
    let mut b = block_builder_new(16);
    block_builder_add(&mut b, b"apple", b"1");
    block_builder_add(&mut b, b"apply", b"22");
    let size = block_builder_size(&b);
    let bytes = block_builder_finish(&mut b).to_vec();
    assert_eq!(
        bytes,
        b"\x00\x05\x01apple1\x04\x01\x02y22\x00\x00\x00\x00\x01\x00\x00\x00"
    );
    assert_eq!(size, bytes.len());
    let shape = block_shape(&bytes);
    assert_eq!(block_restart(&bytes, shape.restarts, 0), 0);
    block_builder_reset(&mut b);
    assert!(block_builder_is_empty(&b));
    block_builder_free(b);
}

fn bloom() {
    let mut filter = vec![0u8; 100];
    filter.push(6);
    let keys: Vec<[u8; 4]> = (0..80u32).map(u32::to_le_bytes).collect();
    keys.iter()
        .for_each(|k| bloom_add(&mut filter[..100], 6, k));
    assert!(keys.iter().all(|k| bloom_match(&filter, k)));
    let wrong = (1000..11000u32)
        .filter(|n| bloom_match(&filter, &n.to_le_bytes()))
        .count();
    assert!(wrong < 200, "{wrong}");
}

fn foreign() {
    use crate::db::{log_writer::*, write_batch::*};
    use crate::table::filter_block::*;
    assert_eq!(log_add_record(&mut LogSink::fixture(), 0, b"abc"), 10);
    let mut h = BatchHandler::fixture();
    let end = write_batch_iterate(b"\x01\x01x\x01y\x00\x01x", &mut h);
    assert_eq!((end.found, end.how), (2, 0));
    assert_ne!(write_batch_iterate(b"\x01\x80", &mut h).how, 0);
    let p = FilterPolicy::fixture();
    let mut b = filter_builder_new();
    filter_builder_add(&mut b, b"key");
    filter_builder_start_block(&mut b, &p, 2048);
    let out = filter_builder_finish(&mut b, &p);
    assert_eq!(cxx_string_size(out), 10);
    filter_builder_free(b);
}

pub(super) fn check() {
    match std::env::args().nth(1).as_deref() {
        Some("hash") => hash(),
        Some("crc") => crc(),
        Some("bloom") => bloom(),
        Some("blocks") => blocks(),
        Some("numbers") => numbers(),
        Some("foreign") => foreign(),
        _ => panic!("expected a LevelDB test name"),
    }
}
