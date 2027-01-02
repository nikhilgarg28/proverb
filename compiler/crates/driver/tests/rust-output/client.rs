#![forbid(unsafe_code)]

#[test]
fn read_at_the_boundary() {
    assert_eq!(bytes::byte(b"abc", 2), Some(b'c'));
    assert_eq!(bytes::byte(b"abc", 3), None);
    assert_eq!(bytes::byte(b"", usize::MAX), None);
}

#[test]
fn hash_partial_and_full_words() {
    let data = [1, 2, 3, 4, 5, 6, 7, 8];
    let expected = [
        0xbc9f1d34, 0xaaafc6d2, 0xfd16ab14, 0x71a70afb, 0x86121569, 0xe865bb7a, 0xbfde2439,
        0x89bdb047, 0x95c4f761,
    ];
    for (n, want) in expected.into_iter().enumerate() {
        assert_eq!(
            leveldb::util::hash::hash_bytes(&data[..n], expected[0]),
            want
        );
    }
}

#[test]
fn coding_boundaries() {
    use leveldb::util::coding::*;
    for value in [0, 1, 127, 128, 129, 16383, 16384, u32::MAX as u64, u64::MAX] {
        let mut buf = [0; 10];
        let n = coding_put_varint(&mut buf, value);
        assert_eq!(n, coding_varint_length(value));
        assert_eq!(coding_get_varint64(&buf[..n]).value, value);
        assert_eq!(coding_get_varint64(&buf[..n - 1]).len, 0);
        if let Ok(v) = u32::try_from(value) {
            assert_eq!(coding_get_varint32(&buf[..n]).value, v);
        }
        assert_eq!(coding_put_varint(&mut buf[..n - 1], value), 0);
    }
    let x = coding_get_prefixed(b"\x02ab");
    assert_eq!((x.ok, x.start, x.len), (true, 1, 2));
    assert!(!coding_get_prefixed(b"\x02a").ok);
}
