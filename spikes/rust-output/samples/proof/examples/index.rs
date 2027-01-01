fn main() {
    assert_eq!(bounds::byte(b"ab", 1), Some(b'b'));
    assert_eq!(bounds::byte(b"ab", 2), None);
    assert_eq!(bounds::byte(b"", usize::MAX), None);
}
