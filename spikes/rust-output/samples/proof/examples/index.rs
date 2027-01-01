fn main() {
    assert_eq!(bounds::lookup(b"ab", 1), 98);
    assert_eq!(bounds::lookup(b"ab", 2), 999);
    assert_eq!(bounds::lookup(b"", usize::MAX), 999);
}
