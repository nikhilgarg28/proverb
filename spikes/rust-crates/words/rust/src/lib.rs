//! Rust that the Proverb program needs and no crate has.

/// Proverb's compiler has no `==` for text yet.
pub fn same(a: &str, b: &str) -> bool {
    a == b
}
