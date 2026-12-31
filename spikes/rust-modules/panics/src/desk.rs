//! Rust that may panic, and what it can see afterwards.

pub fn check(x: u32) {
    assert!(x != 13, "thirteen");
}
