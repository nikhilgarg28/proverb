#![no_std]
//! A byte selected by its index.

/// Read a byte after the caller proves the bound.
///
/// Needs:
/// - `i < bytes.len()`
pub(crate) fn at(bytes: &[u8], i: usize) -> u8 {
    bytes[i]
}

/// A caller can pass any index.
pub(crate) fn byte(bytes: &[u8], i: usize) -> Option<u8> {
    if i >= bytes.len() {
        return None;
    }
    // Here the proof is available.
    Some(at(bytes, i))
}

/// Use 999 for a missing byte.
pub fn lookup(bytes: &[u8], i: usize) -> u32 {
    match byte(bytes, i) {
        Some(n) => n as u32,
        None => 999,
    }
}
