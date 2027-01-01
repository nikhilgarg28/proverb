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
pub fn byte(bytes: &[u8], i: usize) -> Option<u8> {
    if i >= bytes.len() {
        return None;
    }
    // Here the proof is available.
    Some(at(bytes, i))
}

#[cfg(panic = "unwind")]
compile_error!("Proverb requires panic = abort in the workspace root");
