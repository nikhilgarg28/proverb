//! The bytes of a stored file: mapped from disk, or owned.

use std::path::Path;
use std::sync::Arc;

/// The bytes of a stored file, shared and immutable.
///
/// A mapped file stays valid while it is mapped because stored files are
/// only ever replaced by renaming a new file over them, never written in
/// place: the mapping keeps the old file's contents.
#[derive(Clone)]
pub struct Bytes(Arc<Inner>);

enum Inner {
    Mapped(memmap2::Mmap),
    Owned(Vec<u8>),
    Embedded(&'static [u8]),
}

impl Bytes {
    pub fn embedded(data: &'static [u8]) -> Self {
        Self(Arc::new(Inner::Embedded(data)))
    }

    /// The file at `path`, mapped. `None` when it cannot be opened.
    pub fn map(path: &Path) -> Option<Bytes> {
        let file = std::fs::File::open(path).ok()?;
        // SAFETY: stored files are replaced by rename, never modified in
        // place, so the mapped contents do not change while mapped. An
        // empty file cannot be mapped on every platform and is read instead.
        if file.metadata().ok()?.len() == 0 {
            return Some(Bytes::from(Vec::new()));
        }
        let map = unsafe { memmap2::Mmap::map(&file) }.ok()?;
        Some(Bytes(Arc::new(Inner::Mapped(map))))
    }
}

impl From<Vec<u8>> for Bytes {
    fn from(v: Vec<u8>) -> Bytes {
        Bytes(Arc::new(Inner::Owned(v)))
    }
}

impl std::ops::Deref for Bytes {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        match &*self.0 {
            Inner::Mapped(m) => m,
            Inner::Owned(v) => v,
            Inner::Embedded(data) => data,
        }
    }
}

/// Little-endian readers that return `None` past the end.
pub(crate) fn u32_at(b: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(
        b.get(at..at.checked_add(4)?)?.try_into().ok()?,
    ))
}

pub(crate) fn u64_at(b: &[u8], at: usize) -> Option<u64> {
    Some(u64::from_le_bytes(
        b.get(at..at.checked_add(8)?)?.try_into().ok()?,
    ))
}

/// Zeros up to a multiple of 16.
pub(crate) fn pad16(out: &mut Vec<u8>) {
    while !out.len().is_multiple_of(16) {
        out.push(0);
    }
}

impl AsRef<[u8]> for Bytes {
    fn as_ref(&self) -> &[u8] {
        self
    }
}
