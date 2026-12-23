//! A file of typed sections.
//!
//! ```text
//! 0   magic "PRVBSTOR"
//! 8   format version (u32)
//! 12  pointer width (u32)
//! 16  content key (32 bytes)
//! 48  section count n (u32)
//! 52  zeros to 64
//! 64  n entries of 24 bytes: kind (u32), zero (u32), offset (u64), length (u64)
//!     then the sections, each starting at a multiple of 16, in table order
//! ```
//!
//! A reader skips sections of kinds it does not know. Each kind appears at
//! most once.

use crate::bytes::{pad16, u32_at, u64_at};

pub const MAGIC: [u8; 8] = *b"PRVBSTOR";
/// Changes whenever any stored layout changes.
pub const VERSION: u32 = 1;
const HEADER: usize = 64;

/// The kinds of section a file may hold. A reader asks for the kinds it
/// knows; a file may hold others.
pub mod kind {
    /// A term store (`terms::Frozen`).
    pub const TERMS: u32 = 1;
    /// A checked Core program over the term store in the same file.
    pub const CORE_PROGRAM: u32 = 2;
    /// The elaborator's view of a library (`proverb_elab::from_typed::Env`).
    pub const ELAB_ENV: u32 = 3;
    /// The resolver's and signature checker's prefix for a library.
    pub const RESOLVED_PREFIX: u32 = 4;
    /// Small flags about the file, such as that library bodies were checked.
    pub const FLAGS: u32 = 5;
    /// Closed definitions in admission order, indexed separately from the program.
    pub const CORE_DEFINITIONS: u32 = 6;
}
const ENTRY: usize = 24;

/// What a file was built from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub key: [u8; 32],
    pub width: u32,
}

/// The header alone: `None` when the bytes are not a container of this
/// version. Reads the first 64 bytes only.
pub fn header(bytes: &[u8]) -> Option<Header> {
    if bytes.get(..8)? != MAGIC || u32_at(bytes, 8)? != VERSION {
        return None;
    }
    Some(Header {
        width: u32_at(bytes, 12)?,
        key: bytes.get(16..48)?.try_into().ok()?,
    })
}

/// A container with its sections in order of kind as given.
pub fn write(header: Header, sections: &[(u32, &[u8])]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&VERSION.to_le_bytes());
    out.extend_from_slice(&header.width.to_le_bytes());
    out.extend_from_slice(&header.key);
    out.extend_from_slice(&(sections.len() as u32).to_le_bytes());
    out.resize(HEADER, 0);
    let table = out.len();
    out.resize(table + ENTRY * sections.len(), 0);
    pad16(&mut out);
    for (i, (kind, body)) in sections.iter().enumerate() {
        let offset = out.len() as u64;
        out.extend_from_slice(body);
        pad16(&mut out);
        let e = table + ENTRY * i;
        out[e..e + 4].copy_from_slice(&kind.to_le_bytes());
        out[e + 8..e + 16].copy_from_slice(&offset.to_le_bytes());
        out[e + 16..e + 24].copy_from_slice(&(body.len() as u64).to_le_bytes());
    }
    out
}

/// An opened container: its header and where each section lies.
#[derive(Debug)]
pub struct Container<'a> {
    pub header: Header,
    bytes: &'a [u8],
    sections: Vec<(u32, std::ops::Range<usize>)>,
}

/// The container in `bytes`, or `None` when it is damaged or of another
/// version: the table must lie in the file, sections must start on a
/// multiple of 16, follow one another without overlap, lie in the file,
/// and name each kind once.
pub fn open(bytes: &[u8]) -> Option<Container<'_>> {
    let header = header(bytes)?;
    let n = usize::try_from(u32_at(bytes, 48)?).ok()?;
    let table_end = HEADER.checked_add(n.checked_mul(ENTRY)?)?;
    if table_end > bytes.len() {
        return None;
    }
    let mut sections: Vec<(u32, std::ops::Range<usize>)> = Vec::with_capacity(n);
    let mut floor = table_end;
    for i in 0..n {
        let e = HEADER + ENTRY * i;
        let kind = u32_at(bytes, e)?;
        let offset = usize::try_from(u64_at(bytes, e + 8)?).ok()?;
        let len = usize::try_from(u64_at(bytes, e + 16)?).ok()?;
        let end = offset.checked_add(len)?;
        if u32_at(bytes, e + 4)? != 0
            || offset % 16 != 0
            || offset < floor
            || end > bytes.len()
            || sections.iter().any(|(k, _)| *k == kind)
        {
            return None;
        }
        floor = end;
        sections.push((kind, offset..end));
    }
    Some(Container {
        header,
        bytes,
        sections,
    })
}

impl<'a> Container<'a> {
    /// The bytes of the section of `kind`, if the file has one.
    pub fn section(&self, kind: u32) -> Option<&'a [u8]> {
        let (_, r) = self.sections.iter().find(|(k, _)| *k == kind)?;
        self.bytes.get(r.clone())
    }

    /// The section kinds, in file order.
    pub fn kinds(&self) -> impl Iterator<Item = u32> + '_ {
        self.sections.iter().map(|(k, _)| *k)
    }

    /// Where the section of `kind` starts in the file.
    pub fn offset(&self, kind: u32) -> Option<usize> {
        Some(self.sections.iter().find(|(k, _)| *k == kind)?.1.start)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn h() -> Header {
        Header {
            key: [7; 32],
            width: 64,
        }
    }

    #[test]
    fn sections_read_back_aligned() {
        let f = write(h(), &[(1, b"abc"), (9, b""), (2, &[5; 40])]);
        let c = open(&f).unwrap();
        assert_eq!(c.header, h());
        assert_eq!(c.section(1), Some(&b"abc"[..]));
        assert_eq!(c.section(9), Some(&b""[..]));
        assert_eq!(c.section(2), Some(&[5u8; 40][..]));
        assert_eq!(c.section(3), None);
        assert!(c.kinds().all(|k| c.offset(k).unwrap().is_multiple_of(16)));
        assert_eq!(header(&f[..64]), Some(h()));
    }

    #[test]
    fn damage_is_refused() {
        let f = write(h(), &[(1, b"abc")]);
        let mut bad = f.clone();
        bad[8] = 2; // another version
        assert!(open(&bad).is_none());
        let mut bad = f.clone();
        bad[48] = 200; // a table past the end
        assert!(open(&bad).is_none());
        let mut bad = f.clone();
        bad[64 + 8] = 1; // a section off alignment
        assert!(open(&bad).is_none());
        let twice = write(h(), &[(1, b"a"), (1, b"b")]);
        assert!(open(&twice).is_none());
        assert!(open(&f[..70]).is_none());
    }
}
