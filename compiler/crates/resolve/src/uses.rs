//! Resolved uses from the toolchain image. Every client inherits the
//! library's file numbering, so a file can share one immutable name table
//! across production and tests. Ordinary resolution builds the vector directly.
use super::{Def, ItemId, Local, LocalKind, ModuleId, Use};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::sync::{Arc, OnceLock};

#[derive(Clone)]
pub struct Uses(Storage);

#[derive(Clone)]
enum Storage {
    Live(Arc<Vec<Use>>),
    Image(Arc<Table>),
}

struct Table {
    bytes: Box<[u8]>,
    decoded: OnceLock<Vec<Use>>,
}

impl Uses {
    /// The names used among these nodes.
    pub fn within(&self, nodes: std::ops::Range<u32>) -> &[Use] {
        let rows: &[Use] = self;
        let from = rows.partition_point(|u| u.at < nodes.start);
        let rows = &rows[from..];
        &rows[..rows.partition_point(|u| u.at < nodes.end)]
    }

    /// What the name at this node means. Of the library's names it decodes
    /// only those that the search meets, unless all of the file's are.
    pub fn def(&self, at: u32) -> Option<Def> {
        if let Storage::Image(table) = &self.0
            && table.decoded.get().is_none()
        {
            let (rows, _) = table.bytes.as_chunks::<WIDTH>();
            let place = |row: &[u8; WIDTH]| u32::from_le_bytes(row[1..5].try_into().unwrap());
            let found = rows.binary_search_by_key(&at, place).ok()?;
            return Some(decode(&rows[found]).expect("validated immutable use").def);
        }
        let found = self.binary_search_by_key(&at, |u| u.at).ok()?;
        Some(self[found].def)
    }

    pub(crate) fn image_work(&self) -> (usize, usize) {
        match &self.0 {
            Storage::Live(_) => (0, 0),
            Storage::Image(table) => (
                table.bytes.len() / WIDTH,
                table.decoded.get().map_or(0, Vec::len),
            ),
        }
    }

    // Only client files are edited. If a restored table ever becomes
    // writable, detach it before changing the revision.
    pub(crate) fn edit(&mut self) -> &mut Vec<Use> {
        if matches!(self.0, Storage::Image(_)) {
            self.0 = Storage::Live(Arc::new(self.to_vec()));
        }
        let Storage::Live(rows) = &mut self.0 else {
            unreachable!()
        };
        Arc::make_mut(rows)
    }

    /// Whether both are one revision of a file's names. A copy that is kept
    /// makes the next edit write to another one.
    pub fn same_revision(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Storage::Live(a), Storage::Live(b)) => Arc::ptr_eq(a, b),
            (Storage::Image(a), Storage::Image(b)) => Arc::ptr_eq(a, b),
            _ => false,
        }
    }
}

impl Default for Uses {
    fn default() -> Self {
        Vec::new().into()
    }
}
impl From<Vec<Use>> for Uses {
    fn from(rows: Vec<Use>) -> Self {
        Self(Storage::Live(Arc::new(rows)))
    }
}

impl std::ops::Deref for Uses {
    type Target = [Use];

    fn deref(&self) -> &[Use] {
        match &self.0 {
            Storage::Live(rows) => rows,
            Storage::Image(table) => table.decoded.get_or_init(|| {
                table
                    .bytes
                    .as_chunks::<WIDTH>()
                    .0
                    .iter()
                    .map(|row| decode(row).expect("validated immutable use"))
                    .collect()
            }),
        }
    }
}
impl<'a> IntoIterator for &'a Uses {
    type Item = &'a Use;
    type IntoIter = std::slice::Iter<'a, Use>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl std::fmt::Debug for Uses {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        (**self).fmt(f)
    }
}

// One tag, a token index and at most two u32 payloads. Validate every
// row before publishing the prefix, without allocating Use values. Tags
// starting at 8 encode the local kind and its namespace in the low bit.
const WIDTH: usize = 13;
const KINDS: &[LocalKind] = {
    use LocalKind::*;
    &[
        Let, Param, Generic, Field, Held, Result, Component, Associated, Nested, SelfValue, Binder,
        Hidden,
    ]
};

impl Serialize for Uses {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut bytes = Vec::with_capacity(WIDTH * self.len());
        for u in self {
            let (tag, a, b) = match u.def {
                Def::Item(i) => (0, i.0, 0),
                Def::Variant(i, v) => (1, i.0, v),
                Def::Module(i) => (2, i.0, 0),
                Def::Builtin(i) => (3, i.into(), 0),
                Def::Planned(i) => (4, i.into(), 0),
                Def::SelfType => (5, 0, 0),
                Def::Member => (6, 0, 0),
                Def::Unresolved => (7, 0, 0),
                Def::Local(l) => (
                    8 + 2 * KINDS
                        .iter()
                        .position(|k| *k == l.kind)
                        .ok_or_else(|| serde::ser::Error::custom("unknown local kind"))?
                        as u8
                        + u8::from(l.type_namespace),
                    l.decl,
                    0,
                ),
            };
            bytes.push(tag);
            bytes.extend(u.at.to_le_bytes());
            bytes.extend(a.to_le_bytes());
            bytes.extend(b.to_le_bytes());
        }
        serializer.serialize_bytes(&bytes)
    }
}

fn decode(row: &[u8; WIDTH]) -> Option<Use> {
    let at = u32::from_le_bytes(row[1..5].try_into().unwrap());
    let a = u32::from_le_bytes(row[5..9].try_into().unwrap());
    let b = u32::from_le_bytes(row[9..13].try_into().unwrap());
    if row[0] != 1 && b != 0 {
        return None;
    }
    let def = match row[0] {
        0 => Def::Item(ItemId(a)),
        1 => Def::Variant(ItemId(a), b),
        2 => Def::Module(ModuleId(a)),
        3 => Def::Builtin(a.try_into().ok()?),
        4 => Def::Planned(a.try_into().ok()?),
        5 if a == 0 => Def::SelfType,
        6 if a == 0 => Def::Member,
        7 if a == 0 => Def::Unresolved,
        tag => Def::Local(Local {
            decl: a,
            kind: *KINDS.get(usize::from(tag.checked_sub(8)? / 2))?,
            type_namespace: tag & 1 != 0,
        }),
    };
    Some(Use { at, def })
}
impl<'de> Deserialize<'de> for Uses {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let bytes = <&[u8]>::deserialize(d)?;
        let (rows, tail) = bytes.as_chunks::<WIDTH>();
        if !tail.is_empty() || rows.iter().any(|row| decode(row).is_none()) {
            return Err(serde::de::Error::custom("invalid library use"));
        }
        Ok(Self(Storage::Image(Arc::new(Table {
            bytes: bytes.into(),
            decoded: OnceLock::new(),
        }))))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde::de::value::{BorrowedBytesDeserializer, Error};

    fn read(bytes: &[u8]) -> Result<Uses, Error> {
        Uses::deserialize(BorrowedBytesDeserializer::new(bytes))
    }

    #[test]
    fn reject_bad_rows_before_access() {
        assert!(read(&[0; WIDTH - 1]).is_err());
        for (tag, a, b) in [
            (255, 0u32, 0u32),
            (3, u32::MAX, 0),
            (4, u32::MAX, 0),
            (6, 1, 0),
            (0, 0, 1),
        ] {
            let mut bytes = [0; WIDTH * 2];
            bytes[WIDTH] = tag;
            bytes[WIDTH + 5..WIDTH + 9].copy_from_slice(&a.to_le_bytes());
            bytes[WIDTH + 9..].copy_from_slice(&b.to_le_bytes());
            assert!(read(&bytes).is_err());
        }
    }

    #[test]
    fn edited_client_detaches_from_image() {
        let original = read(&[0; WIDTH]).unwrap();
        let mut other = original.clone();
        assert_eq!(original.image_work(), (1, 0));
        other.edit().clear();
        assert_eq!(original.image_work(), (1, 1));
        assert_eq!(original[0].def, Def::Item(ItemId(0)));
        assert!(other.is_empty());
    }
}
