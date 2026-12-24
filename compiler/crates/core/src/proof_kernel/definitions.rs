//! Keep the checked library's closed terms mapped until the kernel asks
//! for them. Names and declaration order are always available for admission.
//! The ordinary program format is still a sequence of full definitions.
use super::Definition;
use crate::chapter13::lookup::name_key;
use crate::layered::LayeredVec;
use proverb_store::Bytes;
use serde::{Deserialize, Serialize};
use std::{
    ops::Range,
    sync::{
        Arc, OnceLock,
        atomic::{AtomicUsize, Ordering},
    },
};

pub(crate) struct Stored {
    name: String,
    bytes: Bytes,
    payload: Range<usize>,
    value: OnceLock<Definition>,
    reads: Arc<AtomicUsize>,
}

#[derive(Clone)]
pub(crate) enum DefinitionRef {
    Single(Arc<Definition>),
    Mapped(Arc<Stored>),
}

impl DefinitionRef {
    pub(super) fn owned(d: Definition) -> Self {
        Self::Single(Arc::new(d))
    }
    pub(crate) fn name(&self) -> &str {
        match self {
            Self::Single(d) => &d.name,
            Self::Mapped(d) => &d.name,
        }
    }
    fn into_owned(self) -> Definition {
        match self {
            Self::Single(d) => Arc::unwrap_or_clone(d),
            Self::Mapped(_) => self.as_ref().clone(),
        }
    }
}
impl AsRef<Definition> for DefinitionRef {
    fn as_ref(&self) -> &Definition {
        match self {
            Self::Single(d) => d,
            Self::Mapped(d) => d.value.get_or_init(|| {
                let (r#type, value, opaque_body) =
                    postcard::from_bytes(&d.bytes[d.payload.clone()])
                        .expect("checked toolchain definition round-trips");
                d.reads.fetch_add(1, Ordering::Relaxed);
                Definition {
                    name: d.name.clone(),
                    r#type,
                    value,
                    opaque_body,
                }
            }),
        }
    }
}
impl std::ops::Deref for DefinitionRef {
    type Target = Definition;
    fn deref(&self) -> &Definition {
        self.as_ref()
    }
}
impl PartialEq for DefinitionRef {
    fn eq(&self, other: &Self) -> bool {
        if let (Self::Mapped(a), Self::Mapped(b)) = (self, other)
            && Arc::ptr_eq(a, b)
        {
            return true;
        }
        self.as_ref() == other.as_ref()
    }
}
impl Eq for DefinitionRef {}
impl std::fmt::Debug for DefinitionRef {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_ref().fmt(f)
    }
}
impl Serialize for DefinitionRef {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.as_ref().serialize(s)
    }
}
impl<'de> Deserialize<'de> for DefinitionRef {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Definition::deserialize(d).map(Self::owned)
    }
}

#[derive(Clone, Default, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct Definitions(pub(crate) LayeredVec<DefinitionRef>);

impl Definitions {
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    /// Iterate the admitted names without forcing any definition trees.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.0.iter().map(DefinitionRef::name)
    }
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &Definition> {
        self.0.iter().map(AsRef::as_ref)
    }
    /// Skip handles before dereferencing. Iterator::skip on a mapped
    /// iterator may run the mapping function on every skipped element.
    pub(crate) fn iter_after(&self, count: usize) -> impl Iterator<Item = &Definition> {
        self.0.iter().skip(count).map(AsRef::as_ref)
    }
    pub fn push(&mut self, d: Definition) {
        self.0.push(DefinitionRef::owned(d))
    }
    pub fn get(&self, i: usize) -> Option<&Definition> {
        self.0.get(i).map(AsRef::as_ref)
    }
    pub fn name(&self, i: usize) -> &str {
        self.0[i].name()
    }
    /// Where the definition of this name stands.
    pub(crate) fn position(&self, name: &str) -> Option<usize> {
        let mut places = self.0.positions_with_key(name_key(name));
        places.find(|&i| self.name(i) == name)
    }
    /// Put a definition at a place of its own or after all others.
    pub fn set(&mut self, i: usize, d: Definition) {
        self.put(i, DefinitionRef::owned(d))
    }
    /// The same with one of another list, whose terms both share.
    pub fn set_from(&mut self, i: usize, from: &Self, j: usize) {
        self.put(i, from.0[j].clone())
    }
    fn put(&mut self, i: usize, d: DefinitionRef) {
        match i < self.len() {
            true => self.0.set(i, d),
            false => self.0.push(d),
        }
    }
    pub fn truncate(&mut self, len: usize) {
        while self.len() > len {
            self.0.swap_remove(self.len() - 1);
        }
    }
    pub fn swap_remove(&mut self, i: usize) -> Definition {
        self.0.swap_remove(i).into_owned()
    }
    pub fn into_vec(self) -> Vec<Definition> {
        self.0.into_iter().map(DefinitionRef::into_owned).collect()
    }
    /// Detach the frozen sequence. Terms stay shared until the
    /// corresponding definition is mutated.
    pub fn make_mut(&mut self) -> &mut Self {
        self.0.make_mut();
        self
    }
    pub fn pop(&mut self) -> Option<Definition> {
        self.0.make_mut().pop().map(DefinitionRef::into_owned)
    }
    pub fn freeze(&mut self) {
        self.0.freeze()
    }
    pub fn share_clients(&mut self) {
        self.0.share_clients()
    }
    pub(crate) fn frozen_prefix(&self) -> Self {
        Self(self.0.frozen_prefix())
    }
    pub(crate) fn shared_prefix_len(&self, other: &Self) -> usize {
        self.0.shared_prefix_len(&other.0)
    }
    pub(crate) fn starts_with(&self, other: &Self) -> bool {
        self.0.starts_with(&other.0)
    }
    pub(crate) fn after(self, first: &Self) -> Self {
        Self(self.0.after(&first.0))
    }
    pub(crate) fn suffix(self, n: usize) -> Self {
        Self(self.0.into_suffix(n).collect())
    }

    pub fn write_image(&self) -> Result<Vec<u8>, postcard::Error> {
        super::syntax::encode_definitions(self.iter())
    }

    /// For the embedded prelude and the stamped, trusted sysroot only. Closed
    /// terms contain no store ids. User definitions always enter through
    /// ordinary deserialization and are checked in declaration order.
    pub fn read_image(bytes: &Bytes, section: Range<usize>) -> Option<Self> {
        let (digest, mut data) = bytes.get(section.clone())?.split_at_checked(32)?;
        if blake3::hash(data).as_bytes() != digest {
            return None;
        }
        let reads = Arc::new(AtomicUsize::new(0));
        let mut rows = LayeredVec::new();
        while !data.is_empty() {
            let ((name, payload), rest): ((&str, &[u8]), _) =
                postcard::take_from_bytes(data).ok()?;
            let end = section.end - rest.len();
            if payload.is_empty() {
                return None;
            }
            rows.push(DefinitionRef::Mapped(Arc::new(Stored {
                name: name.to_owned(),
                bytes: bytes.clone(),
                payload: end - payload.len()..end,
                value: OnceLock::new(),
                reads: reads.clone(),
            })));
            data = rest;
        }
        rows.freeze();
        Some(Self(rows))
    }

    /// Only meaningful on the unextended library.
    pub fn image_work(&self) -> (usize, usize) {
        match self.0.iter().next() {
            Some(DefinitionRef::Mapped(d)) => (self.len(), d.reads.load(Ordering::Relaxed)),
            _ => (0, 0),
        }
    }
}
impl From<Vec<Definition>> for Definitions {
    fn from(ds: Vec<Definition>) -> Self {
        Self(ds.into_iter().map(DefinitionRef::owned).collect())
    }
}
impl Extend<Definition> for Definitions {
    fn extend<I: IntoIterator<Item = Definition>>(&mut self, ds: I) {
        self.0.extend(ds.into_iter().map(DefinitionRef::owned))
    }
}
impl std::ops::Index<usize> for Definitions {
    type Output = Definition;
    fn index(&self, i: usize) -> &Definition {
        self.0[i].as_ref()
    }
}

impl std::ops::IndexMut<usize> for Definitions {
    fn index_mut(&mut self, i: usize) -> &mut Definition {
        let row = &mut self.0[i];
        if matches!(row, DefinitionRef::Mapped(_)) {
            *row = DefinitionRef::owned(row.as_ref().clone());
        }
        let DefinitionRef::Single(value) = row else {
            unreachable!()
        };
        Arc::make_mut(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof_kernel::{CheckedLogicEnv, Term};

    #[test]
    fn checked_prefix_forks_and_duplicate_checks_only_read_names() {
        let row = |name: &str| Definition {
            name: name.into(),
            r#type: Term::Sort { level: 1 },
            value: Term::Sort { level: 0 }.into(),
            opaque_body: false,
        };
        let original = Definitions::from(vec![row("first"), row("second")]);
        let bytes = Bytes::from(original.write_image().unwrap());
        let defs = Definitions::read_image(&bytes, 0..bytes.len()).unwrap();
        let mut client = defs.clone();
        client.push(row("client"));
        assert_eq!(client.iter_after(2).next().unwrap().name, "client");
        assert_eq!(defs.image_work(), (2, 0));
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        for d in defs.0.iter() {
            env.admit_checked_shared(d.clone()).unwrap();
        }
        let mut prefix = env.fork_prefix(1);
        assert!(prefix.admit_checked(row("first")).is_err());
        prefix.admit_checked(row("second")).unwrap();
        assert_eq!(defs.image_work(), (2, 0));
        assert!(!prefix.transparent_predicate("first", 0));
        assert_eq!(defs.image_work(), (2, 1));
        let mut edit = defs.clone();
        edit[0].opaque_body = true;
        assert!(!defs[0].opaque_body);
        assert_eq!(defs.image_work(), (2, 1));
        assert_eq!(defs, original);
    }
}
