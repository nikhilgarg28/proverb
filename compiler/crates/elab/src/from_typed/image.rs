//! A checked toolchain image can leave tree-valued elaboration tables
//! mapped. Their terms are trees, or shared terms of the library's store
//! ([`proverb_core::shared`]). Fields with bare term ids stay in the eagerly
//! validated part of Env.
use super::{Env, LayeredMap};
use proverb_core::chapter13::terms::with_stored;
use proverb_store::{Bytes, terms::Store};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use std::{
    collections::BTreeMap,
    ops::Range,
    sync::{
        Arc, OnceLock,
        atomic::{AtomicUsize, Ordering},
    },
};

struct Entry<V> {
    key: Range<usize>,
    payload: Range<usize>,
    decoded: OnceLock<Box<V>>,
}

struct Index<V> {
    bytes: Bytes,
    /// Where the shared terms of the entries are.
    terms: Arc<Store>,
    entries: Vec<Entry<V>>,
    reads: AtomicUsize,
}

impl<V: DeserializeOwned> Index<V> {
    fn lookup(&self, key: &str) -> Option<&Entry<V>> {
        self.entries
            .binary_search_by(|e| self.bytes[e.key.clone()].cmp(key.as_bytes()))
            .ok()
            .map(|i| &self.entries[i])
    }

    fn read<'a>(&self, entry: &'a Entry<V>) -> &'a V {
        entry.decoded.get_or_init(|| {
            // Only the matching compiler writes these immutable rows. The
            // loader verified the image digest before exposing any index.
            let payload = &self.bytes[entry.payload.clone()];
            let value = with_stored(&self.terms, || postcard::from_bytes(payload))
                .expect("checked toolchain table round-trips");
            self.reads.fetch_add(1, Ordering::Relaxed);
            Box::new(value)
        })
    }
}

/// Clones share the same row cache. Client declarations shadow the
/// library without reading a previous value.
#[derive(Clone, Deserialize)]
#[serde(transparent, bound(deserialize = "V: Clone + Deserialize<'de>"))]
pub struct Table<V> {
    local: LayeredMap<String, V>,
    #[serde(skip)]
    base: Option<Arc<Index<V>>>,
}

impl<V: Clone> Default for Table<V> {
    fn default() -> Self {
        Self {
            local: LayeredMap::new(),
            base: None,
        }
    }
}

impl<V: Clone + DeserializeOwned> Table<V> {
    pub fn get(&self, key: &str) -> Option<&V> {
        self.local.get(key).or_else(|| {
            let base = self.base.as_ref()?;
            Some(base.read(base.lookup(key)?))
        })
    }
    pub fn contains_key(&self, key: &str) -> bool {
        self.local.contains_key(key) || self.base.as_ref().is_some_and(|b| b.lookup(key).is_some())
    }
    pub(super) fn insert(&mut self, key: String, value: V) {
        self.local.insert(key, value);
    }
    /// An entry that no stored image holds, to change.
    pub(crate) fn get_mut(&mut self, key: &str) -> Option<&mut V> {
        self.local.get_mut(key)
    }
    /// Take back an entry that no stored image holds.
    pub(super) fn remove(&mut self, key: &str) -> Option<V> {
        self.local.remove(key)
    }
    pub(super) fn extend(&mut self, values: impl IntoIterator<Item = (String, V)>) {
        self.local.extend(values);
    }
    pub(super) fn freeze(&mut self) {
        self.local.freeze();
    }
    /// The entries that no stored image holds, to change.
    pub(super) fn local_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.local.values_mut()
    }

    // Full inspection is reserved for image creation, export and comparisons.
    pub(crate) fn all(&self) -> BTreeMap<&str, &V> {
        let mut rows = BTreeMap::new();
        if let Some(base) = &self.base {
            for e in &base.entries {
                let key = std::str::from_utf8(&base.bytes[e.key.clone()]).unwrap();
                rows.insert(key, base.read(e));
            }
        }
        rows.extend(self.local.iter().map(|(k, v)| (k.as_str(), v)));
        rows
    }

    fn write(&self, out: &mut Vec<u8>) -> Result<(), postcard::Error>
    where
        V: Serialize,
    {
        let rows = self.all();
        out.extend_from_slice(&(rows.len() as u64).to_le_bytes());
        for (key, value) in rows {
            out.extend(postcard::to_allocvec(&(
                key,
                postcard::to_allocvec(value)?,
            ))?);
        }
        Ok(())
    }

    fn open(
        &mut self,
        bytes: &Bytes,
        at: &mut usize,
        end: usize,
        terms: &Arc<Store>,
    ) -> Option<()> {
        if !self.local.is_empty() {
            return None;
        }
        let count = usize::try_from(u64::from_le_bytes(
            bytes.get(*at..end)?.get(..8)?.try_into().ok()?,
        ))
        .ok()?;
        *at += 8;
        if count > (end - *at) / 2 {
            return None;
        }
        let mut entries = Vec::with_capacity(count);
        let mut previous = None;
        for _ in 0..count {
            let ((key, value), rest): ((&str, &[u8]), _) =
                postcard::take_from_bytes(&bytes[*at..end]).ok()?;
            if previous.is_some_and(|p| p >= key) {
                return None;
            }
            previous = Some(key);
            let range = |s: &[u8]| {
                let start = s.as_ptr() as usize - bytes.as_ptr() as usize;
                start..start + s.len()
            };
            entries.push(Entry {
                key: range(key.as_bytes()),
                payload: range(value),
                decoded: OnceLock::new(),
            });
            *at = end - rest.len();
        }
        self.base = Some(Arc::new(Index {
            entries,
            bytes: bytes.clone(),
            terms: terms.clone(),
            reads: AtomicUsize::new(0),
        }));
        Some(())
    }
    fn work(&self) -> (usize, usize) {
        self.base.as_ref().map_or((0, 0), |b| {
            (b.entries.len(), b.reads.load(Ordering::Relaxed))
        })
    }
}
impl<V: Clone + DeserializeOwned> std::ops::Index<&str> for Table<V> {
    type Output = V;
    fn index(&self, key: &str) -> &V {
        self.get(key).expect("known declaration")
    }
}
impl<V: Clone + DeserializeOwned + PartialEq> Table<V> {
    /// When the base is shared, only shadowed keys can differ. A key
    /// present on just one side can hide a selected base value.
    pub(super) fn same_where(&self, other: &Self, select: impl Fn(&V) -> bool) -> bool {
        if let (Some(a), Some(b)) = (&self.base, &other.base)
            && Arc::ptr_eq(a, b)
        {
            return self
                .local
                .keys()
                .chain(other.local.keys())
                .all(|k| self.get(k).filter(|v| select(v)) == other.get(k).filter(|v| select(v)));
        }
        if self.base.is_none() && other.base.is_none() {
            return self
                .local
                .iter()
                .filter(|(_, v)| select(v))
                .eq(other.local.iter().filter(|(_, v)| select(v)));
        }
        self.all()
            .into_iter()
            .filter(|(_, v)| select(v))
            .eq(other.all().into_iter().filter(|(_, v)| select(v)))
    }
}
impl<V: Clone + DeserializeOwned + PartialEq> PartialEq for Table<V> {
    fn eq(&self, other: &Self) -> bool {
        self.same_where(other, |_| true)
    }
}
impl<V: Clone + DeserializeOwned + Eq> Eq for Table<V> {}
impl<V: Clone + DeserializeOwned + std::fmt::Debug> std::fmt::Debug for Table<V> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.all().fmt(f)
    }
}
impl<V: Clone + DeserializeOwned + Serialize> Serialize for Table<V> {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.all().serialize(s)
    }
}

impl Env {
    pub fn write_image(&self) -> Result<Vec<u8>, postcard::Error> {
        let mut header = self.clone();
        let mut tables = Vec::new();
        std::mem::take(&mut header.logic_fns).write(&mut tables)?;
        std::mem::take(&mut header.logic_types).write(&mut tables)?;
        std::mem::take(&mut header.impl_members).write(&mut tables)?;
        std::mem::take(&mut header.witnesses).write(&mut tables)?;
        std::mem::take(&mut header.super_witnesses).write(&mut tables)?;
        std::mem::take(&mut header.logic_generics).write(&mut tables)?;
        let mut out = vec![0; 32];
        out.extend(postcard::to_allocvec(&header)?);
        out.extend(tables);
        let digest = blake3::hash(&out[32..]);
        out[..32].copy_from_slice(digest.as_bytes());
        Ok(out)
    }

    /// Only called after validating the compiler stamp, target and term store.
    /// `terms` is that store.
    pub fn read_image(bytes: &Bytes, section: Range<usize>, terms: &Arc<Store>) -> Option<Self> {
        let (digest, data) = bytes.get(section.clone())?.split_at_checked(32)?;
        if blake3::hash(data).as_bytes() != digest {
            return None;
        }
        let (mut env, rest) =
            with_stored(terms, || postcard::take_from_bytes::<Self>(data)).ok()?;
        let end = section.end;
        let mut at = end - rest.len();
        env.logic_fns.open(bytes, &mut at, end, terms)?;
        env.logic_types.open(bytes, &mut at, end, terms)?;
        env.impl_members.open(bytes, &mut at, end, terms)?;
        env.witnesses.open(bytes, &mut at, end, terms)?;
        env.super_witnesses.open(bytes, &mut at, end, terms)?;
        env.logic_generics.open(bytes, &mut at, end, terms)?;
        (at == end).then_some(env)
    }

    pub fn image_work(&self) -> (usize, usize) {
        [
            self.logic_fns.work(),
            self.logic_types.work(),
            self.impl_members.work(),
            self.witnesses.work(),
            self.super_witnesses.work(),
            self.logic_generics.work(),
        ]
        .into_iter()
        .fold((0, 0), |(a, b), (c, d)| (a + c, b + d))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mapped_lookups_are_shared_and_shadowing_is_visible() {
        let mut source = Table::default();
        source.insert("a".into(), 1u32);
        source.insert("b".into(), 2);
        let mut data = Vec::new();
        source.write(&mut data).unwrap();
        let end = data.len();
        let bytes = Bytes::from(data);
        let terms = Arc::new(Store::new());
        let mut table = Table::<u32>::default();
        assert!(table.open(&bytes, &mut 0, end - 1, &terms).is_none());
        table.open(&bytes, &mut 0, end, &terms).unwrap();
        let mut other = table.clone();
        assert!(other.contains_key("b"));
        assert_eq!(other.get("absent"), None);
        assert_eq!(other, table);
        assert_eq!(table.work(), (2, 0));
        other.insert("a".into(), 3);
        assert_eq!(other.get("a"), Some(&3));
        assert_eq!(table.work(), (2, 0));
        assert!(!other.same_where(&table, |v| *v == 1));
        assert!(other.same_where(&table, |v| *v == 2));
        assert_eq!(table.work(), (2, 1));
        assert!(std::ptr::eq(
            table.get("b").unwrap(),
            other.get("b").unwrap()
        ));
        assert_eq!(table.work(), (2, 2));
        assert_eq!(source, table);
    }
}
