//! Lists, maps and sets in two layers: a shared, frozen base and what is
//! added over it. Typing, elaboration and Core can each hold their
//! standard library once. Clones share the base and copy only additions.
//!
//! As a value, a layered collection is the one its layers make together:
//! a list is the base's items then its own; in a map, an entry added over
//! the base replaces the base's entry for its key, and one removed is
//! gone. Comparing, printing and serializing see that collection only,
//! never the layers.

use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

/// A map whose entries are a frozen, shared base and those added over it.
#[derive(Clone)]
pub struct LayeredMap<K, V> {
    base: Arc<BTreeMap<K, V>>,
    own: BTreeMap<K, V>,
    /// keys of the base that are removed
    gone: BTreeSet<K>,
}

impl<K: Ord + Clone, V: Clone> LayeredMap<K, V> {
    pub fn new() -> Self {
        LayeredMap {
            base: Arc::default(),
            own: BTreeMap::new(),
            gone: BTreeSet::new(),
        }
    }

    /// The same map, every entry in the shared base: clones of it copy
    /// nothing until an entry is added.
    pub fn freeze(&mut self) {
        if self.own.is_empty() && self.gone.is_empty() {
            return;
        }
        self.base = Arc::new(self.take());
    }

    /// The entries added over the frozen base.
    pub fn own(&self) -> &BTreeMap<K, V> {
        &self.own
    }

    /// Every entry, leaving the map empty. Only a base that something else
    /// shares is copied.
    fn take(&mut self) -> BTreeMap<K, V> {
        let LayeredMap {
            base,
            mut own,
            gone,
        } = std::mem::take(self);
        if base.is_empty() {
            return own;
        }
        let mut all = Arc::unwrap_or_clone(base);
        all.retain(|k, _| !gone.contains(k));
        all.append(&mut own);
        all
    }

    pub fn get<Q>(&self, k: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        match self.own.get(k) {
            Some(v) => Some(v),
            None if self.gone.contains(k) => None,
            None => self.base.get(k),
        }
    }

    pub fn contains_key<Q>(&self, k: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.get(k).is_some()
    }

    /// The entry for `k`, added over the base first if only the base has
    /// it.
    pub fn get_mut<Q>(&mut self, k: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        if !self.own.contains_key(k)
            && !self.gone.contains(k)
            && let Some((key, v)) = self.base.get_key_value(k)
        {
            self.own.insert(key.clone(), v.clone());
        }
        self.own.get_mut(k)
    }

    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
        let before = self.get(&k).cloned();
        self.gone.remove(&k);
        self.own.insert(k, v);
        before
    }

    pub fn remove<Q>(&mut self, k: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        let before = self.get(k).cloned();
        self.own.remove(k);
        if let Some((key, _)) = self.base.get_key_value(k) {
            self.gone.insert(key.clone());
        }
        before
    }

    /// Keep only the entries `keep` holds of.
    pub fn retain(&mut self, mut keep: impl FnMut(&K, &V) -> bool) {
        let dropped: Vec<K> = self
            .iter()
            .filter(|(k, v)| !keep(k, v))
            .map(|(k, _)| k.clone())
            .collect();
        for k in dropped {
            self.remove(&k);
        }
    }

    /// Every value, to change: the base's entries are copied over it
    /// first, so this costs as much as the whole map.
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        if !self.base.is_empty() {
            self.own = self.take();
        }
        self.own.values_mut()
    }

    /// The entries in the order of their keys.
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        Merged {
            base: self.base.iter().peekable(),
            own: self.own.iter().peekable(),
        }
        .filter(|(k, _)| !self.gone.contains(*k))
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.iter().map(|(k, _)| k)
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|(_, v)| v)
    }

    pub fn len(&self) -> usize {
        self.iter().count()
    }

    pub fn is_empty(&self) -> bool {
        self.iter().next().is_none()
    }
}

impl<K: Ord + Clone, V: Clone> Default for LayeredMap<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Ord + Clone, V: Clone> Extend<(K, V)> for LayeredMap<K, V> {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, entries: I) {
        for (k, v) in entries {
            self.insert(k, v);
        }
    }
}

impl<K: Ord + Clone, V: Clone> FromIterator<(K, V)> for LayeredMap<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(entries: I) -> Self {
        let mut m = Self::new();
        m.extend(entries);
        m
    }
}

impl<'a, K: Ord + Clone, V: Clone> IntoIterator for &'a LayeredMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = Box<dyn Iterator<Item = (&'a K, &'a V)> + 'a>;
    fn into_iter(self) -> Self::IntoIter {
        Box::new(self.iter())
    }
}

/// Two maps' entries in key order; of two entries with one key, the
/// second map's.
struct Merged<'a, K, V, A: Iterator<Item = (&'a K, &'a V)>, B: Iterator<Item = (&'a K, &'a V)>>
where
    K: 'a,
    V: 'a,
{
    base: std::iter::Peekable<A>,
    own: std::iter::Peekable<B>,
}

impl<'a, K: Ord, V, A, B> Iterator for Merged<'a, K, V, A, B>
where
    A: Iterator<Item = (&'a K, &'a V)>,
    B: Iterator<Item = (&'a K, &'a V)>,
{
    type Item = (&'a K, &'a V);
    fn next(&mut self) -> Option<Self::Item> {
        match (self.base.peek(), self.own.peek()) {
            (Some((a, _)), Some((b, _))) => match a.cmp(b) {
                std::cmp::Ordering::Less => self.base.next(),
                std::cmp::Ordering::Greater => self.own.next(),
                std::cmp::Ordering::Equal => {
                    self.base.next();
                    self.own.next()
                }
            },
            (Some(_), None) => self.base.next(),
            (None, _) => self.own.next(),
        }
    }
}

impl<K: Ord + Clone + Borrow<Q>, V: Clone, Q: Ord + ?Sized> std::ops::Index<&Q>
    for LayeredMap<K, V>
{
    type Output = V;
    fn index(&self, k: &Q) -> &V {
        self.get(k).expect("no entry for the key")
    }
}

impl<K: Ord + Clone, V: Clone + PartialEq> PartialEq for LayeredMap<K, V> {
    fn eq(&self, other: &Self) -> bool {
        // Common case for two revisions over the same frozen library.
        // Arc equality skips shared Eq rows but preserves PartialEq (NaN).
        // Different overlays can still expose the same entries, including
        // when a hidden base value is unequal to itself.
        if Arc::ptr_eq(&self.base, &other.base)
            && self.gone == other.gone
            && self.own == other.own
            && self.base == other.base
        {
            return true;
        }
        self.iter().eq(other.iter())
    }
}

impl<K: Ord + Clone, V: Clone + Eq> Eq for LayeredMap<K, V> {}

impl<K: Ord + Clone + fmt::Debug, V: Clone + fmt::Debug> fmt::Debug for LayeredMap<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl<K: Ord + Clone + Serialize, V: Clone + Serialize> Serialize for LayeredMap<K, V> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = s.serialize_map(Some(self.len()))?;
        for (k, v) in self.iter() {
            map.serialize_entry(k, v)?;
        }
        map.end()
    }
}

impl<'de, K, V> Deserialize<'de> for LayeredMap<K, V>
where
    K: Ord + Clone + Deserialize<'de>,
    V: Clone + Deserialize<'de>,
{
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let all = BTreeMap::deserialize(d)?;
        Ok(LayeredMap {
            base: Arc::new(all),
            own: BTreeMap::new(),
            gone: BTreeSet::new(),
        })
    }
}

/// A set whose members are a frozen, shared base and those added over it.
#[derive(Clone, PartialEq, Eq, Default)]
pub struct LayeredSet<K: Ord + Clone>(LayeredMap<K, ()>);

impl<K: Ord + Clone> LayeredSet<K> {
    pub fn new() -> Self {
        LayeredSet(LayeredMap::new())
    }

    pub fn freeze(&mut self) {
        self.0.freeze()
    }

    pub fn contains<Q>(&self, k: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.0.contains_key(k)
    }

    /// Whether `k` was not a member.
    pub fn insert(&mut self, k: K) -> bool {
        self.0.insert(k, ()).is_none()
    }

    /// Whether `k` was a member.
    pub fn remove<Q>(&mut self, k: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        self.0.remove(k).is_some()
    }

    pub fn iter(&self) -> impl Iterator<Item = &K> {
        self.0.keys()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl<K: Ord + Clone> Extend<K> for LayeredSet<K> {
    fn extend<I: IntoIterator<Item = K>>(&mut self, members: I) {
        for k in members {
            self.insert(k);
        }
    }
}

impl<K: Ord + Clone> FromIterator<K> for LayeredSet<K> {
    fn from_iter<I: IntoIterator<Item = K>>(members: I) -> Self {
        let mut s = Self::new();
        s.extend(members);
        s
    }
}

impl<K: Ord + Clone + fmt::Debug> fmt::Debug for LayeredSet<K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

impl<K: Ord + Clone + Serialize> Serialize for LayeredSet<K> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = s.serialize_seq(Some(self.len()))?;
        for k in self.iter() {
            seq.serialize_element(k)?;
        }
        seq.end()
    }
}

impl<'de, K: Ord + Clone + Deserialize<'de>> Deserialize<'de> for LayeredSet<K> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let all = BTreeSet::<K>::deserialize(d)?;
        Ok(LayeredSet(LayeredMap {
            base: Arc::new(all.into_iter().map(|k| (k, ())).collect()),
            own: BTreeMap::new(),
            gone: BTreeSet::new(),
        }))
    }
}

/// Most lists are built and consumed once. Only explicitly shared
/// client layers pay for a page tree. A mutation requiring a contiguous
/// slice detaches that layer, while point updates keep it paged.
#[derive(Clone)]
enum Tail<T> {
    Dense(Vec<T>),
    Shared(Pages<T>),
}
impl<T: Clone> Tail<T> {
    fn len(&self) -> usize {
        match self {
            Self::Dense(v) => v.len(),
            Self::Shared(v) => v.len(),
        }
    }
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    fn get(&self, i: usize) -> Option<&T> {
        match self {
            Self::Dense(v) => v.get(i),
            Self::Shared(v) => v.get(i),
        }
    }
    fn at_mut(&mut self, i: usize) -> &mut T {
        match self {
            Self::Dense(v) => &mut v[i],
            Self::Shared(v) => &mut v[i],
        }
    }
    fn push(&mut self, row: T) {
        match self {
            Self::Dense(v) => v.push(row),
            Self::Shared(v) => v.push(row),
        }
    }
    fn swap_remove(&mut self, i: usize) -> T {
        match self {
            Self::Dense(v) => v.swap_remove(i),
            Self::Shared(v) => v.swap_remove(i),
        }
    }
    fn dense(&mut self) -> &mut Vec<T> {
        if let Self::Shared(p) = self {
            *self = Self::Dense(p.iter().cloned().collect());
        }
        let Self::Dense(vec) = self else {
            unreachable!()
        };
        vec
    }
    fn into_vec(self) -> Vec<T> {
        match self {
            Self::Dense(v) => v,
            Self::Shared(v) => v.iter().cloned().collect(),
        }
    }
    fn iter(&self) -> Clients<'_, T> {
        Clients {
            tail: self,
            range: 0..self.len(),
        }
    }
}
pub struct Clients<'a, T> {
    tail: &'a Tail<T>,
    range: std::ops::Range<usize>,
}
impl<'a, T: Clone> Iterator for Clients<'a, T> {
    type Item = &'a T;
    fn next(&mut self) -> Option<Self::Item> {
        self.tail.get(self.range.next()?)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.range.size_hint()
    }
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        self.tail.get(self.range.nth(n)?)
    }
}
impl<T: Clone> DoubleEndedIterator for Clients<'_, T> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.tail.get(self.range.next_back()?)
    }
}
impl<T: Clone> ExactSizeIterator for Clients<'_, T> {}
impl<T: Clone> std::iter::FusedIterator for Clients<'_, T> {}

/// Move each row `i` to place `to[i]`; `to` holds every place once.
pub fn place<T>(rows: &mut [T], mut to: Vec<usize>) {
    assert_eq!(rows.len(), to.len());
    for i in 0..rows.len() {
        while to[i] != i {
            let j = to[i];
            rows.swap(i, j);
            to.swap(i, j);
        }
    }
}

/// A list whose items are a frozen, shared base and those added after it.
#[derive(Clone)]
pub struct LayeredVec<T> {
    base: Layer<Arc<Vec<T>>>,
    own: Layer<Tail<T>>,
}

impl<T: Clone> LayeredVec<T> {
    pub fn new() -> Self {
        LayeredVec {
            base: Layer::new(Arc::default()),
            own: Layer::new(Tail::Dense(Vec::new())),
        }
    }

    /// Every position at which the lists differ, in order, with those that
    /// only the longer one has. Return None unless they have the same frozen
    /// prefix, and suffixes that are shared or of which one is empty.
    pub fn client_changes(&self, other: &Self) -> Option<Vec<usize>>
    where
        T: Eq,
    {
        if !Arc::ptr_eq(&self.base, &other.base) {
            return None;
        }
        match (&*self.own, &*other.own) {
            (Tail::Shared(a), Tail::Shared(b)) => {
                let mut result = vec![];
                a.differences(b, self.base.len(), &mut result);
                Some(result)
            }
            (a, b) if a.is_empty() || b.is_empty() => {
                Some((self.base.len()..self.len().max(other.len())).collect())
            }
            _ => None,
        }
    }

    /// Every position at which the lists differ, in order, with those that
    /// only the longer one has. Rows of a shared frozen prefix are not
    /// compared.
    pub fn changed_positions(&self, other: &Self) -> Vec<usize>
    where
        T: Eq,
    {
        self.client_changes(other).unwrap_or_else(|| {
            (self.shared_prefix_len(other)..self.len().max(other.len()))
                .filter(|&i| self.get(i) != other.get(i))
                .collect()
        })
    }

    pub fn shared_clients(&self) -> bool {
        matches!(*self.own, Tail::Shared(_))
    }

    /// Make forks of the client suffix constant time without changing
    /// the identity or boundary of the library prefix.
    pub fn share_clients(&mut self) {
        // the same rows, so their index stays
        if let Tail::Dense(v) = &mut self.own.rows
            && !v.is_empty()
        {
            self.own.rows = Tail::Shared(std::mem::take(v).into());
        }
    }

    /// The same list, every item in the shared base.
    pub fn freeze(&mut self) {
        if self.own.is_empty() {
            return;
        }
        if self.base.is_empty() {
            // the rows keep their places, so their index stays
            let own = std::mem::replace(&mut self.own, Layer::new(Tail::Dense(Vec::new())));
            self.base = own.map(|rows| Arc::new(rows.into_vec()));
            return;
        }
        let all = std::mem::take(self.make_mut());
        *self = LayeredVec {
            base: Layer::new(Arc::new(all)),
            own: Layer::new(Tail::Dense(Vec::new())),
        };
    }

    /// `first`'s items, then this list's own: shared, not copied, when
    /// `first` is frozen and this list has no base of its own.
    pub fn after(self, first: &LayeredVec<T>) -> LayeredVec<T> {
        if first.own.is_empty() && self.base.is_empty() {
            return LayeredVec {
                base: first.base.clone(),
                own: self.own,
            };
        }
        first.iter().cloned().chain(self).collect()
    }

    /// Move out the tail after a validated prefix, without flattening
    /// the frozen library when the boundary is at or past its end.
    pub fn into_suffix(self, prefix: usize) -> impl Iterator<Item = T> {
        if let Some(skip) = prefix.checked_sub(self.base.len()) {
            self.own.rows.into_vec().into_iter().skip(skip)
        } else {
            self.into_iter().skip(prefix)
        }
    }

    /// A consumer retaining a projection of the suffix can compare the
    /// frozen prefix by identity, without visiting the library again.
    pub fn layers(&self) -> (&Arc<Vec<T>>, Clients<'_, T>) {
        (&self.base, self.own.iter())
    }

    /// Retain just the frozen layer for identity comparisons. The client
    /// rows can live in their consumer's own admitted representation.
    pub fn frozen_prefix(&self) -> Self {
        Self {
            base: self.base.clone(),
            own: Layer::new(Tail::Dense(Vec::new())),
        }
    }

    pub fn shared_prefix_len(&self, other: &Self) -> usize {
        if Arc::ptr_eq(&self.base, &other.base) {
            self.base.len()
        } else {
            0
        }
    }

    /// Compare the complete prefix. Frozen library tables normally share
    /// their allocation, even after appending program declarations.
    pub fn starts_with(&self, first: &Self) -> bool
    where
        T: PartialEq,
    {
        (first.own.is_empty() && Arc::ptr_eq(&self.base, &first.base))
            || (self.len() >= first.len() && self.iter().take(first.len()).eq(first.iter()))
    }

    /// Every item in one layer of its own, to change in place: costs as
    /// much as the whole list when something else shares its base.
    pub fn make_mut(&mut self) -> &mut Vec<T> {
        if !self.base.is_empty() {
            let base = std::mem::replace(&mut self.base, Layer::new(Arc::default()));
            let mut all = Arc::unwrap_or_clone(base.rows);
            all.append(self.own.edit().dense());
            self.own = Layer::new(Tail::Dense(all));
        }
        self.own.edit().dense()
    }

    pub fn iter(&self) -> std::iter::Chain<std::slice::Iter<'_, T>, Clients<'_, T>> {
        self.base.iter().chain(self.own.iter())
    }

    /// The first item `which` holds of, to change: only an item of the
    /// base is copied, with the rest of the base.
    pub fn find_mut(&mut self, mut which: impl FnMut(&T) -> bool) -> Option<&mut T> {
        if let Some(i) = self.own.iter().position(&mut which)
            && !self.base.iter().any(&mut which)
        {
            return Some(self.own_at(i));
        }
        self.make_mut().iter_mut().find(|x| which(x))
    }

    /// Mutate only the values appended since freezing. Iterating the
    /// complete table mutably would unnecessarily detach the base.
    pub fn suffix_mut(&mut self) -> &mut [T] {
        self.own.edit().dense()
    }

    pub fn iter_mut(&mut self) -> std::slice::IterMut<'_, T> {
        self.make_mut().iter_mut()
    }

    pub fn len(&self) -> usize {
        self.base.len() + self.own.len()
    }

    pub fn is_empty(&self) -> bool {
        self.base.is_empty() && self.own.is_empty()
    }

    pub fn get(&self, i: usize) -> Option<&T> {
        match i.checked_sub(self.base.len()) {
            None => self.base.get(i),
            Some(j) => self.own.get(j),
        }
    }

    pub fn first(&self) -> Option<&T> {
        self.get(0)
    }

    pub fn last(&self) -> Option<&T> {
        self.own.iter().next_back().or_else(|| self.base.last())
    }

    pub fn push(&mut self, item: T) {
        let last = self.own.len();
        self.own.edit_at([last], last).push(item)
    }

    /// One of the items added after the base, to change.
    fn own_at(&mut self, i: usize) -> &mut T {
        let len = self.own.len();
        self.own.edit_at([i], len).at_mut(i)
    }

    pub fn set(&mut self, i: usize, item: T) {
        self[i] = item
    }

    /// Take away an item added after the base. The last one stands in its
    /// place then.
    pub fn swap_remove(&mut self, i: usize) -> T {
        let i = i.checked_sub(self.base.len()).expect("an item of its own");
        let len = self.own.len();
        self.own.edit_at([i, len - 1], len).swap_remove(i)
    }

    /// Take away the items added after the base from `len` on.
    pub fn truncate(&mut self, len: usize) {
        while self.len() > len {
            self.swap_remove(self.len() - 1);
        }
    }

    pub fn clear(&mut self) {
        *self = LayeredVec::new();
    }

    /// Keep only the items `keep` holds of; the base stays shared when it
    /// keeps all of its own.
    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        if self.base.iter().all(&mut keep) {
            self.own.edit().dense().retain(keep);
        } else {
            self.make_mut().retain(keep);
        }
    }

    pub fn to_vec(&self) -> Vec<T> {
        self.iter().cloned().collect()
    }

    /// The items whose key is `key`, in order ([`Keyed`]).
    pub fn with_key(&self, key: u64) -> impl Iterator<Item = &T>
    where
        T: Keyed,
    {
        self.positions_with_key(key).map(|i| &self[i])
    }

    /// Where the items whose key is `key` stand, in order.
    pub fn positions_with_key(&self, key: u64) -> impl Iterator<Item = usize>
    where
        T: Keyed,
    {
        let first = self.base.len();
        let base = (self.base).places(key, |rows| rows.iter(), |rows, i| rows.get(i));
        let own = (self.own).places(key, |rows| rows.iter(), |rows, i| rows.get(i));
        base.chain(own.map(move |i| first + i))
    }
}

impl<T: Clone> Default for LayeredVec<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Clone> From<Vec<T>> for LayeredVec<T> {
    fn from(own: Vec<T>) -> Self {
        LayeredVec {
            base: Layer::new(Arc::default()),
            own: Layer::new(Tail::Dense(own)),
        }
    }
}

impl<T: Clone> std::ops::Index<usize> for LayeredVec<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        self.get(i).expect("an index past the end of the list")
    }
}

impl<T: Clone> std::ops::IndexMut<usize> for LayeredVec<T> {
    fn index_mut(&mut self, i: usize) -> &mut T {
        match i.checked_sub(self.base.len()) {
            None => {
                let len = self.base.len();
                &mut Arc::make_mut(self.base.edit_at([i], len))[i]
            }
            Some(j) => self.own_at(j),
        }
    }
}

impl<T: Clone> Extend<T> for LayeredVec<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, items: I) {
        let mut items = items.into_iter().peekable();
        if items.peek().is_none() {
            return;
        }
        if self.own.is_indexed() || self.shared_clients() {
            // an edit, which leaves the index and the pages of the others
            items.for_each(|item| self.push(item));
        } else {
            self.own.edit().dense().extend(items)
        }
    }
}

impl<T: Clone> FromIterator<T> for LayeredVec<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        Vec::from_iter(items).into()
    }
}

impl<T: Clone> IntoIterator for LayeredVec<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(mut self) -> Self::IntoIter {
        std::mem::take(self.make_mut()).into_iter()
    }
}

impl<'a, T: Clone> IntoIterator for &'a LayeredVec<T> {
    type Item = &'a T;
    type IntoIter = std::iter::Chain<std::slice::Iter<'a, T>, Clients<'a, T>>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a, T: Clone> IntoIterator for &'a mut LayeredVec<T> {
    type Item = &'a mut T;
    type IntoIter = std::slice::IterMut<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

impl<T: Clone + PartialEq> PartialEq for LayeredVec<T> {
    fn eq(&self, other: &Self) -> bool {
        if self.len() != other.len() {
            return false;
        }
        if self.base.len() == other.base.len() {
            // Arc equality can skip a shared frozen library, and shared
            // pages of client rows, for Eq rows. Keep PartialEq semantics
            // (e.g. NaN) for the others.
            self.base.rows == other.base.rows
                && match (&*self.own, &*other.own) {
                    (Tail::Shared(a), Tail::Shared(b)) => a == b,
                    (a, b) => a.iter().eq(b.iter()),
                }
        } else {
            self.iter().eq(other.iter())
        }
    }
}

impl<T: Clone + Eq> Eq for LayeredVec<T> {}

impl<T: Clone + fmt::Debug> fmt::Debug for LayeredVec<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl<T: Clone + Serialize> Serialize for LayeredVec<T> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = s.serialize_seq(Some(self.len()))?;
        for x in self.iter() {
            seq.serialize_element(x)?;
        }
        seq.end()
    }
}

impl<'de, T: Clone + Deserialize<'de>> Deserialize<'de> for LayeredVec<T> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Ok(Vec::deserialize(d)?.into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rows_move_to_their_places() {
        for (to, expected) in [
            (vec![], ""),
            (vec![0, 1, 2, 3], "abcd"),
            (vec![1, 2, 3, 0], "dabc"),
            (vec![3, 0, 2, 1], "bdca"),
            (vec![1, 0, 3, 2], "badc"),
        ] {
            let mut rows: Vec<_> = "abcd".chars().take(to.len()).collect();
            place(&mut rows, to);
            assert_eq!(rows.into_iter().collect::<String>(), expected);
        }
    }

    /// Lists that share a frozen base, or shared pages after it, give the
    /// same answer as two lists that share nothing.
    #[test]
    fn changed_positions_cover_both_lengths() {
        let mut base: LayeredVec<u32> = (0..3).collect();
        base.freeze();
        let with = |own: &[u32]| {
            let mut list = base.clone();
            own.iter().for_each(|&n| list.push(n));
            list
        };
        let apart = |list: &LayeredVec<u32>| list.iter().copied().collect::<LayeredVec<_>>();
        for (own, other, expected) in [
            (vec![], vec![], vec![]),
            (vec![7, 8], vec![7, 8], vec![]),
            (vec![7, 9], vec![7, 8], vec![4]),
            (vec![7], vec![7, 8, 9], vec![4, 5]),
            (vec![6, 8, 9], vec![7, 8], vec![3, 5]),
        ] {
            let (mut own, mut other) = (with(&own), with(&other));
            assert_eq!(own.changed_positions(&other), expected);
            assert_eq!(apart(&own).changed_positions(&apart(&other)), expected);
            own.share_clients();
            other.share_clients();
            assert_eq!(own.changed_positions(&other), expected);
            assert_eq!(own.client_changes(&other), Some(expected));
        }
    }

    #[test]
    fn first_freeze_moves_entries_and_clones_share_them() {
        let mut table = LayeredMap::new();
        table.insert(1, String::from("library"));
        let original = table.get(&1).unwrap().as_ptr();
        table.freeze();
        let mut client = table.clone();
        assert_eq!(original, client.get(&1).unwrap().as_ptr());
        client.insert(1, String::from("client"));
        client.freeze();
        assert_eq!(client.get(&1).unwrap(), "client");
        assert_eq!(table.get(&1).unwrap(), "library");
    }

    /// Layers make one map: added entries replace the base's, removed ones
    /// are gone, and order is by key.
    #[test]
    fn layers_read_as_one_map() {
        let mut m: LayeredMap<u32, &str> = [(1, "a"), (3, "c"), (5, "e")].into_iter().collect();
        m.freeze();
        let shared = m.clone();
        m.insert(2, "b");
        m.insert(3, "C");
        assert_eq!(m.remove(&5), Some("e"));
        *m.get_mut(&1).unwrap() = "A";
        let all: Vec<_> = m.iter().map(|(k, v)| (*k, *v)).collect();
        assert_eq!(all, [(1, "A"), (2, "b"), (3, "C")]);
        assert_eq!(m.len(), 3);
        assert!(!m.contains_key(&5));
        // the clone taken before is unchanged
        let before: Vec<_> = shared.iter().map(|(k, v)| (*k, *v)).collect();
        assert_eq!(before, [(1, "a"), (3, "c"), (5, "e")]);
        // equal to the same map built in one layer
        let flat: LayeredMap<u32, &str> = [(1, "A"), (2, "b"), (3, "C")].into_iter().collect();
        assert_eq!(m, flat);
        m.insert(5, "E");
        assert_eq!(m.get(&5), Some(&"E"));
    }

    /// Freezing, and changing what nothing else shares, copies no entry.
    #[test]
    fn unshared_layers_are_moved_not_copied() {
        #[derive(Debug, PartialEq)]
        struct Once(u32);
        impl Clone for Once {
            fn clone(&self) -> Once {
                panic!("{self:?} is copied")
            }
        }
        let mut m: LayeredMap<_, _> = [(1, Once(1)), (2, Once(2))].into_iter().collect();
        m.freeze();
        m.insert(3, Once(3));
        m.freeze();
        m.values_mut().for_each(|v| v.0 += 1);
        m.freeze();
        assert!(m.values().map(|v| v.0).eq([2, 3, 4]));

        let mut v: LayeredVec<_> = vec![Once(1)].into();
        v.freeze();
        v.push(Once(2));
        v.freeze();
        v.make_mut().push(Once(3));
        v.freeze();
        assert!(v.iter().map(|v| v.0).eq([1, 2, 3]));
    }

    #[test]
    fn map_equality_checks_overrides_removals_and_visible_values() {
        let mut first: LayeredMap<_, _> = [(1, 10), (2, 20)].into_iter().collect();
        first.freeze();
        let mut second = first.clone();
        second.insert(2, 20);
        assert_eq!(first, second);
        second.insert(2, 21);
        assert_ne!(first, second);
        first.insert(2, 21);
        assert_eq!(first, second);
        first.remove(&1);
        assert_ne!(first, second);
        second.remove(&1);
        assert_eq!(first, second);

        let mut hidden: LayeredMap<_, _> = [(1, f32::NAN)].into_iter().collect();
        hidden.freeze();
        assert_ne!(hidden, hidden.clone());
        hidden.insert(1, 0.0);
        assert_eq!(hidden, hidden.clone());
    }

    #[test]
    fn vector_equality_preserves_value_semantics_across_layers() {
        let mut shared: LayeredVec<u32> = vec![1, 2].into();
        shared.freeze();
        shared.push(3);
        let mut changed = shared.clone();
        changed[2] = 4;
        assert_ne!(shared, changed);
        let mut flat: LayeredVec<u32> = vec![1, 2, 3].into();
        assert_eq!(shared, flat);
        flat.freeze();
        assert_eq!(shared, flat);
        flat[0] = 0;
        assert_ne!(shared, flat);
        let mut nonreflexive: LayeredVec<f32> = vec![f32::NAN].into();
        nonreflexive.freeze();
        assert_ne!(nonreflexive, nonreflexive.clone());
    }

    /// A list after a frozen one shares it; changing an item copies.
    #[test]
    fn client_updates_preserve_the_prefix_and_older_readers() {
        let mut library = LayeredVec::from(vec![0, 1]);
        library.freeze();
        let mut a = LayeredVec::from((2..1100).collect::<Vec<_>>()).after(&library);
        a.share_clients();
        let mut b = a.clone();
        b[1051] = 7;
        assert_eq!(b.shared_prefix_len(&a), 2);
        assert_eq!(a.client_changes(&b), Some(vec![1051]));
        assert_eq!(b.client_changes(&b), Some(vec![]));
        assert_eq!(a[1051], 1051);
        assert_eq!(b.layers().1.nth(1049), Some(&7));
        assert_eq!(b.iter().next_back(), Some(&1099));
        assert_eq!(a.to_vec(), (0..1100).collect::<Vec<_>>());
        let mut expected = a.to_vec();
        expected[1051] = 7;
        assert_eq!(b, LayeredVec::from(expected.clone()));
        b.push(1100);
        expected.push(1100);
        assert_eq!(b.into_suffix(2).collect::<Vec<_>>(), expected[2..]);
        assert_eq!(a.len(), 1100);
    }

    #[derive(Clone, Debug, PartialEq)]
    struct Row(u64, u32);
    impl Keyed for Row {
        fn key(&self) -> u64 {
            self.0
        }
    }

    #[test]
    fn rows_are_found_by_key_after_every_change() {
        fn check(l: &LayeredVec<Row>) {
            for key in 0..6 {
                let found: Vec<_> = l.with_key(key).cloned().collect();
                let expected: Vec<_> = l.iter().filter(|r| r.0 == key).cloned().collect();
                assert_eq!(found, expected, "key {key} of {l:?}");
            }
        }
        let rows = |keys: &[u64], from: u32| -> LayeredVec<Row> {
            keys.iter().zip(from..).map(|(&k, i)| Row(k, i)).collect()
        };
        let mut library = rows(&[1, 2, 1], 0);
        check(&library);
        library.freeze();
        check(&library);
        let mut l = rows(&[2, 3], 10).after(&library);
        check(&l);
        l.push(Row(1, 20));
        check(&l);
        l.share_clients();
        check(&l);
        let before = l.clone();
        l[4].0 = 4;
        check(&l);
        check(&before);
        l[0].0 = 5;
        check(&l);
        check(&library);
        l.find_mut(|r| r.1 == 10).unwrap().0 = 0;
        check(&l);
        l.suffix_mut()[0].0 = 1;
        check(&l);
        l.extend([Row(5, 30)]);
        check(&l);
        l.retain(|r| r.0 != 1);
        check(&l);
        l.iter_mut().for_each(|r| r.0 = 3);
        check(&l);
        l.freeze();
        check(&l);
        check(&before);
        check(&before.frozen_prefix());
    }

    #[test]
    fn point_edits_of_a_list_keep_its_index() {
        fn check(l: &LayeredVec<Row>) {
            for key in 0..8 {
                let found: Vec<_> = l.positions_with_key(key).collect();
                let expected: Vec<_> = (0..l.len()).filter(|&i| l[i].0 == key).collect();
                assert_eq!(found, expected, "key {key} of {l:?}");
            }
        }
        let mut l: LayeredVec<Row> = (0..40).map(|i| Row(i % 5, i as u32)).collect();
        l.freeze();
        l.extend((0..400).map(|i| Row(i % 7, i as u32)));
        l.share_clients();
        check(&l);
        // a generator of the usual kind, so that the edits are the same ones
        let mut state = 1u64;
        let mut next = |n: usize| {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) as usize % n
        };
        let mut earlier = vec![];
        for step in 0..600 {
            match next(8) {
                0 => l.push(Row(next(8) as u64, step)),
                1 if l.len() > 41 => {
                    let last = l.swap_remove(40 + next(l.len() - 40));
                    assert!(last.0 < 8);
                }
                2 => earlier.push(l.clone()),
                3 => l[next(40)].0 = next(8) as u64,
                _ => {
                    let at = next(l.len());
                    l[at].0 = next(8) as u64;
                }
            }
            check(&l);
        }
        earlier.iter().for_each(check);
    }

    #[test]
    fn a_list_after_a_frozen_one_shares_it() {
        let mut first: LayeredVec<u32> = vec![1, 2].into();
        first.freeze();
        let mut l: LayeredVec<u32> = vec![3].into();
        l = l.after(&first);
        assert!(Arc::ptr_eq(&l.base, &first.base));
        l[2] = 4;
        assert!(Arc::ptr_eq(&l.base, &first.base));
        assert_eq!(l.to_vec(), [1, 2, 4]);
        l[2] = 3;
        assert_eq!(l.to_vec(), [1, 2, 3]);
        assert_eq!((l[0], l[2], l.len()), (1, 3, 3));
        l.retain(|x| *x != 3);
        assert!(Arc::ptr_eq(&l.base, &first.base));
        l.retain(|x| *x != 1);
        assert_eq!(l.to_vec(), [2]);
        l[0] = 7;
        assert_eq!(first.to_vec(), [1, 2]);
        assert_eq!(l, vec![7].into());
    }
}

mod index;
pub use index::Keyed;
mod layer;
mod list;
use layer::Layer;
pub use list::List;
mod pages;
pub use pages::Pages;
