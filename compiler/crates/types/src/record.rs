//! What a body's check consults (RFC 0056, What a computation records).
//!
//! While a body is checked, every read of a declaration table records a
//! dependency into the body's scope. A read of one entry records that
//! entry; a read of a whole table (iterating it, or asking its length)
//! records `Dep::Whole`, which stands for the whole program, so a read not
//! yet narrowed is never missed. Checking runs one body at a time on each
//! thread, so the scope is the thread's.

use crate::ty::FastMap;
use crate::{FnId, ImplId};
use proverb_resolve::{FileId, ItemId};
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::ops::{Index, IndexMut};
use std::sync::Arc;

/// A dependency of a body's check.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Dep {
    /// the whole program: a read not narrowed to one declaration
    Whole,
    /// the header of a function
    Fn(FnId),
    /// the header of a struct, enum, union, trait, alias, constant or static
    Item(ItemId),
    /// the head and header of an implementation
    Impl(ImplId),
    /// the implementations whose type has this head, and their headers
    ImplsOf(ItemId),
    /// the implementations of this trait, and their headers
    ImplsOfTrait(ItemId),
    /// All blanket impls offering a method name, including an empty set.
    Blanket(u32),
    /// the declarations of a file, their headers and the names in them
    File(FileId),
    /// the declaration that holds a node of a file: its header, or for a
    /// node inside a function body, that function's text
    At(FileId, u32),
    /// what a file's module brings into scope: its trait imports, and
    /// whether it is laid out as an organized package
    Imports(FileId),
    /// the standard library in use, and its language items
    Std,
    /// a set the checker derives from the whole program: 0 the traits that
    /// require themselves, 1 the traits with invalid associated types, 2
    /// the extern types and their layouts, 3 the implementations whose
    /// receiver is not known, 4 whether any implementation has equality
    /// bounds, 5 the methods that the derived traits give every type
    Derived(u8),
}

impl Dep {
    fn order(self) -> (u8, u32, u32) {
        match self {
            Dep::Whole => (0, 0, 0),
            Dep::Fn(id) => (1, id.0, 0),
            Dep::Item(id) => (2, id.0, 0),
            Dep::Impl(id) => (3, id.0, 0),
            Dep::ImplsOf(id) => (4, id.0, 0),
            Dep::ImplsOfTrait(id) => (5, id.0, 0),
            Dep::File(file) => (6, file.0, 0),
            Dep::Std => (7, 0, 0),
            Dep::Derived(set) => (8, u32::from(set), 0),
            Dep::At(file, node) => (9, file.0, node),
            Dep::Imports(file) => (10, file.0, 0),
            Dep::Blanket(k) => (11, k, 0),
        }
    }
}

impl Dep {
    /// [`Dep::order`] as one number.
    fn rank(self) -> u128 {
        let (kind, a, b) = self.order();
        u128::from(kind) << 64 | u128::from(a) << 32 | u128::from(b)
    }
}

impl Ord for Dep {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.rank().cmp(&other.rank())
    }
}

impl PartialOrd for Dep {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

thread_local! {
    static SCOPE: RefCell<Option<Scope>> = const { RefCell::new(None) };
}

/// What a computation has read so far. A body asks about the same few
/// declarations again and again, so most repeats are left out as they come:
/// `recent` holds the last read at each of its places.
struct Scope {
    deps: Vec<Dep>,
    /// the lists that are among `deps` already ([`replay`])
    lists: Vec<Arc<[Dep]>>,
    recent: Box<[Option<Dep>; RECENT]>,
}

const RECENT: usize = 1024;

impl Scope {
    fn new() -> Self {
        Scope {
            deps: Vec::new(),
            lists: Vec::new(),
            recent: Box::new([None; RECENT]),
        }
    }

    fn read(&mut self, dep: Dep) {
        let (kind, a, b) = dep.order();
        let mixed = (u64::from(a) << 32 | u64::from(b))
            .wrapping_add(u64::from(kind) << 56)
            .wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let last = &mut self.recent[(mixed >> 54) as usize];
        if *last != Some(dep) {
            *last = Some(dep);
            self.deps.push(dep);
        }
    }
}

/// Record a dependency into the current scope, if there is one.
#[track_caller]
pub(crate) fn record(dep: Dep) {
    let at = std::panic::Location::caller();
    SCOPE.with(|scope| {
        if let Some(scope) = scope.borrow_mut().as_mut() {
            scope.read(dep);
            if dep == Dep::Whole && wide_reads_wanted() {
                *WIDE
                    .lock()
                    .unwrap()
                    .entry(format!("{}:{}", at.file(), at.line()))
                    .or_default() += 1;
            }
        }
    });
}

/// With `PROVERB_WIDE_READS` set, where the reads of the whole program are
/// made, for narrowing them (RFC 0056 step 2): printed by [`wide_reads`].
fn wide_reads_wanted() -> bool {
    static WANTED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *WANTED.get_or_init(|| std::env::var_os("PROVERB_WIDE_READS").is_some())
}

static WIDE: std::sync::Mutex<std::collections::BTreeMap<String, usize>> =
    std::sync::Mutex::new(std::collections::BTreeMap::new());

/// The places that read the whole program, with how often.
pub fn wide_reads() -> Vec<(String, usize)> {
    let mut all: Vec<_> = WIDE.lock().unwrap().clone().into_iter().collect();
    all.sort_by_key(|entry| std::cmp::Reverse(entry.1));
    all
}

/// Record what an answer worked out before depends on, for a body that uses
/// it: it reads the same as if it had asked first. Many bodies use one
/// answer, and one body uses it often.
pub(crate) fn replay(deps: &Arc<[Dep]>) {
    SCOPE.with(|scope| {
        if let Some(scope) = scope.borrow_mut().as_mut()
            && !scope.lists.iter().any(|list| Arc::ptr_eq(list, deps))
        {
            deps.iter().for_each(|&dep| scope.read(dep));
            scope.lists.push(deps.clone());
        }
    })
}

/// Run `f` with no scope open: for what is worked out once, for the first
/// that asks, and whose reads every one that asks then records.
pub(crate) fn unrecorded<R>(f: impl FnOnce() -> R) -> R {
    let outer = SCOPE.with(|scope| scope.borrow_mut().take());
    let result = f();
    SCOPE.with(|scope| *scope.borrow_mut() = outer);
    result
}

/// Run `f` in a fresh scope, and return what it recorded, sorted and
/// without repeats. A scope already open around this one is restored, and
/// receives what `f` recorded too: a memo that runs inside a body is a
/// part of that body's check.
pub fn scoped<R>(f: impl FnOnce() -> R) -> (R, Vec<Dep>) {
    let outer = SCOPE.with(|scope| scope.borrow_mut().replace(Scope::new()));
    let result = f();
    let mut deps = SCOPE
        .with(|scope| std::mem::replace(&mut *scope.borrow_mut(), outer))
        .map(|scope| scope.deps)
        .unwrap_or_default();
    deps.sort_unstable_by_key(|dep| dep.rank());
    deps.dedup();
    for &dep in &deps {
        record(dep);
    }
    (result, deps)
}

/// Records what is read until it is dropped, and then tells `found` of it,
/// as [`scoped`] does for a function.
pub(crate) struct Recording<F: FnMut(&[Dep])> {
    outer: Option<Scope>,
    found: F,
}

impl<F: FnMut(&[Dep])> Recording<F> {
    pub fn new(found: F) -> Self {
        let outer = SCOPE.with(|scope| scope.borrow_mut().replace(Scope::new()));
        Self { outer, found }
    }
}

impl<F: FnMut(&[Dep])> Drop for Recording<F> {
    fn drop(&mut self) {
        let outer = self.outer.take();
        let inner = SCOPE.with(|scope| std::mem::replace(&mut *scope.borrow_mut(), outer));
        let deps = inner.map(|scope| scope.deps).unwrap_or_default();
        deps.iter().for_each(|&dep| record(dep));
        (self.found)(&deps);
    }
}

/// Whether a set the checker derives from the whole program holds `id`,
/// recorded as a read of the whole set (`Dep::Derived`): 0 is the traits
/// that require themselves, 1 the traits with invalid associated types.
pub(crate) fn derived(set: u8, members: &std::collections::HashSet<ItemId>, id: &ItemId) -> bool {
    record(Dep::Derived(set));
    members.contains(id)
}

/// How a table names the dependency of one of its entries.
pub trait Keyed {
    type Key: Copy;
    fn dep(key: Self::Key) -> Dep;
}

#[derive(Clone)]
pub struct FnKey;
impl Keyed for FnKey {
    type Key = usize;
    fn dep(key: usize) -> Dep {
        Dep::Fn(FnId(key as u32))
    }
}

#[derive(Clone)]
pub struct ImplKey;
impl Keyed for ImplKey {
    type Key = usize;
    fn dep(key: usize) -> Dep {
        Dep::Impl(ImplId(key as u32))
    }
}

/// A table of declarations by number that records what is read of it.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(transparent)]
pub struct Table<T: Clone, K> {
    entries: proverb_layered::LayeredVec<T>,
    #[serde(skip)]
    key: std::marker::PhantomData<fn(K)>,
}

impl<T: Clone, K> Default for Table<T, K> {
    fn default() -> Self {
        Self {
            entries: Default::default(),
            key: std::marker::PhantomData,
        }
    }
}

impl<T: Clone, K: Keyed<Key = usize>> Table<T, K> {
    pub fn get(&self, i: usize) -> Option<&T> {
        record(K::dep(i));
        self.entries.get(i)
    }
    /// Every entry: a read of the whole table.
    #[track_caller]
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &T> {
        record(Dep::Whole);
        self.entries.iter()
    }
    #[track_caller]
    pub fn len(&self) -> usize {
        record(Dep::Whole);
        self.entries.len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn push(&mut self, entry: T) {
        self.entries.push(entry);
    }
    pub fn freeze(&mut self) {
        self.entries.freeze();
    }
    pub fn retain(&mut self, keep: impl FnMut(&T) -> bool) {
        self.entries.retain(keep);
    }
    pub fn clients_mut(&mut self) -> std::slice::IterMut<'_, T> {
        self.entries.suffix_mut().iter_mut()
    }
    pub fn get_mut(&mut self, i: usize) -> Option<&mut T> {
        (i < self.entries.len()).then(|| &mut self.entries[i])
    }
    /// The entries without recording: for the collection of signatures and
    /// for later stages, which run outside any body's scope.
    pub fn unrecorded(&self) -> &proverb_layered::LayeredVec<T> {
        &self.entries
    }
}

impl<'a, T: Clone, K: Keyed<Key = usize>> IntoIterator for &'a Table<T, K> {
    type Item = &'a T;
    type IntoIter = <&'a proverb_layered::LayeredVec<T> as IntoIterator>::IntoIter;
    #[track_caller]
    fn into_iter(self) -> Self::IntoIter {
        record(Dep::Whole);
        self.entries.iter()
    }
}

impl<'a, T: Clone, K> IntoIterator for &'a mut Table<T, K> {
    type Item = &'a mut T;
    type IntoIter = std::slice::IterMut<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.entries.iter_mut()
    }
}

impl<T: Clone, K> IntoIterator for Table<T, K> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.entries.into_iter()
    }
}

impl<T: Clone, K> Extend<T> for Table<T, K> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        self.entries.extend(iter);
    }
}

impl<T: Clone, K> From<Vec<T>> for Table<T, K> {
    fn from(entries: Vec<T>) -> Self {
        Self {
            entries: entries.into(),
            key: std::marker::PhantomData,
        }
    }
}

impl<T: Clone, K: Keyed<Key = usize>> Index<usize> for Table<T, K> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        record(K::dep(i));
        &self.entries[i]
    }
}

impl<T: Clone, K: Keyed<Key = usize>> IndexMut<usize> for Table<T, K> {
    fn index_mut(&mut self, i: usize) -> &mut T {
        &mut self.entries[i]
    }
}

/// How a map names the dependency of the entry at a key.
pub trait MapKey {
    type Key: Copy + Eq + std::hash::Hash;
    fn dep(key: &Self::Key) -> Dep;
}

/// The header of the item.
#[derive(Clone)]
pub struct ItemKey;
impl MapKey for ItemKey {
    type Key = ItemId;
    fn dep(key: &ItemId) -> Dep {
        Dep::Item(*key)
    }
}

/// The implementations whose type has this head.
#[derive(Clone)]
pub struct HeadKey;
impl MapKey for HeadKey {
    type Key = ItemId;
    fn dep(key: &ItemId) -> Dep {
        Dep::ImplsOf(*key)
    }
}

/// The implementations of this trait.
#[derive(Clone)]
pub struct TraitImplsKey;
impl MapKey for TraitImplsKey {
    type Key = ItemId;
    fn dep(key: &ItemId) -> Dep {
        Dep::ImplsOfTrait(*key)
    }
}

/// The declaration that holds a node of a file.
#[derive(Clone)]
pub struct AtKey;
impl MapKey for AtKey {
    type Key = (FileId, u32);
    fn dep(&(file, node): &(FileId, u32)) -> Dep {
        Dep::At(file, node)
    }
}

/// What the standard library declares: the methods of primitive types.
#[derive(Clone)]
pub struct StdKey;
impl MapKey for StdKey {
    type Key = crate::ty::Kind;
    fn dep(_: &crate::ty::Kind) -> Dep {
        Dep::Std
    }
}

/// A map of declarations that records what is read of it. It is written
/// in key order, so that equal maps have equal encodings whatever order
/// they were filled in (`--verify-incremental` compares encodings).
#[derive(Clone, Debug, Deserialize)]
#[serde(
    transparent,
    bound(deserialize = "D::Key: Deserialize<'de>, T: Deserialize<'de>")
)]
pub struct Map<D: MapKey, T> {
    entries: FastMap<D::Key, T>,
}

impl<D: MapKey, T: Serialize> Serialize for Map<D, T>
where
    D::Key: Serialize + Ord,
{
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut entries: Vec<_> = self.entries.iter().collect();
        entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
        serializer.collect_map(entries)
    }
}

pub fn sorted_map<S: serde::Serializer, K: Serialize + Ord, V: Serialize>(
    map: &std::collections::HashMap<K, V>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let mut entries: Vec<_> = map.iter().collect();
    entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
    serializer.collect_map(entries)
}

/// A set written in order, for the same reason as [`Map`].
pub fn sorted_set<S: serde::Serializer, K: Serialize + Ord>(
    set: &std::collections::HashSet<K>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let mut keys: Vec<_> = set.iter().collect();
    keys.sort_unstable();
    serializer.collect_seq(keys)
}

/// The declarations of items, by item.
pub type ItemTable<T> = Map<ItemKey, T>;

impl<D: MapKey, T> Default for Map<D, T> {
    fn default() -> Self {
        Self {
            entries: FastMap::default(),
        }
    }
}

impl<D: MapKey, T> Map<D, T> {
    pub fn get(&self, key: &D::Key) -> Option<&T> {
        record(D::dep(key));
        self.entries.get(key)
    }
    pub fn get_mut(&mut self, key: &D::Key) -> Option<&mut T> {
        self.entries.get_mut(key)
    }
    pub fn contains_key(&self, key: &D::Key) -> bool {
        record(D::dep(key));
        self.entries.contains_key(key)
    }
    pub fn insert(&mut self, key: D::Key, entry: T) -> Option<T> {
        self.entries.insert(key, entry)
    }
    pub fn entry(&mut self, key: D::Key) -> std::collections::hash_map::Entry<'_, D::Key, T> {
        self.entries.entry(key)
    }
    pub fn remove(&mut self, key: &D::Key) -> Option<T> {
        self.entries.remove(key)
    }
    /// Every entry: a read of the whole table.
    #[track_caller]
    pub fn iter(&self) -> std::collections::hash_map::Iter<'_, D::Key, T> {
        record(Dep::Whole);
        self.entries.iter()
    }
    #[track_caller]
    pub fn keys(&self) -> std::collections::hash_map::Keys<'_, D::Key, T> {
        record(Dep::Whole);
        self.entries.keys()
    }
    #[track_caller]
    pub fn values(&self) -> std::collections::hash_map::Values<'_, D::Key, T> {
        record(Dep::Whole);
        self.entries.values()
    }
    #[track_caller]
    pub fn len(&self) -> usize {
        record(Dep::Whole);
        self.entries.len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn values_mut(&mut self) -> std::collections::hash_map::ValuesMut<'_, D::Key, T> {
        self.entries.values_mut()
    }
    pub fn iter_mut(&mut self) -> std::collections::hash_map::IterMut<'_, D::Key, T> {
        self.entries.iter_mut()
    }
    /// The entries without recording (see [`Table::unrecorded`]).
    pub fn unrecorded(&self) -> &FastMap<D::Key, T> {
        &self.entries
    }
}

impl<D: MapKey, T> Index<&D::Key> for Map<D, T> {
    type Output = T;
    fn index(&self, key: &D::Key) -> &T {
        record(D::dep(key));
        &self.entries[key]
    }
}

impl<D: MapKey, T> FromIterator<(D::Key, T)> for Map<D, T> {
    fn from_iter<I: IntoIterator<Item = (D::Key, T)>>(iter: I) -> Self {
        Self {
            entries: iter.into_iter().collect(),
        }
    }
}

impl<'a, D: MapKey, T> IntoIterator for &'a Map<D, T> {
    type Item = (&'a D::Key, &'a T);
    type IntoIter = std::collections::hash_map::Iter<'a, D::Key, T>;
    #[track_caller]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<D: MapKey, T> IntoIterator for Map<D, T> {
    type Item = (D::Key, T);
    type IntoIter = std::collections::hash_map::IntoIter<D::Key, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.entries.into_iter()
    }
}

impl<D: MapKey, T> Extend<(D::Key, T)> for Map<D, T> {
    fn extend<I: IntoIterator<Item = (D::Key, T)>>(&mut self, iter: I) {
        self.entries.extend(iter);
    }
}

#[test]
fn extending_a_signature_table_shares_the_prefix_and_keeps_flat_encoding() {
    let mut base: Table<String, FnKey> = vec!["std".to_owned()].into();
    base.freeze();
    let mut extended = base.clone();
    extended.push("client".into());
    for name in extended.clients_mut() {
        name.push('!');
    }
    assert!(std::ptr::eq(&base[0], &extended[0]));
    let wire = postcard::to_allocvec(&extended).unwrap();
    let flat = vec!["std".to_owned(), "client!".to_owned()];
    assert_eq!(wire, postcard::to_allocvec(&flat).unwrap());
    let decoded: Table<String, FnKey> = postcard::from_bytes(&wire).unwrap();
    assert_eq!(decoded.unrecorded(), extended.unrecorded());
    extended[0].push('?');
    assert_eq!(base[0], "std");
    assert_eq!(extended[0], "std?");
}
