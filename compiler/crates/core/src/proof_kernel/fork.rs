//! Tables that a kernel fills while it works. A fork of the kernel goes on
//! from what there is. [`ForkMap::share`] and [`ForkTable::share`] put that in
//! a layer that all later forks read, so that making one copies little.
use crate::intern::{FxMap, FxSet};
use std::borrow::Borrow;
use std::hash::Hash;
use std::sync::Arc;

/// Which `own` entries to move to the `shared` ones. That can copy these. A
/// fork copies the others.
#[derive(Clone, Copy)]
pub(super) enum Share {
    /// If there are enough of them, for a few forks.
    Many,
    /// However few there are, for forks without end.
    All,
}

impl Share {
    fn moves(self, own: usize, shared: usize) -> bool {
        match self {
            Share::Many => own > shared / 8,
            Share::All => own > 0,
        }
    }
}

#[derive(Clone)]
pub(super) struct ForkMap<K, V> {
    shared: Arc<FxMap<K, V>>,
    /// The entries since, also those in place of shared ones.
    own: FxMap<K, V>,
    /// The keys whose shared entries are not there any more.
    gone: FxSet<K>,
}

impl<K, V> Default for ForkMap<K, V> {
    fn default() -> Self {
        Self {
            shared: Arc::default(),
            own: FxMap::default(),
            gone: FxSet::default(),
        }
    }
}

impl<K: Eq + Hash + Clone, V: Clone> ForkMap<K, V> {
    #[inline]
    pub fn get<Q: Eq + Hash + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        self.own.get(key).or_else(|| {
            let shared = self.shared.get(key)?;
            (self.gone.is_empty() || !self.gone.contains(key)).then_some(shared)
        })
    }

    pub fn get_key_value<Q: Eq + Hash + ?Sized>(&self, key: &Q) -> Option<(&K, &V)>
    where
        K: Borrow<Q>,
    {
        let shared = || self.shared.get_key_value(key);
        let shared = || shared().filter(|_| !self.gone.contains(key));
        self.own.get_key_value(key).or_else(shared)
    }

    #[inline]
    pub fn contains_key<Q: Eq + Hash + ?Sized>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.get(key).is_some()
    }

    pub fn insert(&mut self, key: K, value: V) {
        self.own.insert(key, value);
    }

    pub fn remove<Q: Eq + Hash + ?Sized>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        let own = self.own.remove(key);
        let shared = self.shared.get_key_value(key);
        let Some((shared, value)) = shared.filter(|_| !self.gone.contains(key)) else {
            return own;
        };
        self.gone.insert(shared.clone());
        own.or_else(|| Some(value.clone()))
    }

    pub fn clear(&mut self) {
        *self = Self::default();
    }

    /// Keep the entries for which `keep` holds.
    pub fn retain(&mut self, keep: impl Fn(&K, &V) -> bool) {
        // A shared entry that another one stands for can go or stay.
        if !self.shared.iter().all(|(k, v)| keep(k, v)) {
            Arc::make_mut(&mut self.shared).retain(|k, v| keep(k, v));
        }
        let shared = &self.shared;
        let hides = |k: &K, v: &V| !keep(k, v) && shared.contains_key(k) && !self.gone.contains(k);
        if self.own.iter().any(|(k, v)| hides(k, v)) {
            self.merge();
            Arc::make_mut(&mut self.shared).retain(|k, v| keep(k, v));
            return;
        }
        self.own.retain(|k, v| keep(k, v));
    }

    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        let shared = self.shared.iter();
        let shared = shared.filter(|(k, _)| !self.own.contains_key(k) && !self.gone.contains(k));
        shared.chain(&self.own)
    }

    /// Whether both read the same entries from the same place.
    #[cfg(test)]
    pub fn shares_all(&self, other: &Self) -> bool {
        let own = |map: &Self| map.own.len() + map.gone.len();
        Arc::ptr_eq(&self.shared, &other.shared) && own(self) + own(other) == 0
    }

    /// Let forks made from now on read what there is.
    pub fn share(&mut self, which: Share) {
        if which.moves(self.own.len() + self.gone.len(), self.shared.len()) {
            self.merge();
        }
    }

    fn merge(&mut self) {
        let gone = std::mem::take(&mut self.gone);
        if !gone.is_empty() {
            let shared = Arc::make_mut(&mut self.shared);
            gone.iter().for_each(|key| drop(shared.remove(key)));
        }
        if self.shared.is_empty() {
            self.shared = Arc::new(std::mem::take(&mut self.own));
        } else {
            // Not `drain`: a fork copies as much as the map has room for.
            let own = std::mem::take(&mut self.own);
            Arc::make_mut(&mut self.shared).extend(own);
        }
    }
}

impl<K: Eq + Hash + Clone + Borrow<Q>, Q: Eq + Hash + ?Sized, V: Clone> std::ops::Index<&Q>
    for ForkMap<K, V>
{
    type Output = V;
    fn index(&self, key: &Q) -> &V {
        self.get(key).expect("an entry with this key")
    }
}

/// Rows by a dense number.
#[derive(Clone)]
pub(super) struct ForkTable<T> {
    shared: Arc<Vec<T>>,
    /// The rows after the shared ones.
    own: Vec<T>,
    /// Those in place of shared ones.
    changed: FxMap<usize, T>,
}

impl<T> Default for ForkTable<T> {
    fn default() -> Self {
        Self {
            shared: Arc::default(),
            own: vec![],
            changed: FxMap::default(),
        }
    }
}

impl<T: Clone> ForkTable<T> {
    pub fn len(&self) -> usize {
        self.shared.len() + self.own.len()
    }

    #[inline]
    pub fn get(&self, i: usize) -> Option<&T> {
        match i.checked_sub(self.shared.len()) {
            Some(i) => self.own.get(i),
            None => Some(self.changed.get(&i).unwrap_or_else(|| &self.shared[i])),
        }
    }

    /// Write a row. Those before it that were never written have the default.
    #[inline]
    pub fn set(&mut self, i: usize, row: T)
    where
        T: Default,
    {
        match i.checked_sub(self.shared.len()) {
            Some(i) if i < self.own.len() => self.own[i] = row,
            Some(i) => {
                self.own.resize(i, T::default());
                self.own.push(row);
            }
            None => drop(self.changed.insert(i, row)),
        }
    }

    pub fn truncate(&mut self, len: usize) {
        self.own.truncate(len.saturating_sub(self.shared.len()));
        if len < self.shared.len() {
            Arc::make_mut(&mut self.shared).truncate(len);
            self.changed.retain(|i, _| *i < len);
        }
    }

    pub fn clear(&mut self) {
        *self = Self::default();
    }

    /// Let forks made from now on read what there is.
    pub fn share(&mut self, which: Share) {
        if !which.moves(self.own.len() + self.changed.len(), self.shared.len()) {
            return;
        }
        if self.shared.is_empty() {
            self.shared = Arc::new(std::mem::take(&mut self.own));
        } else {
            let shared = Arc::make_mut(&mut self.shared);
            for (i, row) in std::mem::take(&mut self.changed) {
                shared[i] = row;
            }
            shared.append(&mut self.own);
        }
    }
}

impl<T: Clone> std::ops::Index<usize> for ForkTable<T> {
    type Output = T;
    #[inline]
    fn index(&self, i: usize) -> &T {
        self.get(i).expect("a row of the table")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    /// Numbers that look random, the same on each run.
    fn numbers(mut seed: u64) -> impl FnMut(u64) -> u64 {
        move |below| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % below
        }
    }

    /// However it is shared and forked, a map reads as an ordinary one, and
    /// so do the forks that were made of it before.
    #[test]
    fn forks_read_as_ordinary_maps() {
        for seed in 1..40 {
            let mut next = numbers(seed);
            let mut pairs = vec![(ForkMap::<u64, u64>::default(), BTreeMap::new())];
            for _ in 0..60 {
                let at = next(pairs.len() as u64) as usize;
                let (map, plain) = &mut pairs[at];
                let (key, value) = (next(12), next(100));
                match next(8) {
                    0..4 => {
                        map.insert(key, value);
                        plain.insert(key, value);
                    }
                    4 => assert_eq!(map.remove(&key), plain.remove(&key)),
                    5 => {
                        map.retain(|_, v| v % 3 != 0);
                        plain.retain(|_, v| *v % 3 != 0);
                    }
                    6 => map.share([Share::Many, Share::All][value as usize % 2]),
                    _ => {
                        let fork = pairs[at].clone();
                        pairs.push(fork);
                    }
                }
                for (map, plain) in &pairs {
                    let read: BTreeMap<_, _> = map.iter().map(|(k, v)| (*k, *v)).collect();
                    assert_eq!((&read, map.iter().count()), (plain, plain.len()));
                    assert!((0..12).all(|k| map.get(&k) == plain.get(&k)));
                }
            }
        }
    }

    #[test]
    fn forks_read_as_ordinary_tables() {
        for seed in 1..40 {
            let mut next = numbers(seed);
            let mut pairs = vec![(ForkTable::<u64>::default(), Vec::<u64>::new())];
            for _ in 0..60 {
                let at = next(pairs.len() as u64) as usize;
                let (table, plain) = &mut pairs[at];
                let (i, value) = (next(16) as usize, next(100));
                match next(8) {
                    0..5 => {
                        table.set(i, value);
                        plain.resize(plain.len().max(i + 1), 0);
                        plain[i] = value;
                    }
                    5 => {
                        table.truncate(i);
                        plain.truncate(i);
                    }
                    6 => table.share([Share::Many, Share::All][value as usize % 2]),
                    _ => {
                        let fork = pairs[at].clone();
                        pairs.push(fork);
                    }
                }
                for (table, plain) in &pairs {
                    let read = (0..table.len()).map(|i| &table[i]);
                    assert!(read.eq(plain) && table.get(plain.len()).is_none());
                }
            }
        }
    }
}
