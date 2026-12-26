//! What the kernel has worked out, by term id: tables that forget what
//! names a node past a mark without looking at the rest.
//!
//! The kernel works in one store after another, such as a layer for each
//! body over the store of the declarations. What it knows of the shared
//! part stays true. An id past it names another term in the next store, so
//! everything that names one must go. A library's tables hold hundreds of
//! thousands of answers and a body adds a few thousand, so looking at them
//! all for each body would cost more than checking the body.

use super::{ContextId, Id, fork::ForkMap};
use std::hash::Hash;
use std::sync::Arc;

/// A key or a value of a [`Memo`].
pub(super) trait Reach {
    /// How many of the store's first nodes hold every node this names.
    fn reach(&self) -> u32;
}

impl Reach for Id {
    fn reach(&self) -> u32 {
        self.0.saturating_add(1)
    }
}
impl<T: Reach> Reach for Option<T> {
    fn reach(&self) -> u32 {
        self.as_ref().map_or(0, T::reach)
    }
}
impl<T: Reach> Reach for Arc<T> {
    fn reach(&self) -> u32 {
        (**self).reach()
    }
}
macro_rules! names_no_node {
    ($($t:ty),*) => {
        $(impl Reach for $t {
            fn reach(&self) -> u32 {
                0
            }
        })*
    };
}
// A context's number is never given to another, so an answer under a
// forgotten context is never found.
names_no_node!(u32, bool, String, Vec<u32>, ContextId);
macro_rules! tuples {
    ($(($($t:ident $i:tt),*))*) => {
        $(impl<$($t: Reach),*> Reach for ($($t,)*) {
            fn reach(&self) -> u32 {
                0 $(.max(self.$i.reach()))*
            }
        })*
    };
}
tuples!((A 0, B 1) (A 0, B 1, C 2) (A 0, B 1, C 2, D 3));

/// A table whose entries name nodes of a store. It reads as the map it is.
#[derive(Clone)]
pub(super) struct Memo<K, V> {
    map: ForkMap<K, V>,
    /// No entry reaches past this many nodes.
    reach: u32,
    /// Every entry that reaches past this many nodes has its key in `new`.
    /// `None` until something is first forgotten or shared: a kernel that
    /// stays in one store need not keep the keys.
    settled: Option<u32>,
    new: Vec<K>,
    /// The key of every entry made since [`Memo::mark`].
    since: Option<Vec<K>>,
}

impl<K, V> Default for Memo<K, V> {
    fn default() -> Self {
        Memo {
            map: ForkMap::default(),
            reach: 0,
            settled: None,
            new: vec![],
            since: None,
        }
    }
}

impl<K, V> std::ops::Deref for Memo<K, V> {
    type Target = ForkMap<K, V>;
    fn deref(&self) -> &ForkMap<K, V> {
        &self.map
    }
}

impl<K: Reach + Hash + Eq + Clone, V: Reach + Clone> Memo<K, V> {
    pub fn insert(&mut self, k: K, v: V) {
        let reach = k.reach().max(v.reach());
        self.reach = self.reach.max(reach);
        if self.settled.is_some_and(|s| reach > s) {
            self.new.push(k.clone());
        }
        if let Some(since) = &mut self.since {
            since.push(k.clone());
        }
        self.map.insert(k, v);
    }

    /// Note each entry made from here on, for [`Self::back`].
    pub fn mark(&mut self) {
        self.since = Some(vec![]);
    }

    /// Forget every entry made since [`Self::mark`].
    pub fn back(&mut self) {
        for k in self.since.take().into_iter().flatten() {
            self.map.remove(&k);
        }
    }

    pub fn remove<Q>(&mut self, k: &Q) -> Option<V>
    where
        K: std::borrow::Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        // its key may stay in `new`, which says nothing about a key that
        // is not in the map
        self.map.remove(k)
    }

    pub fn clear(&mut self) {
        self.map.clear();
        self.new.clear();
    }

    /// Whether each entry that names a node past the first `nodes` has its
    /// key in `new`.
    fn only_new(&self, nodes: u32) -> bool {
        self.settled.is_some_and(|s| s <= nodes)
    }

    /// The keys of the entries that name a node past the first `nodes`.
    pub fn past(&self, nodes: u32) -> impl Iterator<Item = &K> {
        let (all, new) = if self.only_new(nodes) {
            (None, Some(self.new.iter()))
        } else {
            (Some(self.map.iter().map(|(k, _)| k)), None)
        };
        let keys = all.into_iter().flatten().chain(new.into_iter().flatten());
        keys.filter(move |k| {
            let v = self.map.get(k);
            v.is_some_and(|v| k.reach().max(v.reach()) > nodes)
        })
    }

    /// Forget the entries that name a node past the first `nodes`.
    pub fn forget_past(&mut self, nodes: u32) {
        let ok = |k: &K, v: &V| k.reach().max(v.reach()) <= nodes;
        if self.only_new(nodes) {
            for k in self.new.drain(..) {
                if self.map.get(&k).is_some_and(|v| !ok(&k, v)) {
                    self.map.remove(&k);
                }
            }
        } else {
            self.map.retain(|k, v| ok(k, v));
            self.new.clear();
        }
        self.reach = self.reach.min(nodes);
        self.settled = Some(nodes);
    }

    /// Let forks made from now on read what there is ([`ForkMap::share`]).
    /// They work in stores that have all of it, and so need not know the
    /// keys either.
    pub fn share(&mut self) {
        self.map.share();
        self.settled = Some(self.reach);
        self.new.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::FxMap as HashMap;

    /// Whatever was forgotten before, forgetting leaves the entries that
    /// name only nodes under the mark, and all of them.
    #[test]
    fn what_is_left_names_only_what_is_kept() {
        for shared in [false, true] {
            forget_as_marks_move(shared);
        }
    }

    fn forget_as_marks_move(shared: bool) {
        let mut memo = Memo::default();
        let mut all = HashMap::default();
        // a mark that goes up and down, with entries on both sides of it
        for (round, nodes) in [40, 40, 60, 20, 20, 90, 35, 0, 50].into_iter().enumerate() {
            let round = round as u32;
            for i in 0..30 {
                let (k, v) = ((Id((i * 7 + round) % 100), i % 3), Id((i * 13) % 100));
                memo.insert(k, v);
                all.insert(k, v);
            }
            let gone = Id(5);
            memo.remove(&(gone, 0));
            all.remove(&(gone, 0));
            // Go on in a fork. The one it was made of stays as it is.
            let before = shared.then(|| {
                memo.share();
                (memo.clone(), all.clone())
            });
            let past = |(k, v): (&(Id, u32), &Id)| k.0.0 >= nodes || v.0 >= nodes;
            let expected: std::collections::HashSet<_> =
                all.iter().filter(|&e| past(e)).map(|(k, _)| *k).collect();
            assert_eq!(
                memo.past(nodes)
                    .copied()
                    .collect::<std::collections::HashSet<_>>(),
                expected
            );
            memo.forget_past(nodes);
            all.retain(|k, v| !past((k, v)));
            let read = |memo: &Memo<_, _>| memo.iter().map(|(k, v)| (*k, *v)).collect();
            assert_eq!(all, read(&memo), "round {round}");
            assert!(before.is_none_or(|(memo, all)| all == read(&memo)));
        }
    }

    /// An entry written again under a key counts as what it is now.
    #[test]
    fn a_replaced_entry_reaches_as_far_as_its_new_value() {
        let mut memo = Memo::default();
        memo.insert(0, Id(3));
        memo.forget_past(10);
        memo.insert(0, Id(30));
        memo.insert(1, Id(30));
        memo.insert(1, Id(3));
        memo.forget_past(10);
        assert_eq!(memo.get(&0), None);
        assert_eq!(memo.get(&1), Some(&Id(3)));
    }
}
