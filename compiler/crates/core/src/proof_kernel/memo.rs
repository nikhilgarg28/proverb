//! What the kernel has worked out, by term: tables that forget what speaks
//! of a store past a mark without looking at the rest.
//!
//! The kernel works in one store after another, such as a layer for each
//! body over the store of the declarations. What it knows of the shared
//! part stays true. An id past it is another term in the next store, so
//! everything that has one must go. A library's tables hold hundreds of
//! thousands of answers and a body adds a few thousand, so looking at them
//! all for each body would cost more than checking the body.

use super::{
    ContextId, Id,
    fork::{ForkMap, ForkTable, Share},
};
use proverb_store::terms::Counts;
use std::hash::Hash;
use std::sync::Arc;

/// A key or a value of a [`Memo`].
pub(super) trait Reach {
    /// How much of a store holds every term in it.
    fn reach(&self) -> Counts;
}

impl Reach for proverb_store::terms::List {
    fn reach(&self) -> Counts {
        Counts {
            lists: self.0 + 1,
            ..Default::default()
        }
    }
}
impl Reach for Id {
    #[inline]
    fn reach(&self) -> Counts {
        Id::reach(*self)
    }
}
impl<T: Reach> Reach for Option<T> {
    fn reach(&self) -> Counts {
        self.as_ref().map_or(Counts::default(), T::reach)
    }
}
impl<T: Reach> Reach for Arc<T> {
    fn reach(&self) -> Counts {
        (**self).reach()
    }
}
macro_rules! names_no_term {
    ($($t:ty),*) => {
        $(impl Reach for $t {
            fn reach(&self) -> Counts {
                Counts::default()
            }
        })*
    };
}
// A context's number is never given to another, so an answer under a
// forgotten context is never found.
names_no_term!(u32, bool, String, ContextId);
impl Reach for Vec<u32> {
    fn reach(&self) -> Counts {
        let lists = self
            .iter()
            .copied()
            .max()
            .and_then(|u| u.checked_sub(proverb_store::terms::levels::OPEN))
            .map_or(0, |i| i + 1);
        Counts {
            lists,
            ..Default::default()
        }
    }
}
macro_rules! tuples {
    ($(($($t:ident $i:tt),*))*) => {
        $(impl<$($t: Reach),*> Reach for ($($t,)*) {
            fn reach(&self) -> Counts {
                Counts::default() $(.max(self.$i.reach()))*
            }
        })*
    };
}
tuples!((A 0, B 1) (A 0, B 1, C 2) (A 0, B 1, C 2, D 3));

/// A table whose entries name terms of a store. It reads as the map it is.
#[derive(Clone)]
pub(super) struct Memo<K, V> {
    map: ForkMap<K, V>,
    /// Every entry is within this much of the store.
    reach: Counts,
    /// Every entry that is not within this much of the store has its key in
    /// `new`. `None` until something is first forgotten or shared: a kernel
    /// that stays in one store need not keep the keys.
    settled: Option<Counts>,
    new: Vec<K>,
    /// The key of every entry made since [`Memo::mark`].
    since: Option<Vec<K>>,
}

impl<K, V> Default for Memo<K, V> {
    fn default() -> Self {
        Memo {
            map: ForkMap::default(),
            reach: Counts::default(),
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
        if self.settled.is_some_and(|s| !reach.within(s)) {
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

    /// Whether each entry that is not within `kept` has its key in `new`.
    fn only_new(&self, kept: Counts) -> bool {
        self.settled.is_some_and(|s| s.within(kept))
    }

    /// The keys of the entries that are not within `kept`.
    pub fn past(&self, kept: Counts) -> impl Iterator<Item = &K> {
        let (all, new) = if self.only_new(kept) {
            (None, Some(self.new.iter()))
        } else {
            (Some(self.map.iter().map(|(k, _)| k)), None)
        };
        let keys = all.into_iter().flatten().chain(new.into_iter().flatten());
        keys.filter(move |k| {
            let v = self.map.get(k);
            v.is_some_and(|v| !k.reach().max(v.reach()).within(kept))
        })
    }

    /// Forget the entries that are not within `kept`.
    pub fn forget_past(&mut self, kept: Counts) {
        let ok = |k: &K, v: &V| k.reach().max(v.reach()).within(kept);
        if self.only_new(kept) {
            for k in self.new.drain(..) {
                if self.map.get(&k).is_some_and(|v| !ok(&k, v)) {
                    self.map.remove(&k);
                }
            }
        } else {
            self.map.retain(|k, v| ok(k, v));
            self.new.clear();
        }
        self.reach = self.reach.min(kept);
        self.settled = Some(kept);
    }

    /// Let forks made from now on read what there is ([`ForkMap::share`]).
    /// They work in stores that have all of it, and so need not know the
    /// keys either.
    pub fn share(&mut self, which: Share) {
        self.map.share(which);
        self.settled = Some(self.reach);
        self.new.clear();
    }
}

/// What the kernel knows of the terms or the names of a store, by their
/// place. What it does not know is the default.
#[derive(Clone, Default)]
pub(super) struct Dense<T> {
    known: ForkTable<T>,
    /// Where something was written since [`Dense::mark`].
    since: Option<Vec<usize>>,
}

impl<T: Clone + Default> Dense<T> {
    pub fn len(&self) -> usize {
        self.known.len()
    }

    #[inline]
    pub fn get(&self, at: usize) -> Option<&T> {
        self.known.get(at)
    }

    pub fn set(&mut self, at: usize, what: T) {
        if let Some(since) = &mut self.since {
            since.push(at);
        }
        self.known.set(at, what);
    }

    /// Note where something is written from here on, for [`Self::back`].
    pub fn mark(&mut self) {
        self.since = Some(vec![]);
    }

    /// Forget all that was written since [`Self::mark`].
    pub fn back(&mut self) {
        for at in self.since.take().into_iter().flatten() {
            if at < self.known.len() {
                self.known.set(at, T::default());
            }
        }
    }

    pub fn truncate(&mut self, len: usize) {
        self.known.truncate(len);
    }

    pub fn clear(&mut self) {
        self.known.clear();
    }

    /// Let forks made from now on read what there is ([`ForkTable::share`]).
    pub fn share(&mut self, which: Share) {
        self.known.share(which);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::FxMap as HashMap;
    use proverb_store::terms::tag;

    /// The node at a place of a store.
    fn node(place: u32) -> Id {
        Id(place << 4 | tag::LAM)
    }
    /// The Core variable of a symbol.
    fn var(symbol: u32) -> Id {
        Id(symbol << 4 | tag::VAR)
    }
    fn counts(places: u32, names: u32) -> Counts {
        Counts {
            places,
            names,
            lists: 0,
        }
    }

    /// Whatever was forgotten before, forgetting leaves the entries that
    /// speak only of what is kept, and all of them.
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
        let places = [40, 40, 60, 20, 20, 90, 35, 0, 50];
        let names = [90, 50, 50, 50, 70, 70, 20, 90, 0];
        for (round, (places, names)) in places.into_iter().zip(names).enumerate() {
            let round = round as u32;
            for i in 0..30 {
                let term = |n: u32| match (n + round) % 3 {
                    0 => var(n % 100),
                    _ => node(n % 100),
                };
                let (k, v) = ((term(i * 7 + round), i % 3), term(i * 13));
                memo.insert(k, v);
                all.insert(k, v);
            }
            let gone = node(5);
            memo.remove(&(gone, 0));
            all.remove(&(gone, 0));
            // Go on in a fork. The one it was made of stays as it is.
            let before = shared.then(|| {
                memo.share(Share::Many);
                (memo.clone(), all.clone())
            });
            let gone = |id: Id| match id.var() {
                Some(symbol) => symbol.0 >= names,
                None => id.place().unwrap() >= places,
            };
            let past = |(k, v): (&(Id, u32), &Id)| gone(k.0) || gone(*v);
            let kept = counts(places, names);
            let expected: std::collections::HashSet<_> =
                all.iter().filter(|&e| past(e)).map(|(k, _)| *k).collect();
            assert_eq!(
                memo.past(kept)
                    .copied()
                    .collect::<std::collections::HashSet<_>>(),
                expected
            );
            memo.forget_past(kept);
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
        memo.insert(0, node(3));
        memo.forget_past(counts(10, 0));
        memo.insert(0, node(30));
        memo.insert(1, node(30));
        memo.insert(1, node(3));
        memo.forget_past(counts(10, 0));
        assert_eq!(memo.get(&0), None);
        assert_eq!(memo.get(&1), Some(&node(3)));
    }
}
