//! What the search reads from the facts in scope, kept from one goal to the
//! next. The goals of a function are asked in scopes that share most of their
//! entries, and what is read from an entry depends on that entry, on those
//! before it and on the kernel alone.

use super::embedded::Walked;
use super::laws;
use super::linear;
use super::powers::Powers;
use super::search::{
    END_FACT, Facts, Known, Moved, defined_value, facts_of_entry, prop_of, with_laws,
};
use super::table::Table;
use super::term::Tm;
use proverb_core::chapter13 as c;
use proverb_core::chapter13::followed::Followed;
use proverb_core::chapter13::kernel::Relations;
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Layer, Store, keeps_all};
use std::hash::Hash;
use std::rc::Rc;

pub(super) type Entry = (String, c::LogicalTy);

/// What the search keeps.
#[derive(Default)]
struct Memory {
    /// What the terms here are of.
    lineage: Vec<Layer>,
    readings: Readings,
    ends: Ends,
    walked: Walked,
    table: Table,
    has: Parts,
}

/// Of the terms asked about, whether something is in them.
#[derive(Default)]
pub(super) struct Parts {
    /// A call of an `open` fn.
    pub open: FxMap<Id, bool>,
    /// A value of a type without a snapshot type.
    pub unrepresented: FxMap<Id, bool>,
}

/// `f` with what the search keeps.
fn keeping<R>(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    f: impl FnOnce(&mut Memory, &mut Store) -> R,
) -> R {
    k.keeping(|kept: &mut Memory| {
        if !st.catch_up(&mut kept.lineage) {
            let lineage = st.lineage();
            if !keeps_all(&kept.lineage, &lineage) {
                *kept = Memory::default();
            }
            kept.lineage = lineage;
        }
        let out = f(kept, st);
        st.catch_up(&mut kept.lineage);
        out
    })
}

/// `f` with the last walk of a scope ([`super::embedded`]). What `f` calls
/// finds none.
pub(super) fn walked<R>(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    f: impl FnOnce(&mut Store, &mut Walked) -> R,
) -> R {
    let mut walked = keeping(k, st, |kept, _| std::mem::take(&mut kept.walked));
    let out = f(st, &mut walked);
    keeping(k, st, |kept, _| kept.walked = walked);
    out
}

/// `f` with the table of what the scope says ([`super::table`]). What `f`
/// calls finds an empty one.
pub(super) fn tabled<R>(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    f: impl FnOnce(&mut Store, &mut Table) -> R,
) -> R {
    let mut table = keeping(k, st, |kept, _| std::mem::take(&mut kept.table));
    let out = f(st, &mut table);
    keeping(k, st, |kept, _| kept.table = table);
    out
}

/// `f` with what is known of the parts of terms. It is the same for all goals
/// of a program, so each term is read once, not once for each goal that has it
/// in scope.
pub(super) fn parts<R>(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    f: impl FnOnce(&Store, &mut Parts) -> R,
) -> R {
    keeping(k, st, |kept, st| f(st, &mut kept.has))
}

/// The blocks that ended in the last scope asked for, which is not cut to what
/// is visible.
#[derive(Default)]
struct Ends {
    scope: Followed,
    at: Vec<usize>,
}

/// Whether a block has ended in `l` ([`END_FACT`]).
pub(super) fn has_ends(k: &c::kernel::Kernel<'_>, st: &mut Store, l: &[Entry]) -> bool {
    keeping(k, st, |kept, _| {
        let Ends { scope, at } = &mut kept.ends;
        let marks = k.marks(l);
        let shared = scope.shared(0, l, &marks);
        scope.truncate(shared);
        scope.mark(0, &marks);
        at.truncate(at.partition_point(|at| *at < shared));
        for (i, entry) in l.iter().enumerate().skip(shared) {
            if entry.0.starts_with(END_FACT) {
                at.push(i);
            }
            scope.push(entry.clone(), marks.at(i));
        }
        !at.is_empty()
    })
}

/// What was read in the last scope asked for.
#[derive(Default)]
pub(super) struct Readings {
    scope: Followed,
    /// By proposition, the entries that state just that, in order.
    stating: FxMap<Tm, Vec<usize>>,
    /// The entries that are laws of `==` ([`laws::LAW`]).
    laws: Vec<usize>,
    /// By entry, whether it or one before it calls an `open` fn, of as many
    /// entries as were asked about.
    pub calls_open: Vec<bool>,
    /// The definitions in scope that the search reads through, each after how
    /// many entries.
    definitions: Vec<(String, Tm)>,
    defined_at: Vec<usize>,
    /// By entry, the facts it states.
    facts: Vec<Box<Facts>>,
    /// By entry, the relations it applies ([`laws::applied`]), of as many
    /// entries as were asked about.
    applied: Vec<Vec<(Tm, Tm)>>,
    pub linear: linear::Kept,
    /// By how many entries, what follows from those alone ([`follows`]).
    pub forward: Scoped<usize, Rc<Facts>>,
    pub absurd: Scoped<usize, Option<Tm>>,
    pub falsity: Scoped<usize, Option<Tm>>,
    pub known: Scoped<usize, Rc<Known>>,
    pub powers: Scoped<usize, Rc<Powers>>,
    pub moved: Moved,
}

/// `f` with the readings of the scope `l`.
pub(super) fn reading<R>(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[Entry],
    f: impl FnOnce(&mut Readings, &mut Store) -> R,
) -> R {
    keeping(k, st, |kept, st| {
        kept.readings.enter(k, st, l);
        f(&mut kept.readings, st)
    })
}

/// What follows from the scope `l` whatever the goal is, worked out for the
/// first goal in `l` and kept in `place` until an entry of `l` goes.
pub(super) fn follows<T: Clone>(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[Entry],
    place: fn(&mut Readings) -> &mut Scoped<usize, T>,
    work_out: impl FnOnce(&mut Store) -> T,
) -> T {
    if let Some(kept) = reading(k, st, l, |read, _| place(read).get(l.len())) {
        return kept;
    }
    let found = work_out(st);
    reading(k, st, l, |read, _| {
        place(read).insert(l.len(), l.len(), found.clone());
    });
    found
}

impl Readings {
    /// Forgets what the entries that are not in `l` said, and reads the new
    /// ones.
    fn enter(&mut self, k: &c::kernel::Kernel<'_>, st: &mut Store, l: &[Entry]) {
        let marks = k.marks(l);
        let shared = self.scope.shared(0, l, &marks);
        for (_, a) in &self.scope.entries()[shared..] {
            // the last entries go, so each is the last of those that state it
            if let Some(stating) = prop_of(a).and_then(|p| self.stating.get_mut(&p)) {
                stating.pop();
            }
        }
        self.scope.truncate(shared);
        self.scope.mark(0, &marks);
        self.laws
            .truncate(self.laws.partition_point(|at| *at < shared));
        self.calls_open.truncate(shared);
        self.facts.truncate(shared);
        self.applied.truncate(shared);
        let defined = self.defined_at.partition_point(|at| *at < shared);
        self.defined_at.truncate(defined);
        self.definitions.truncate(defined);
        self.linear.leave(shared);
        self.forward.leave(shared);
        self.absurd.leave(shared);
        self.falsity.leave(shared);
        self.known.leave(shared);
        self.powers.leave(shared);
        self.moved.computed.leave(shared);
        if shared == 0 {
            // another function's scope
            self.moved = Moved::default();
        }
        for (at, (x, a)) in l.iter().enumerate().skip(shared) {
            if let Some(value) = defined_value(k, st, a, &self.definitions) {
                self.definitions.push((x.clone(), value));
                self.defined_at.push(at);
            }
            let facts = facts_of_entry(k, st, x, a, &self.definitions);
            self.facts.push(facts.into());
            if let Some(stated) = prop_of(a) {
                self.stating.entry(stated).or_default().push(at);
            }
            if x.starts_with(laws::LAW) {
                self.laws.push(at);
            }
            self.scope.push((x.clone(), a.clone()), marks.at(at));
        }
    }

    /// The last entry that states `goal`, word for word.
    pub fn stating(&self, goal: Tm) -> Option<&str> {
        let at = *self.stating.get(&goal)?.last()?;
        Some(&self.scope.entries()[at].0)
    }

    /// Each of the relations `known` that the entries apply, with a value it
    /// is applied to, in the order of the entries.
    pub fn applied(&mut self, st: &mut Store, known: &Relations) -> impl Iterator<Item = (Tm, Tm)> {
        for (_, a) in &self.scope.entries()[self.applied.len()..] {
            let fact = prop_of(a);
            let found = fact.map(|t| laws::applied(st, known, t));
            self.applied.push(found.unwrap_or_default());
        }
        self.applied.iter().flatten().copied()
    }

    /// The facts that the entries from the `from`th on state, newest first,
    /// and what the laws of `==` add to them (`logic.hole.laws`).
    pub fn facts(&self, st: &mut Store, from: usize) -> Vec<(Tm, Tm)> {
        let stated = self.facts[from..].iter().rev().flat_map(|f| f.iter());
        let laws = self.laws(st);
        with_laws(st, &laws, stated.copied().collect())
    }

    /// The laws of `==` in scope.
    pub fn laws(&self, st: &mut Store) -> laws::Laws {
        laws::Laws::of(st, self.laws.iter().map(|at| &self.scope.entries()[*at]))
    }
}

/// What was worked out for each key, forgotten with the scope it was worked
/// out in.
pub(super) struct Scoped<K, V> {
    of: FxMap<K, V>,
    /// The keys in the order they came, each with the length of the scope.
    order: Vec<(usize, K)>,
}

impl<K, V> Default for Scoped<K, V> {
    fn default() -> Self {
        Scoped {
            of: FxMap::default(),
            order: vec![],
        }
    }
}

impl<K: Copy + Eq + Hash, V: Clone> Scoped<K, V> {
    pub fn get(&self, key: K) -> Option<V> {
        self.of.get(&key).cloned()
    }

    /// The value kept for the longest scope, and its key.
    pub fn last(&self) -> Option<(K, V)> {
        let (_, key) = self.order.last()?;
        Some((*key, self.get(*key)?))
    }

    pub fn is_empty(&self) -> bool {
        self.of.is_empty()
    }

    /// Keeps the `value` worked out for `key` in a scope of `len` entries.
    pub fn insert(&mut self, len: usize, key: K, value: V) {
        self.of.insert(key, value);
        self.order.push((len, key));
    }

    /// Forgets what was worked out in a scope of more than `len` entries.
    pub fn leave(&mut self, len: usize) {
        while let Some((_, key)) = self.order.pop_if(|(at, _)| *at > len) {
            self.of.remove(&key);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::linear::prove;
    use super::super::trees::prop;
    use super::*;
    use c::tree::{apps, c as konst, id, nat, var};

    /// A goal in scopes that differ in one entry, asked one after another and
    /// each of a new kernel: with `v` defined, a fact about `v` is one about
    /// its value, and with other facts of the same names there is no proof.
    #[test]
    fn a_scope_is_read_as_if_it_were_the_first() {
        let st = &mut c::new_store();
        let le = |a, b| apps(konst("Nat.le", &[]), [a, b]);
        let mut entry = |x: &str, a: c::TmTree| (x.to_owned(), prop(st, &a));
        let [x, y, v] = ["x", "y", "v"].map(|x| entry(x, konst("Nat", &[])));
        let below = entry("p", le(var("x"), var("v")));
        let under = entry("q", le(var("v"), var("y")));
        let other = entry("q", le(var("v"), nat(3)));
        let [is_x, is_y] = ["x", "y"].map(|value| {
            let r#type = std::sync::Arc::new(v.1.clone());
            let value = id(st, &var(value));
            ("v".to_owned(), c::LogicalTy::Defined { r#type, value })
        });
        let scopes = [
            (vec![&x, &y, &v, &below, &under], true),
            (vec![&x, &y, &v, &below, &other], false),
            (vec![&x, &y, &v, &below, &under], true),
            (vec![&x, &y, &v, &under], false),
            (vec![&x, &y, &is_x, &under], true),
            (vec![&x, &y, &is_y, &below], true),
            (vec![&x, &y, &is_y, &under], false),
            (vec![&x, &y, &v, &below], false),
        ];
        let goal = id(st, &le(var("x"), var("y")));
        let kept = c::kernel::Kernel::new(st, c::prelude());
        for (l, proved) in scopes {
            let l: Vec<Entry> = l.into_iter().cloned().collect();
            let new = c::kernel::Kernel::new(st, c::prelude());
            let found = prove(&kept, st, &l, goal);
            assert_eq!(found, prove(&new, st, &l, goal));
            assert_eq!(found.is_ok(), proved);
        }
    }
}
