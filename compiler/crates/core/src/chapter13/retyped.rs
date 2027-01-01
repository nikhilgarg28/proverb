//! How the types, traits, implementations and logic of a revision differ
//! from those of the last one, and which rows lead to something that does.

use super::check::BodyFills;
use super::lookup::{Named, declared};
use super::naming::{Naming, Numbers, Part, Row, Table, found_by};
use super::{FnSig, Impl, Program, TraitDecl, exactly};
use crate::intern::{FxMap, FxSet};
use crate::layered::LayeredVec;
use crate::proof_kernel::Definitions;
use proverb_store::terms::Store;
use std::cell::Cell;
use std::sync::Arc;

/// A program with the kernel definitions that it was checked with, which
/// can be more than its own.
#[derive(Clone, Copy)]
pub(super) struct Revision<'a> {
    pub program: &'a Program,
    pub definitions: &'a Definitions,
}

/// What differs, apart from functions and statics.
#[derive(Default)]
pub(super) struct Retyped<'a> {
    /// Every position at which another row stands, also one that only moved.
    pub places: Vec<Row>,
    /// The rows that are new or say something else, where they stand now.
    pub fresh: Vec<Row>,
    /// The names of those rows, of the ones that are gone, of the types whose
    /// `drop` differs, and of traits that traded places.
    names: Vec<&'a str>,
    /// Those of them that are implementations, as they were and as they are.
    impls: Vec<&'a Impl>,
}

impl<'a> Retyped<'a> {
    /// None when something differs that an edit does not take part in, or
    /// the tables are not ones whose rows can be told apart by name.
    pub fn between(old: Revision<'a>, new: Revision<'a>) -> Option<Self> {
        exactly(|| Self::compare(old, new))
    }

    fn compare(old: Revision<'a>, new: Revision<'a>) -> Option<Self> {
        let (before, now) = (old.program, new.program);
        // The exhaustive pattern makes adding a Program field without
        // deciding its role a build error.
        macro_rules! same {
            ($($field:ident),+ $(,)?) => {{
                let Program {
                    bodies: _, statics: _, fns: _, definitions: _, inductives: _,
                    structs: _, enums: _, snaps: _, traits: _, impls: _, $($field),+
                } = now;
                true $(&& $field == &before.$field)+
            }};
        }
        if !same!(
            pointer_width,
            scalar_align,
            big_endian,
            erased_fns,
            bound,
            reserved,
            open,
            scope_trait,
            scope_trait_mut,
            during_trait,
            during_trait_mut,
            one_thread,
        ) {
            return None;
        }
        let mut edits = Self::default();
        let (types, terms) = (&before.inductives, &old.definitions.0);
        edits.table(Table::Inductive, types, &now.inductives, |d| &d.name)?;
        edits.table(Table::Definition, terms, &new.definitions.0, |d| &d.name)?;
        edits.declarations(Table::Struct, &before.structs, &now.structs)?;
        edits.declarations(Table::Enum, &before.enums, &now.enums)?;
        edits.declarations(Table::Snap, &before.snaps, &now.snaps)?;
        edits.declarations(Table::Trait, &before.traits, &now.traits)?;
        edits.trades(&before.traits, &now.traits);
        edits.implementations(&before.impls, &now.impls)?;
        Some(edits)
    }

    pub fn is_empty(&self) -> bool {
        self.places.is_empty() && self.names.is_empty()
    }

    /// Whether every one of them stands after the library's rows.
    pub fn only_after(&self, library: &Program) -> bool {
        self.places.iter().all(|&(table, i)| {
            i >= match table {
                Table::Inductive => library.inductives.len(),
                Table::Definition => library.definitions.len(),
                Table::Struct => library.structs.len(),
                Table::Enum => library.enums.len(),
                Table::Snap => library.snaps.len(),
                Table::Trait => library.traits.len(),
                Table::Impl => library.impls.len(),
                _ => return false,
            }
        })
    }

    /// Whether a row of one of these tables is new, gone or another one.
    pub fn touches(&self, tables: &[Table]) -> bool {
        self.places.iter().any(|(table, _)| tables.contains(table))
    }

    fn table<T: Clone + Eq>(
        &mut self,
        table: Table,
        old: &'a LayeredVec<T>,
        new: &'a LayeredVec<T>,
        name: fn(&T) -> &str,
    ) -> Option<()> {
        let places = new.changed_positions(old);
        let mut before = FxMap::default();
        for row in places.iter().filter_map(|&i| old.get(i)) {
            if before.insert(name(row), row).is_some() {
                return None;
            }
        }
        let mut now = FxSet::default();
        for i in places {
            self.places.push((table, i));
            let Some(row) = new.get(i) else { continue };
            let name = name(row);
            if !now.insert(name) {
                return None;
            }
            if before.remove(name) != Some(row) {
                self.fresh.push((table, i));
                self.names.push(name);
            }
        }
        self.names.extend(before.into_keys());
        Some(())
    }

    /// Counts traits that traded places as ones that differ: an `Any` names
    /// its traits in the order of their declarations (`core.any.type`). Of
    /// two that did, at least one stands elsewhere. Traits that only make
    /// room for others keep their order.
    fn trades(&mut self, old: &'a LayeredVec<TraitDecl>, new: &'a LayeredVec<TraitDecl>) {
        let changed = new.changed_positions(old);
        let (Some(&first), Some(&last)) = (changed.first(), changed.last()) else {
            return;
        };
        // One that moved can have passed others that stayed.
        let before: FxMap<_, _> = (first..=last)
            .filter_map(|i| Some((old.get(i)?.name.as_str(), i)))
            .collect();
        let stood = (first..=last).filter_map(|i| {
            let name = new.get(i)?.name.as_str();
            Some((name, *before.get(name)?, i))
        });
        if !stood.clone().map(|(_, was, _)| was).is_sorted() {
            let moved = stood.filter(|(_, was, is)| was != is);
            self.names.extend(moved.map(|(name, ..)| name));
        }
    }

    /// Counts a type whose `drop` has another signature as one that differs:
    /// what its `drop` asks for says how a value of it ends
    /// (`values.drop.discard`). `signatures` has every position where the
    /// functions differ.
    pub fn follow_drops(&mut self, old: &'a Program, new: &'a Program, signatures: &[usize]) {
        let drops = |p: &'a Program| {
            let rows = signatures.iter().filter_map(|&i| p.fns.get(i));
            rows.filter(|(_, sig)| sig.drop_def)
                .map(|(name, sig)| (name.as_str(), sig))
                .collect::<FxMap<&'a str, &'a FnSig>>()
        };
        let (before, now) = (drops(old), drops(new));
        let other = |f: &Option<String>| {
            let Some(f) = f.as_deref() else { return false };
            exactly(|| before.get(f) != now.get(f))
        };
        if before.is_empty() && now.is_empty() {
            return;
        }
        let structs = old.structs.iter().filter(|d| other(&d.drop));
        self.names.extend(structs.map(|d| d.name.as_str()));
        let enums = old.enums.iter().filter(|d| other(&d.drop));
        self.names.extend(enums.map(|d| d.name.as_str()));
    }

    /// Of these, a name finds the first row that has it.
    fn declarations<T: Named + Eq>(
        &mut self,
        table: Table,
        old: &'a LayeredVec<T>,
        new: &'a LayeredVec<T>,
    ) -> Option<()> {
        let from = self.fresh.len();
        self.table(table, old, new, T::name)?;
        let found = |&(_, i): &Row| {
            let row = &new[i];
            declared(new, row.name()).is_some_and(|first| std::ptr::eq(first, row))
        };
        self.fresh[from..].iter().all(found).then_some(())
    }

    fn implementations(
        &mut self,
        old: &'a LayeredVec<Impl>,
        new: &'a LayeredVec<Impl>,
    ) -> Option<()> {
        let (places, names) = (self.places.len(), self.names.len());
        self.declarations(Table::Impl, old, new)?;
        let names: FxSet<&str> = self.names[names..].iter().copied().collect();
        let rows = self.places[places..].iter();
        let rows = rows.flat_map(|&(_, i)| old.get(i).into_iter().chain(new.get(i)));
        self.impls
            .extend(rows.filter(|row| names.contains(row.name())));
        Some(())
    }

    /// The rows of the last revision that lead to something that differs,
    /// and the names on the way. A function's signature that does is among
    /// the rows, but what reads it is not. None when anything could.
    pub fn reached<'b>(
        &self,
        naming: &Naming,
        old: Revision<'b>,
        library: &Program,
    ) -> Option<(FxSet<Row>, FxSet<&'b str>)>
    where
        'a: 'b,
    {
        let own = |name: &str| {
            declared(&library.structs, name).is_none()
                && declared(&library.enums, name).is_none()
                && declared(&library.traits, name).is_none()
        };
        let mut from: FxSet<&'b str> = self.names.iter().copied().collect();
        for &row in &self.impls {
            let name = found_by(row, &own, &|name| from.contains(name))?;
            from.insert(name);
        }
        let everything = Cell::new(false);
        let p = old.program;
        let reached = naming.reached(from, |(table, i), known| {
            let name: &str = match table {
                Table::Inductive => &p.inductives[i].name,
                Table::Definition => &old.definitions.0[i].name,
                Table::Struct => &p.structs[i].name,
                Table::Enum => &p.enums[i].name,
                Table::Snap => &p.snaps[i].name,
                Table::Trait => &p.traits[i].name,
                Table::Static => &p.statics[i].name,
                Table::Impl => {
                    let of = found_by(&p.impls[i], &own, known);
                    everything.set(everything.get() || of.is_none());
                    return [Some(p.impls[i].name()), of];
                }
                // A body that is written inline is no row of its own.
                Table::Erased => {
                    everything.set(true);
                    return [None; 2];
                }
                Table::Fn | Table::Body => return [None; 2],
            };
            [Some(name), None]
        });
        (!everything.get()).then_some(reached)
    }
}

impl Naming {
    /// The names in every row that is not the library's.
    pub fn of(
        st: &mut Store,
        library: u32,
        pinned: &Program,
        now: Revision<'_>,
        proofs: &FxMap<String, BodyFills>,
        threads: usize,
    ) -> Self {
        let p = now.program;
        let mut rows = vec![];
        for (table, len, from) in [
            (
                Table::Inductive,
                p.inductives.len(),
                pinned.inductives.len(),
            ),
            (
                Table::Definition,
                now.definitions.len(),
                pinned.definitions.len(),
            ),
            (Table::Struct, p.structs.len(), pinned.structs.len()),
            (Table::Enum, p.enums.len(), pinned.enums.len()),
            (Table::Snap, p.snaps.len(), pinned.snaps.len()),
            (Table::Trait, p.traits.len(), pinned.traits.len()),
            (Table::Impl, p.impls.len(), pinned.impls.len()),
            (Table::Fn, p.fns.len(), pinned.fns.len()),
            (Table::Static, p.statics.len(), pinned.statics.len()),
            (Table::Erased, p.erased_fns.len(), pinned.erased_fns.len()),
            (Table::Body, p.bodies.len(), pinned.bodies.len()),
        ] {
            rows.extend((from..len).map(|i| (table, i)));
        }
        // Every question asks each part, so there are few of them.
        let size = rows.len().div_ceil(64).max(1024);
        let count = rows.len().div_ceil(size).max(1);
        // Each part puts trees into a store of its own over this one.
        let shared = Arc::new(std::mem::take(st));
        let parts = proverb_work::map_items(count, threads, |i| {
            let mut own = Store::over_sealed(shared.clone());
            let mut part = Part::default();
            for &at in rows.iter().skip(i * size).take(size) {
                if let Some(found) = part.numbers.of(&mut own, library, at, now, proofs) {
                    part.set(at, found);
                }
            }
            part
        });
        *st = Arc::into_inner(shared).expect("no part keeps the store");
        Self(parts)
    }

    /// Note what stands at a position now.
    pub fn update(
        &mut self,
        st: &mut Store,
        library: u32,
        at: Row,
        now: Revision<'_>,
        proofs: &FxMap<String, BodyFills>,
    ) {
        let part = self.part(at);
        match part.numbers.of(st, library, at, now, proofs) {
            Some(names) => part.set(at, names),
            None => part.remove(at),
        }
    }
}

impl Numbers {
    /// The names in the row at a position, if there is one.
    fn of(
        &mut self,
        st: &mut Store,
        library: u32,
        at: Row,
        now: Revision<'_>,
        proofs: &FxMap<String, BodyFills>,
    ) -> Option<Box<[u32]>> {
        let p = now.program;
        let (table, i) = at;
        macro_rules! read {
            ($rows:expr) => {
                $rows
                    .get(i)
                    .map(|row| self.read(st, library, row, std::iter::empty()))
            };
        }
        match table {
            Table::Inductive => read!(p.inductives),
            Table::Definition => read!(now.definitions.0),
            Table::Struct => read!(p.structs),
            Table::Enum => read!(p.enums),
            Table::Snap => read!(p.snaps),
            Table::Trait => read!(p.traits),
            Table::Impl => read!(p.impls),
            Table::Fn => read!(p.fns),
            Table::Static => read!(p.statics),
            Table::Erased => read!(p.erased_fns),
            Table::Body => p.bodies.get(i).map(|row| {
                let found = proofs.get(row.name()).into_iter();
                let found = found.flat_map(BodyFills::terms);
                self.read(st, library, &*row.read(), found)
            }),
        }
    }
}
