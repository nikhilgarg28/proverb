//! A live session takes its signatures on to the next revision of the
//! program. The declarations that an edit changed, and those whose headers
//! name one of them, are collected again, each under the number that it
//! had. The passes over every declaration then go through these alone,
//! with those whose reports read a set of implementations that differs.

use crate::associated::Root;
use crate::items::{
    AdtSig, ConstantFns, FnId, FnSig, ImplId, ImplSig, PropSig, Reader, Sigs, TraitSig,
    collect_declaration, inherit_bounds, inherit_values, joined, runtime_parameters_in_logic,
};
use crate::record::{Dep, Recording};
use crate::ty::{FastMap, Kind, Store, Ty};
use proverb_resolve::{Def, Displacement, FileId, ItemId, Resolved};
use proverb_syntax::{Kind as K, hash::FastSet};
use std::sync::{Arc, Mutex};

/// The declarations that the passes over every declaration still have to
/// go through, in order.
#[derive(Clone, Default)]
pub(crate) struct Pending {
    pub fns: Vec<usize>,
    pub impls: Vec<usize>,
    pub adts: Vec<ItemId>,
    pub traits: Vec<ItemId>,
}

impl Pending {
    fn add(&mut self, row: Row) {
        match row {
            Row::Function(i) => self.fns.push(i),
            Row::Impl(i) => self.impls.push(i),
            Row::Adt(id) => self.adts.push(id),
            Row::Trait(id) => self.traits.push(id),
        }
    }

    fn order(&mut self) {
        for numbers in [&mut self.fns, &mut self.impls] {
            numbers.sort_unstable();
            numbers.dedup();
        }
        for items in [&mut self.adts, &mut self.traits] {
            items.sort_unstable_by_key(|id| id.0);
            items.dedup();
        }
    }
}

/// A declaration that the reports take on its own.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Row {
    Function(usize),
    Impl(usize),
    Adt(ItemId),
    Trait(ItemId),
}

/// The declarations whose reports read each set of implementations.
type RowsBySet = Mutex<FastMap<Dep, FastSet<Row>>>;

/// These in a live session. All else that a report reads is named in the
/// header of its declaration, or of an implementation in one of these sets.
#[derive(Clone, Default)]
pub(crate) struct ReportReads(Option<Arc<RowsBySet>>);

impl ReportReads {
    pub fn kept() -> Self {
        Self(Some(Arc::default()))
    }

    /// Note what is read for the reports on `row` until the result drops.
    pub fn note(&self, row: Row) -> Option<Recording<impl FnMut(&[Dep]) + use<>>> {
        let rows = self.0.clone()?;
        Some(Recording::new(move |deps| {
            let sets = deps
                .iter()
                .filter(|dep| matches!(dep, Dep::Whole | Dep::ImplsOf(_) | Dep::ImplsOfTrait(_)));
            let mut rows = rows.lock().expect("no report panicked");
            for &dep in sets {
                rows.entry(dep).or_default().insert(row);
            }
        }))
    }

    fn of(&self, sets: impl Iterator<Item = Dep>) -> Vec<Row> {
        let Some(rows) = &self.0 else {
            return Vec::new();
        };
        let rows = rows.lock().expect("no report panicked");
        let read = sets.filter_map(|dep| rows.get(&dep));
        read.flatten().copied().collect()
    }
}

/// What finds the declarations of a session by where they are, for those
/// columns that hold absolute positions and for the numbers of rows.
#[derive(Clone, Default)]
pub(crate) struct PositionIndex {
    data: FastMap<FileId, Vec<ItemId>>,
    /// the declared propositions
    props: FastMap<FileId, Vec<ItemId>>,
    impls: FastMap<(FileId, u32), ImplId>,
    anchors: Arc<Vec<u32>>,
    /// The defaults that signatures filled in, by the file that has them.
    filled: FastMap<FileId, Vec<(usize, usize)>>,
}

impl PositionIndex {
    /// Those after the first `fns` functions and `impls` implementations,
    /// which the library declares.
    pub fn new(sigs: &Sigs, fns: usize, impls: usize, resolved: &Resolved) -> Self {
        let mut index = Self::default();
        for &id in sigs.adts.unrecorded().keys() {
            index.add_data(sigs, id);
        }
        for &id in sigs.props.unrecorded().keys() {
            index.add_prop(sigs, id, resolved);
        }
        let rows = sigs.impls.unrecorded().iter().enumerate();
        for (i, imp) in rows.skip(impls).filter(|(_, imp)| !imp.gone()) {
            let at = (imp.file, imp.node);
            index.impls.insert(at, ImplId(i as u32));
        }
        let fns: Vec<_> = (sigs.fns.indexed_from(fns)).map(|(i, _)| i).collect();
        index.add_functions(sigs, &fns, resolved);
        index
    }

    fn add_data(&mut self, sigs: &Sigs, id: ItemId) {
        let file = sigs.adts.unrecorded()[&id].file;
        self.data.entry(file).or_default().push(id);
    }

    fn add_prop(&mut self, sigs: &Sigs, id: ItemId, resolved: &Resolved) {
        if sigs.props.unrecorded()[&id].arms.is_some() {
            let file = resolved.world.item(id).file;
            self.props.entry(file).or_default().push(id);
        }
    }

    fn add_functions(&mut self, sigs: &Sigs, functions: &[usize], resolved: &Resolved) {
        let anchors = Arc::make_mut(&mut self.anchors);
        anchors.resize(sigs.fns.len(), 0);
        for &i in functions {
            let f = sigs.fns.original(i).expect("a function of the table");
            let tree = &resolved.world.file(f.file).parsed.tree;
            anchors[i] = tree.node(f.node).span().start;
            for (j, d) in f.filled.iter().enumerate() {
                self.filled.entry(d.file).or_default().push((i, j));
            }
        }
    }

    /// Forget declarations that are gone or written again.
    fn forget(&mut self, rows: &Rows, items: &FastSet<ItemId>) {
        let functions: FastSet<_> = rows.fns.values().map(|id| id.0 as usize).collect();
        for at in self.filled.values_mut() {
            at.retain(|(i, _)| !functions.contains(i));
        }
        for all in self.data.values_mut().chain(self.props.values_mut()) {
            all.retain(|id| !items.contains(id));
        }
        for at in rows.impls.keys() {
            self.impls.remove(at);
        }
    }
}

/// A declaration at the root of a file.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Declared {
    pub file: FileId,
    pub node: u32,
    pub kind: K,
    /// what it declares, if that has a name of its own
    pub item: Option<ItemId>,
}

/// What an edit does to the declarations at the roots of client files.
pub(crate) struct Changes<'a> {
    pub movement: Option<&'a Displacement>,
    /// The files that have some of these declarations.
    pub files: Vec<FileId>,
    /// Those to collect again, or for the first time.
    pub collect: Vec<Declared>,
    pub gone: Vec<Declared>,
    pub is_generated: IsGenerated,
}

/// Whether a name is one that expansion gives to a type of its own. Only
/// what one function expands to can name such a type.
pub type IsGenerated = fn(&str) -> bool;

/// What became of the numbered rows.
#[derive(Default)]
pub(crate) struct Revised {
    /// the functions collected again, and the new ones
    pub collected: Vec<FnId>,
    pub added: Vec<((FileId, u32), FnId)>,
    pub gone: Vec<((FileId, u32), FnId)>,
    pub impls: Vec<ImplId>,
    pub added_impls: Vec<((FileId, u32), ImplId)>,
    pub gone_impls: Vec<((FileId, u32), ImplId)>,
    /// the sets of implementations that hold one that is another now
    pub sets: Vec<Dep>,
    /// those of these sets that are only so for implementations of
    /// generated types
    pub generated: Vec<Dep>,
}

impl Revised {
    fn reaches(&mut self, sets: impl Iterator<Item = Dep>, generated: bool) {
        let to = if generated {
            &mut self.generated
        } else {
            &mut self.sets
        };
        to.extend(sets);
    }

    fn settle(&mut self) {
        for sets in [&mut self.sets, &mut self.generated] {
            sets.sort_unstable();
            sets.dedup();
        }
        let known = &self.sets;
        self.generated.retain(|set| !known.contains(set));
    }

    /// All these sets.
    pub fn sets(&self) -> impl Iterator<Item = Dep> + '_ {
        self.sets.iter().chain(&self.generated).copied()
    }
}

/// The numbers of the functions and implementations that some declarations
/// had, by where each is.
#[derive(Default)]
struct Rows {
    fns: FastMap<(FileId, u32), FnId>,
    impls: FastMap<(FileId, u32), ImplId>,
}

impl ImplSig {
    /// What stands in the place of an implementation that is gone. Its
    /// number is given to no other.
    fn tombstone() -> Self {
        Self {
            file: FileId(0),
            node: u32::MAX,
            self_ty: Ty(0),
            interface: None,
            interface_args: None,
            const_trait_arguments: Box::default(),
            interface_indices: Vec::new(),
            generics: Vec::new(),
            logical_tys: Vec::new(),
            bounds: Vec::new(),
            equalities: Vec::new(),
            methods: Vec::new(),
            associated: Vec::new(),
            inherited: Vec::new(),
            derived: false,
            consts: Vec::new(),
            constants: Vec::new(),
        }
    }

    pub(crate) fn gone(&self) -> bool {
        self.node == u32::MAX
    }
}

impl Sigs {
    /// Follow declarations that only moved.
    pub(crate) fn project_positions(
        &mut self,
        change: &Displacement,
        index: &PositionIndex,
        resolved: &Resolved,
    ) -> Option<()> {
        self.project_columns(change, index)?;
        let tree = |file| (file, resolved.world.file(file).parsed.tree.clone());
        let moved = change.files().map(tree);
        self.fns.advance(index.anchors.clone(), moved);
        Some(())
    }

    /// Those columns that hold positions outside the function table. All
    /// others are indexed by nodes or declarations.
    fn project_columns(&mut self, change: &Displacement, index: &PositionIndex) -> Option<()> {
        for file in change.files() {
            for id in index.data.get(&file).into_iter().flatten() {
                let a = self.adts.get_mut(id)?;
                a.class_span = change.project(file, a.class_span)?;
                for f in &mut a.fields {
                    f.span = change.project(file, f.span)?;
                }
                for v in &mut a.variants {
                    v.span = change.project(file, v.span)?;
                }
            }
            for id in index.props.get(&file).into_iter().flatten() {
                for arm in self.props.get_mut(id)?.arms.iter_mut().flatten() {
                    arm.span = change.project(file, arm.span)?;
                }
            }
            // Filled defaults can refer to another file. Their sites follow
            // their own file independently of the function's start.
            for &(i, j) in index.filled.get(&file).into_iter().flatten() {
                let default = &mut self.fns.original_mut(i)?.filled[j];
                default.at = change.project(file, default.at)?;
            }
        }
        Some(())
    }

    /// The rows that some declarations have.
    fn rows_of<'d>(
        &self,
        positions: &PositionIndex,
        declared: impl Iterator<Item = &'d Declared>,
    ) -> Option<Rows> {
        let mut rows = Rows::default();
        for d in declared {
            let at = (d.file, d.node);
            let members = match d.kind {
                K::FnItem => {
                    let id = *self.fn_of_item.unrecorded().get(&d.item?)?;
                    rows.fns.insert(at, id);
                    &[][..]
                }
                // a logical constant is a logic fn as well (`const.logical`)
                K::ConstItem => {
                    if let Some(&id) = self.fn_of_item.unrecorded().get(&d.item?) {
                        rows.fns.insert(at, id);
                    }
                    &[]
                }
                K::ImplItem => {
                    let id = *positions.impls.get(&at)?;
                    rows.impls.insert(at, id);
                    &self.impls.unrecorded()[id.0 as usize].methods
                }
                K::TraitItem => &self.traits.unrecorded().get(&d.item?)?.methods,
                _ => &[],
            };
            let constants = match d.kind {
                K::ImplItem => {
                    let id = rows.impls[&at];
                    &self.impls.unrecorded()[id.0 as usize].consts[..]
                }
                _ => &[],
            };
            let constants = constants.iter().filter_map(|c| c.function.as_ref());
            // a trait's default for a constant is no member of it
            let functions = match d.kind {
                K::ImplItem => {
                    let id = rows.impls[&at];
                    &self.impls.unrecorded()[id.0 as usize].constants[..]
                }
                K::TraitItem => &self.traits.unrecorded().get(&d.item?)?.constants,
                _ => &[],
            };
            let functions: Vec<_> = functions.iter().flat_map(|c| c.iter()).collect();
            for &id in members.iter().chain(constants).chain(&functions) {
                let f = self.fns.original(id.0 as usize)?;
                rows.fns.insert((f.file, f.node), id);
            }
        }
        Some(rows)
    }

    /// Whether a function is one of two that a constant is, or the types of
    /// one that is not a trait's could make it so.
    fn has_model(&self, id: FnId) -> bool {
        (self.fns.original(id.0 as usize)).is_some_and(|f| f.constant.is_some())
    }

    /// Whether a value of a type holds a proof or another logical value, as
    /// `holds_proof` finds it in what is written. `seen` has the data types
    /// that were looked into.
    fn holds_logical(&self, ty: Ty, seen: &mut FastSet<ItemId>) -> bool {
        let kind = self.interner.global_kind(ty);
        let mut any = |parts: &[Ty]| parts.iter().any(|&t| self.holds_logical(t, seen));
        match kind {
            Kind::Array(element, _) => any(&[element]),
            Kind::Tuple(parts) => any(self.interner.global_list(parts)),
            Kind::Adt(id, arguments) => {
                any(self.interner.global_list(arguments)) || self.data_holds_logical(id, seen)
            }
            _ => self.logical_value(kind),
        }
    }

    fn data_holds_logical(&self, id: ItemId, seen: &mut FastSet<ItemId>) -> bool {
        let Some(data) = self.adts.unrecorded().get(&id).filter(|_| seen.insert(id)) else {
            return false;
        };
        let fields = data.fields.iter().map(|f| f.ty);
        let payloads = data.variants.iter().flat_map(|v| v.payload.iter().copied());
        data.logical || fields.chain(payloads).any(|t| self.holds_logical(t, seen))
    }

    /// The sets that hold an implementation.
    fn sets_of(&self, i: usize) -> impl Iterator<Item = Dep> + use<> {
        let imp = &self.impls.unrecorded()[i];
        let of = match self.interner.global_kind(imp.self_ty) {
            Kind::Adt(id, _) => Some(Dep::ImplsOf(id)),
            _ => None,
        };
        let of_trait = match imp.interface {
            Some((Def::Item(id), _)) => Some(Dep::ImplsOfTrait(id)),
            _ => None,
        };
        of.into_iter().chain(of_trait)
    }

    /// Go on to a revision in which only `changes` have other signatures.
    /// `known` has what these declared before, by which the old rows are
    /// found. None if a pass has something to report, or the edit changes
    /// what no table here follows.
    pub(crate) fn revise(
        &mut self,
        changes: &Changes<'_>,
        known: &[Declared],
        positions: &mut PositionIndex,
        identities: Arc<crate::identity::Identities>,
        resolved: &Resolved,
        threads: usize,
    ) -> Option<Revised> {
        let reader = Reader::new(resolved);
        let mut revised = Revised::default();
        let old = self.rows_of(positions, known.iter().chain(&changes.gone))?;
        let impl_equalities = |sigs: &Self| {
            let mut impls = sigs.impls.unrecorded().iter();
            impls.any(|imp| !imp.equalities.is_empty())
        };
        let had_equalities = impl_equalities(self);

        let generated = |sigs: &Self, i: usize| {
            let receiver = sigs.impls.unrecorded()[i].self_ty;
            matches!(sigs.interner.global_kind(receiver), Kind::Adt(id, _)
                if (changes.is_generated)(&sigs.adts.unrecorded()[&id].name))
        };
        // Everything that finds an implementation reads its old row.
        for id in old.impls.values() {
            let i = id.0 as usize;
            if self.impls.unrecorded()[i].derived {
                return None;
            }
            revised.reaches(self.sets_of(i), generated(self, i));
            self.unindex_impl(i);
        }
        // a constant whose value holds a proof is two functions, which only
        // the types it is made of show (`const.proof`)
        let declared = known.iter().chain(&changes.gone).filter_map(|d| d.item);
        if old.fns.values().any(|&id| self.has_model(id))
            || (declared.into_iter()).any(|id| self.data_holds_logical(id, &mut Default::default()))
        {
            return None;
        }
        let heads = Arc::make_mut(&mut self.short_heads);
        for (&(file, node), id) in &old.impls {
            let receiver = self.impls.unrecorded()[id.0 as usize].self_ty;
            let receiver = match self.interner.global_kind(receiver) {
                Kind::Adt(id, _) => Some(Root::Data(id)),
                kind => crate::associated::primitive(kind),
            };
            heads.remove(receiver, file, node)?;
        }
        let items = changes.collect.iter().chain(&changes.gone);
        let items: FastSet<_> = items.filter_map(|d| d.item).collect();
        positions.forget(&old, &items);
        if let Some(movement) = changes.movement {
            self.project_columns(movement, positions)?;
        }
        for d in &changes.gone {
            self.remove(d);
        }

        let heads = Arc::make_mut(&mut self.short_heads);
        for d in &changes.collect {
            if d.kind == K::ImplItem {
                heads.insert(&reader, d.file, reader.node(d.file, d.node))?;
            } else if d.kind == K::TypeItem
                && let Some(item) = d.item
            {
                self.aliases.insert(item, (d.file, d.node));
            }
        }
        // A few are done before another thread has started.
        let threads = if changes.files.len() < 8 { 1 } else { threads };
        let part = self.collect_again(&reader, &changes.collect, threads);
        if !part.diags.is_empty() || part.impls.unrecorded().iter().any(|imp| imp.derived) {
            return None;
        }
        if part.pending_functions().any(|f| f.constant.is_some()) {
            return None;
        }
        let known_values = self.interner.written.len();
        let mut pending = self.take_in(part, &old, &mut revised);
        let mut data = pending.adts.iter();
        if data.any(|&id| self.data_holds_logical(id, &mut Default::default())) {
            return None;
        }
        for id in &pending.adts {
            positions.add_data(self, *id);
        }
        for d in &changes.collect {
            if let Some(id) = d.item
                && self.props.unrecorded().contains_key(&id)
            {
                positions.add_prop(self, id, resolved);
            }
        }
        for &(at, id) in &revised.added_impls {
            positions.impls.insert(at, id);
        }
        for &id in &revised.impls {
            let imp = &self.impls.unrecorded()[id.0 as usize];
            positions.impls.insert((imp.file, imp.node), id);
        }
        positions.add_functions(self, &pending.fns, resolved);
        let moved = changes.movement.iter().flat_map(|m| m.files());
        let files = moved.chain(changes.files.iter().copied());
        let trees = files.map(|file| (file, resolved.world.file(file).parsed.tree.clone()));
        self.fns.advance(positions.anchors.clone(), trees);
        let added: FastMap<_, _> = revised.added.iter().copied().collect();
        let number = |at: (FileId, u32)| old.fns.get(&at).or_else(|| added.get(&at)).copied();
        for d in &changes.collect {
            let at = (d.file, d.node);
            if d.kind == K::FnItem {
                self.fn_of_item.insert(d.item?, number(at)?);
            } else if d.kind == K::ConstItem {
                // a logic fn only where its type is logical (`const.logical`)
                let gone = revised.gone.iter().any(|(a, _)| *a == at);
                match number(at).filter(|_| !gone) {
                    Some(id) => self.fn_of_item.insert(d.item?, id),
                    None => self.fn_of_item.remove(&d.item?),
                };
            }
        }
        self.identities = identities;
        let impls: Vec<_> = pending.impls.clone();
        for &i in &impls {
            self.index_impl(i);
            revised.reaches(self.sets_of(i), generated(self, i));
        }
        if (!old.impls.is_empty() || !impls.is_empty()) && impl_equalities(self) != had_equalities {
            return None;
        }
        revised.settle();

        let functions_only = pending.impls.is_empty()
            && pending.adts.is_empty()
            && pending.traits.is_empty()
            && revised.sets().next().is_none()
            && !changes
                .gone
                .iter()
                .any(|d| d.item.is_some() && d.kind != K::FnItem);
        // What a derived `drop` needs follows from the `drop` of every type
        // in it, so all are worked out again. No type here is in one that
        // the library derives.
        let ends = |i: usize| {
            let interface = &self.impls.unrecorded()[i].interface;
            matches!(interface, Some((Def::Item(id), _)) if Some(*id) == self.drop_trait)
        };
        let derived = |id: &ImplId| {
            let receiver = self.impls.unrecorded()[id.0 as usize].self_ty;
            ends(id.0 as usize)
                && matches!(self.interner.global_kind(receiver), Kind::Adt(id, _)
                    if self.adts.unrecorded()[&id].derives_drop)
        };
        if (!pending.adts.is_empty() || pending.impls.iter().any(|&i| ends(i)))
            && positions.impls.values().any(derived)
        {
            return None;
        }
        self.pending = Some(pending.clone());
        inherit_values(self);
        inherit_bounds(self, resolved);
        runtime_parameters_in_logic(self);
        if !functions_only {
            self.solver = Default::default();
            crate::finite::hold_inline(self);
            crate::send::reach_all(self);
        }
        crate::implied_equalities(self);
        crate::defaults::lower(&reader, self);

        // The reports on these, and on those that asked for an
        // implementation where the answer can be another now.
        if revised.sets().next().is_some() {
            let sets = revised.sets().chain([Dep::Whole]);
            for row in self.report_reads.of(sets) {
                let lives = match row {
                    Row::Function(i) => self.fns.lives(i),
                    Row::Impl(i) => !self.impls.unrecorded()[i].gone(),
                    Row::Adt(id) => self.adts.unrecorded().contains_key(&id),
                    Row::Trait(id) => self.traits.unrecorded().contains_key(&id),
                };
                if lives {
                    pending.add(row);
                }
            }
            pending.order();
            self.pending = Some(pending);
        }
        let found = self.examine(&reader, known_values, threads);
        self.pending = None;
        found.then_some(revised)
    }

    /// What the declarations of `collect` say, which are in the order of
    /// their files.
    fn collect_again(&self, reader: &Reader<'_>, collect: &[Declared], threads: usize) -> Sigs {
        let collected = |of: &[Declared]| {
            let mut part = Sigs {
                short_heads: self.short_heads.clone(),
                ..Default::default()
            };
            for d in of {
                let decl = reader.node(d.file, d.node);
                collect_declaration(reader, &mut part, &self.aliases, d.item, d.file, decl);
            }
            part
        };
        if threads == 1 {
            return collected(collect);
        }
        let files: Vec<_> = collect.chunk_by(|a, b| a.file == b.file).collect();
        let parts = proverb_resolve::in_parallel(files.len(), threads, |i| collected(files[i]));
        let world = &reader.resolved().world;
        joined(Sigs::default(), parts, |id| world.item(id).file)
    }

    /// Whether every pass goes through what is pending without a report.
    fn examine(&self, reader: &Reader<'_>, known_values: usize, threads: usize) -> bool {
        let founded = crate::founded::check(reader, self);
        self.diags.is_empty()
            && founded.diags.is_empty()
            && founded.self_requiring.is_empty()
            && crate::finite::check(reader, self).is_empty()
            && crate::finite::trait_values(
                reader,
                &self.interner,
                &self.held_inline,
                &self.interner.written[known_values..],
            )
            .is_empty()
            && crate::recursive::check(self).is_empty()
            && crate::declaration_reports(reader, self, threads).is_empty()
    }

    /// Take away the rows of a declaration that is gone, but for those with
    /// numbers.
    fn remove(&mut self, d: &Declared) {
        let Some(id) = d.item else { return };
        self.adts.remove(&id);
        self.foreign_adts.remove(&id);
        self.held_inline.remove(&id);
        self.reached.remove(&id);
        self.traits.remove(&id);
        self.interface_fns.remove(&id);
        self.values.remove(&id);
        self.props.remove(&id);
        self.aliases.remove(&id);
        self.fn_of_item.remove(&id);
        self.impls_of.remove(&id);
        self.adt_methods.remove(&id);
        self.impls_of_trait.remove(&id);
    }

    /// Put the rows of `part` in the places of the old ones that were
    /// declared at the same addresses, and the others after all rows. The
    /// old ones that have no successor are gone.
    fn take_in(&mut self, part: Sigs, old: &Rows, revised: &mut Revised) -> Pending {
        let from = part.interner;
        let mut memo = FastMap::default();
        let interner = &mut self.interner;
        let mut mv = |t: Ty| interner.import(&from, t, &mut memo);
        let by_item = |items: &mut Vec<ItemId>| items.sort_unstable_by_key(|id| id.0);

        let mut pending = Pending::default();
        let mut adts: FastMap<ItemId, AdtSig> = part.adts.into_iter().collect();
        pending.adts = adts.keys().copied().collect();
        by_item(&mut pending.adts);
        for id in &pending.adts {
            adts.get_mut(id).expect("a row").map_types(&mut mv);
        }
        let mut fns: Vec<FnSig> = part.fns.into_iter().collect();
        fns.iter_mut().for_each(|f| f.map_types(&mut mv));
        let mut impls: Vec<ImplSig> = part.impls.into_iter().collect();
        impls.iter_mut().for_each(|imp| imp.map_types(&mut mv));
        let mut traits: FastMap<ItemId, TraitSig> = part.traits.into_iter().collect();
        pending.traits = traits.keys().copied().collect();
        by_item(&mut pending.traits);
        for id in &pending.traits {
            traits.get_mut(id).expect("a row").map_types(&mut mv);
        }
        let mut values: Vec<(ItemId, Ty)> = part.values.into_iter().collect();
        values.sort_unstable_by_key(|(id, _)| id.0);
        values.iter_mut().for_each(|(_, ty)| *ty = mv(*ty));
        let mut props: Vec<(ItemId, PropSig)> = part.props.into_iter().collect();
        props.sort_unstable_by_key(|(id, _)| id.0);
        props.iter_mut().for_each(|(_, p)| p.map_types(&mut mv));
        let written: Vec<_> = (from.written.iter())
            .map(|&(t, file, node)| (mv(t), file, node))
            .collect();
        for (t, file, node) in written {
            Store::written(&mut self.interner, t, file, node);
        }

        // Implementations first: a function names the one that it is in.
        let first = self.impls.unrecorded().len();
        let mut next = first;
        let impl_numbers: Vec<_> = (impls.iter())
            .map(|imp| {
                old.impls.get(&(imp.file, imp.node)).map_or_else(
                    || {
                        next += 1;
                        ImplId(next as u32 - 1)
                    },
                    |id| *id,
                )
            })
            .collect();
        for f in &mut fns {
            f.owner = f.owner.map(|o| impl_numbers[o.0 as usize]);
        }
        let stay: FastSet<_> = fns.iter().map(|f| (f.file, f.node)).collect();
        let gone = old.fns.iter().filter(|(at, _)| !stay.contains(*at));
        revised.gone = gone.map(|(&at, &id)| (at, id)).collect();
        revised.gone.sort_unstable_by_key(|(_, id)| id.0);
        let places: Vec<_> = fns.iter().map(|f| (f.file, f.node)).collect();
        let numbers = places
            .iter()
            .map(|at| old.fns.get(at).map(|id| id.0 as usize));
        let now = self.fns.revise(
            revised.gone.iter().map(|(_, id)| id.0 as usize),
            numbers.collect::<Vec<_>>().into_iter().zip(fns),
        );
        for (&i, &at) in now.iter().zip(&places) {
            let id = FnId(i as u32);
            match old.fns.get(&at) {
                Some(_) => revised.collected.push(id),
                None => revised.added.push((at, id)),
            }
        }
        let number = |m: &mut FnId| m.0 = now[m.0 as usize] as u32;
        for (mut imp, &id) in impls.into_iter().zip(&impl_numbers) {
            let constants = imp.consts.iter_mut().filter_map(|c| c.function.as_mut());
            let functions = imp.constants.iter_mut().flat_map(ConstantFns::iter_mut);
            let members = imp.methods.iter_mut().chain(constants).chain(functions);
            members.for_each(number);
            let at = (imp.file, imp.node);
            if id.0 as usize >= first {
                revised.added_impls.push((at, id));
                self.impls.push(imp);
            } else {
                revised.impls.push(id);
                self.impls[id.0 as usize] = imp;
            }
        }
        let stay: FastSet<_> = revised.impls.iter().copied().collect();
        for (&at, &id) in &old.impls {
            if !stay.contains(&id) {
                self.impls[id.0 as usize] = ImplSig::tombstone();
                revised.gone_impls.push((at, id));
            }
        }
        revised.gone_impls.sort_unstable_by_key(|(_, id)| id.0);
        for (id, adt) in adts {
            self.insert_adt(id, adt);
        }
        for (id, mut tr) in traits {
            let functions = tr.constants.iter_mut().flat_map(ConstantFns::iter_mut);
            tr.methods.iter_mut().chain(functions).for_each(number);
            self.traits.insert(id, tr);
        }
        self.values.extend(values);
        self.props.extend(props);
        self.interface_fns.extend(part.interface_fns);
        pending.fns = now;
        pending.impls = impl_numbers.iter().map(|id| id.0 as usize).collect();
        pending.order();
        pending
    }
}
