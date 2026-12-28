//! What a live session keeps of type checking goes on to the next revision
//! before that one is checked: each declaration that is still there keeps
//! its number and what was found of it, and only the declarations that
//! differ, or that read what differs, are left to check.
//!
//! This follows edits of function bodies anywhere, and declarations at the
//! roots of files, and their members, that came, went or were written
//! differently. What it does not follow, such as a foreign declaration, is
//! left to a whole check, which collects every declaration again.

use crate::exposure::Use;
use crate::identity::{Identities, Identity};
use crate::keys::Key;
use crate::record::Dep;
use crate::replay::{Declarations, Export, Place, ResidentBodies, Revisions};
use crate::revise::{Changes, Declared, IsGenerated};
use crate::ty::FastMap;
use crate::typed_out::{Header, Unsupported};
use crate::{FnId, Job, Snapshot};
use proverb_layered::Pages;
use proverb_resolve::{BodyRevision, Displacement, FileId, ItemId, Resolved};
use proverb_syntax::{Kind, hash::FastSet};
use std::sync::Arc;

/// What the revision at hand has and no complete check has seen yet. It
/// grows with each revision that has an error.
#[derive(Clone, Default)]
pub(crate) struct Unchecked {
    /// The functions with other text, all new declarations, and those that
    /// had an error.
    pub written: Vec<Job>,
    /// Those that read something that is another now, if only its place.
    /// What the check of one read may still say the same.
    pub readers: Vec<Reader>,
    /// Those of them for which it is more than implementations of generated
    /// types that came or went.
    pub reached: FastSet<Job>,
    /// The functions that are gone, with the calls that they made.
    pub gone: Vec<Gone>,
    /// What everything that is gone was filed under.
    pub gone_keys: Vec<Identity>,
    /// Whether anything but function bodies is another now.
    pub declared: bool,
    /// Whether anything that stayed stands somewhere else.
    pub moved: bool,
}

type Gone = ((FileId, u32), Vec<(u32, FnId)>);

/// A declaration that read another one, and whether the check of a function
/// body did, so that comparing what it read tells if that still holds.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Reader {
    pub job: Job,
    pub checked: bool,
}

/// The declarations that read each client declaration, and each set of
/// implementations.
#[derive(Default)]
pub(crate) struct Readers(FastMap<Key, Vec<Reader>>);

impl Readers {
    fn new(
        identities: &Identities,
        exports: &Pages<Option<Arc<Export>>>,
        snapshot: &Snapshot,
    ) -> Self {
        let mut readers = Self::default();
        for (i, export) in exports.iter().enumerate() {
            if let Some(export) = export {
                readers.add(identities, Job::Function(i), export.read());
            }
        }
        for (job, reads) in snapshot.jobs.iter().zip(snapshot.reads.iter()) {
            if let Some(reads) = reads {
                readers.add(identities, *job, header_reads(reads));
            }
        }
        readers
    }

    /// Whether an edit can change what a key names. The standard library is
    /// fixed, but for the implementations of its traits.
    fn edited(identities: &Identities, key: &Key) -> bool {
        match key {
            Key::Whole | Key::ImplsOf(_) | Key::ImplsOfTrait(_) => true,
            Key::Fn(id) | Key::Item(id) | Key::Impl(id) | Key::Body(id) => {
                !identities.in_library(id)
            }
            Key::File(id) => !identities.library_file(id),
            // Where one of these differs, everything is checked again.
            Key::Std | Key::Derived(_) | Key::Imports(_) => false,
        }
    }

    pub fn add<'a>(
        &mut self,
        identities: &Identities,
        job: Job,
        reads: impl Iterator<Item = (&'a Key, bool)>,
    ) {
        for (key, checked) in reads.filter(|(key, _)| Self::edited(identities, key)) {
            let readers = self.0.entry(*key).or_default();
            readers.push(Reader { job, checked });
        }
    }

    pub fn remove<'a>(
        &mut self,
        identities: &Identities,
        job: Job,
        reads: impl Iterator<Item = (&'a Key, bool)>,
    ) {
        for (key, checked) in reads.filter(|(key, _)| Self::edited(identities, key)) {
            let reader = Reader { job, checked };
            if let Some(readers) = self.0.get_mut(key)
                && let Some(i) = readers.iter().position(|r| *r == reader)
            {
                readers.swap_remove(i);
            }
        }
    }

    fn of(&self, key: Key) -> &[Reader] {
        self.0.get(&key).map_or(&[], |readers| readers)
    }
}

/// What a declaration other than a checked body read.
pub(crate) fn header_reads(reads: &[Key]) -> impl Iterator<Item = (&Key, bool)> {
    reads.iter().map(|key| (key, false))
}

impl ResidentBodies {
    /// Take what this keeps on to the next revision, as far as that can be
    /// told without checking any function. Drops the tables that cannot
    /// follow; what each function's check read is still there then.
    pub fn advance(&mut self, resolved: &Resolved, is_generated: IsGenerated) {
        let source = resolved.body_revision();
        let current = |base: &Snapshot| source.is_some_and(|source| source.same(&base.source));
        if self.snapshot.as_ref().is_some_and(current) {
            self.unchecked.get_or_insert_default();
            return;
        }
        let pending = self.unchecked.take().unwrap_or_default();
        let (Some(source), Some(epoch)) = (source, resolved.declaration_epoch()) else {
            return;
        };
        let (Some(saved), Some(base)) = (&self.declarations, &self.snapshot) else {
            return;
        };
        if !saved.sigs.diags.is_empty() {
            return;
        }
        let bodies = source.changes_since(&base.source);
        let stays = bodies.is_some() && epoch.same(&saved.epoch);
        if bodies.is_some() && !stays && source.displacement(&saved.epoch).is_none()
            || bodies.is_none() && source.declarations_since(&base.source).is_none()
        {
            return;
        }
        let (saved, base) = (self.declarations.take(), self.snapshot.take());
        let (Some(mut saved), Some(mut base)) = (saved, base) else {
            return;
        };
        let next = match bodies {
            Some(bodies) => {
                let movement = source.movement().filter(|_| !stays);
                self.enter(&mut saved, &mut base, pending, bodies, movement, resolved)
            }
            None => {
                let (saved, base) = (&mut saved, &mut base);
                self.follow(saved, base, pending, source, resolved, is_generated)
            }
        };
        if next.is_none() {
            self.namespace = None;
            return;
        }
        if !stays {
            self.namespace = None;
        }
        saved.epoch = epoch.clone();
        base.source = source.clone();
        self.unchecked = next;
        self.declarations = Some(saved);
        self.snapshot = Some(base);
    }

    /// The declarations are the same, and at most stand somewhere else.
    fn enter(
        &mut self,
        saved: &mut Declarations,
        base: &mut Snapshot,
        mut unchecked: Unchecked,
        bodies: &[(FileId, u32)],
        movement: Option<&Displacement>,
        resolved: &Resolved,
    ) -> Option<Unchecked> {
        if let Some(movement) = movement {
            let sigs = Arc::get_mut(&mut saved.sigs)?;
            sigs.project_positions(movement, &saved.positions, resolved)?;
            self.forget_positions(Arc::make_mut(&mut saved.revisions), movement.files());
        }
        for at in bodies {
            let index = *base.positions.get(at)?;
            unchecked.written.push(base.jobs[index]);
        }
        unchecked.written.sort_unstable();
        unchecked.written.dedup();
        base.displace(&mut unchecked, movement)?;
        Some(unchecked)
    }

    /// Units contain declaration identities and node ranges only. The
    /// portable shard hash also covers physical positions.
    fn forget_positions(&mut self, revisions: &mut Revisions, files: impl Iterator<Item = FileId>) {
        for file in files {
            revisions.forget_signatures(file);
            self.signatures.remove(&file);
        }
    }

    fn follow(
        &mut self,
        saved: &mut Declarations,
        base: &mut Snapshot,
        mut unchecked: Unchecked,
        source: &BodyRevision,
        resolved: &Resolved,
        is_generated: IsGenerated,
    ) -> Option<Unchecked> {
        // Until a placed caller carries the template's transitive reads,
        // replay declarations normally. Body-only edits still use enter.
        if !saved.sigs.macro_fns.is_empty() {
            return None;
        }
        let world = &resolved.world;
        let edit = source.declarations_since(&base.source)?;
        let sigs = Arc::get_mut(&mut saved.sigs)?;
        // One owner, so that the tables change in place.
        base.incremental.revisions = Arc::default();
        sigs.identities = Arc::default();
        let revisions = Arc::make_mut(&mut saved.revisions);

        let mut files: Vec<_> = (edit.files.iter().copied())
            .chain((edit.added.iter()).map(|at| at.0))
            .chain((edit.changed.iter()).map(|at| at.0))
            .collect();
        files.sort_unstable_by_key(|file| file.0);
        files.dedup();
        let fixed = |file: &FileId| revisions.is_std(*file) || world.spec_blocks.contains_key(file);
        if files.iter().any(fixed) {
            return None;
        }
        // A function that another one stands in, or that a declaration's
        // own check read, is left to a whole check.
        let node = |(file, node): (FileId, u32)| world.file(file).parsed.tree.node(node);
        for &at in &edit.bodies {
            if node(at).declarations().next().is_some() || revisions.body_declares(at) {
                return None;
            }
        }
        let read = |at: &(FileId, u32)| base.read.contains(at);
        let mut stood = edit.bodies.iter().chain(&edit.changed).chain(&edit.removed);
        if stood.any(read) {
            return None;
        }

        // The declarations at the roots of the files that hold these.
        let mut written = FastSet::default();
        let mut gone = Vec::new();
        let mut imports = Vec::new();
        for &at in edit.changed.iter().chain(&edit.removed) {
            let Place::Unit(unit) = revisions.place(at.0, at.1)? else {
                return None;
            };
            let unit = unit as usize;
            let root = (at.0, revisions.units.root[unit]);
            let kind = revisions.units.kind(unit)?;
            if kind == Kind::UseItem {
                imports.push(at.0);
            }
            if edit.changed.contains(&at) && node(root).kind() != kind {
                return None;
            }
            if at == root && edit.removed.contains(&at) {
                let item = revisions.identities.item_at(at.0, at.1);
                gone.push(Declared::new(root, kind, item));
            } else {
                written.insert(root);
            }
        }
        for &at in &edit.added {
            let mut root = node(at);
            while let Some(parent) = root.parent().filter(|parent| parent.index() != 0) {
                root = parent;
            }
            if root.kind() == Kind::UseItem {
                imports.push(at.0);
            }
            written.insert((at.0, root.index()));
        }
        let foreign = |d: &Declared| match d.item {
            Some(id) => {
                let data = sigs.adts.unrecorded().get(&id);
                data.is_some_and(|a| a.foreign)
                    || sigs.foreign_aliases.unrecorded().contains_key(&id)
            }
            None => false,
        };
        if !gone.iter().all(|d| followed(d.kind)) || gone.iter().any(foreign) {
            return None;
        }

        let mut identities = std::mem::take(&mut revisions.identities);
        let ids = Arc::make_mut(&mut identities);
        let mut filed = FastMap::default();
        let went: FastSet<_> = gone.iter().map(|d| (d.file, d.node)).collect();
        for change in ids.revise(world, &files) {
            // What came or went did so with a declaration at hand.
            let known = match (change.before, change.now) {
                (Some((identity, _)), None) => {
                    filed.insert(change.at, identity);
                    match revisions.place(change.at.0, change.at.1)? {
                        Place::Unit(unit) => {
                            let root = (change.at.0, revisions.units.root[unit as usize]);
                            went.contains(&root) || written.contains(&root)
                        }
                        _ => false,
                    }
                }
                (None, Some(_)) => true,
                _ => false,
            };
            if !known {
                return None;
            }
        }
        let before = revisions.units.len();
        let units = revisions.revise(resolved, identities.clone(), &files, &written)?;
        if !(imports.iter()).all(|&file| {
            let module = world.file(file).module;
            revisions.same_module_traits(resolved, module)
        }) {
            return None;
        }
        let mut collect = Vec::new();
        let mut known = Vec::new();
        for unit in units {
            let root = (revisions.units.file[unit], revisions.units.root[unit]);
            let kind = revisions.units.kind(unit)?;
            if kind == Kind::UseItem {
                continue;
            }
            let decl = node(root);
            if !followed(kind) || kind != Kind::FnItem && decl.child(Kind::Extern).is_some() {
                return None;
            }
            let declared = Declared::new(root, kind, identities.item_at(root.0, root.1));
            collect.push(declared);
            if unit < before {
                known.push(declared);
            }
        }
        if collect.iter().any(foreign) {
            return None;
        }

        let changes = Changes {
            movement: source.movement(),
            files: &files,
            collect,
            gone,
            is_generated,
        };
        let revised = sigs.revise(
            &changes,
            &known,
            Arc::make_mut(&mut saved.positions),
            identities.clone(),
            resolved,
        )?;
        let touched = files.iter().copied();
        let moved = changes.movement.iter().flat_map(|m| m.files());
        self.forget_positions(revisions, touched.chain(moved));

        // Whose checks and exports the edit can reach.
        let index = self.readers.get_mut().expect("no check panicked");
        let index = index.get_or_insert_with(|| Readers::new(&identities, &self.exports, base));
        let mut keys = vec![Key::Whole];
        keys.extend(files.iter().map(|&file| Key::File(identities.file(file))));
        let mut declared = |id: Identity| keys.extend([Key::Fn(id), Key::Item(id), Key::Impl(id)]);
        for d in &changes.collect {
            declared(identities.of(d.file, d.node)?);
        }
        for id in &revised.collected {
            let f = sigs.fns.original(id.0 as usize)?;
            declared(identities.of(f.file, f.node)?);
        }
        filed.values().for_each(|id| declared(*id));
        let key = |id| identities.item(world, id);
        let add = |keys: &mut Vec<Key>, sets: &[Dep]| {
            for set in sets {
                // One of a type or a trait that is gone has no reader left.
                match *set {
                    Dep::ImplsOf(id) if world.items.get(id.0 as usize).is_some() => {
                        keys.push(Key::ImplsOf(key(id)?));
                    }
                    Dep::ImplsOfTrait(id) if world.items.get(id.0 as usize).is_some() => {
                        keys.push(Key::ImplsOfTrait(key(id)?));
                    }
                    _ => {}
                }
            }
            keys.sort_unstable();
            keys.dedup();
            Some(())
        };
        add(&mut keys, &revised.sets)?;
        let mut readers = FastSet::default();
        readers.extend(keys.iter().flat_map(|key| index.of(*key)));
        unchecked
            .reached
            .extend(readers.iter().map(|reader: &Reader| reader.job));
        keys.clear();
        add(&mut keys, &revised.generated)?;
        readers.extend(keys.iter().flat_map(|key| index.of(*key)));

        // The tables by number, with nothing yet of the new declarations.
        unchecked.declared = true;
        for &(at, id) in &revised.gone {
            let i = id.0 as usize;
            if let Some(export) = self.exports[i].take() {
                index.remove(&identities, Job::Function(i), export.read());
                self.bytes -= export.entry.wire.bytes.len();
            }
            self.entries[i] = None;
            base.remove(at, index, &identities)?;
            base.expose(id, Vec::new());
            unchecked
                .gone
                .push((at, std::mem::take(&mut base.calls[i])));
            unchecked.gone_keys.push(*filed.get(&at)?);
        }
        let mut left = FastSet::default();
        for d in changes.gone.iter().filter(|d| d.kind != Kind::FnItem) {
            let at = (d.file, d.node);
            if let Some(&job) = base.positions.get(&at) {
                left.insert(base.jobs[job]);
                base.remove(at, index, &identities)?;
                unchecked.gone_keys.push(*filed.get(&at)?);
            }
        }
        for &(at, id) in &revised.added {
            assert_eq!(self.entries.len(), id.0 as usize);
            self.entries.push(None);
            self.exports.push(None);
            base.calls.push(Vec::new());
            base.revisions.push(None);
            base.incremental.body_keys.push(None);
            base.incremental.contents.push(None);
            let job = Job::Function(id.0 as usize);
            base.add(at, job);
            unchecked.written.push(job);
        }
        for d in &changes.collect {
            let at = (d.file, d.node);
            let header = match (d.kind, d.item) {
                (Kind::ImplItem, _) => (revised.added_impls.iter())
                    .find(|(added, _)| *added == at)
                    .map(|(_, id)| Header::Impl(id.0 as usize)),
                (_, Some(id)) => Header::item(resolved, sigs, id),
                _ => None,
            };
            if let Some(header) = header
                && !base.positions.contains_key(&at)
            {
                base.add(at, Job::Header(header));
                unchecked.written.push(Job::Header(header));
            }
        }
        let locations = &mut base.incremental.locations;
        match Arc::get_mut(locations) {
            Some(places) => places.revise(&revised),
            None => *locations = Default::default(),
        }

        for at in edit.bodies.iter().chain(&edit.changed) {
            if node(*at).kind() == Kind::FnItem {
                unchecked.written.push(base.jobs[*base.positions.get(at)?]);
            }
        }
        // What a declaration without a body says is its own header.
        for id in &revised.collected {
            let i = id.0 as usize;
            if self.exports[i].is_none() {
                unchecked.written.push(Job::Function(i));
            }
        }
        for d in changes.collect.iter().filter(|d| d.kind != Kind::FnItem) {
            if let Some(&index) = base.positions.get(&(d.file, d.node)) {
                unchecked.written.push(base.jobs[index]);
            }
        }
        // What an earlier revision left can be gone by now.
        let lives = |job: &Job| match job {
            Job::Function(i) => sigs.fns.lives(*i),
            Job::Header(_) | Job::Associated(..) | Job::Types(_) | Job::ImplHeader(_) => {
                !left.contains(job)
            }
        };
        unchecked.written.retain(lives);
        unchecked.written.sort_unstable();
        unchecked.written.dedup();
        let known: FastSet<Job> = unchecked.written.iter().copied().collect();
        let to_check = &mut unchecked.readers;
        to_check.extend(readers);
        to_check.retain(|reader| !known.contains(&reader.job) && lives(&reader.job));
        to_check.sort_unstable_by_key(|reader| (reader.job, reader.checked));
        to_check.dedup_by_key(|reader| reader.job);
        base.displace(&mut unchecked, source.movement())?;
        base.incremental.revisions = saved.revisions.clone();
        Some(unchecked)
    }
}

/// The declarations at the root of a file whose edits a session follows.
fn followed(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::FnItem
            | Kind::UseItem
            | Kind::StructItem
            | Kind::EnumItem
            | Kind::UnionItem
            | Kind::TraitItem
            | Kind::ImplItem
            | Kind::TypeItem
            | Kind::ConstItem
            | Kind::StaticItem
            | Kind::PropItem
            | Kind::PermItem
    )
}

impl Declared {
    fn new((file, node): (FileId, u32), kind: Kind, item: Option<ItemId>) -> Self {
        Self {
            file,
            node,
            kind,
            item,
        }
    }
}

impl Snapshot {
    /// Keep what a function has to do with the rule on openings.
    pub fn expose(&mut self, id: FnId, uses: Vec<Use>) {
        if !self.exposures.is(id, &uses) {
            Arc::make_mut(&mut self.exposures).record(id, uses);
        }
    }

    /// Bring the reports in line with a new layout. The declarations that
    /// are left to check report again.
    fn displace(&mut self, unchecked: &mut Unchecked, by: Option<&Displacement>) -> Option<()> {
        let Some(by) = by else {
            return Some(());
        };
        unchecked.moved = true;
        if self.reports.jobs.is_empty() {
            return Some(());
        }
        let written: FastSet<Job> = unchecked.written.iter().copied().collect();
        let jobs = &self.jobs;
        let reports = &mut self.reports;
        reports
            .jobs
            .retain(|index, _| !written.contains(&jobs[*index]));
        reports.project(by)
    }

    /// Take away the export of a declaration that is gone. The last one has
    /// its place then.
    fn remove(
        &mut self,
        at: (FileId, u32),
        readers: &mut Readers,
        identities: &Identities,
    ) -> Option<()> {
        let positions = Arc::make_mut(&mut self.positions);
        let index = positions.remove(&at)?;
        let job = Arc::make_mut(&mut self.jobs).swap_remove(index);
        let sites = Arc::make_mut(&mut self.sites);
        sites.swap_remove(index);
        let _ = self.trees.swap_remove(index);
        if let Some(reads) = self.reads.swap_remove(index) {
            readers.remove(identities, job, header_reads(&reads));
        }
        self.reports.jobs.remove(&index);
        if let Some(moved) = sites.get(index) {
            positions.insert(*moved, index);
            if let Some(found) = self.reports.jobs.remove(&sites.len()) {
                self.reports.jobs.insert(index, found);
            }
        }
        if let Job::Function(i) = job {
            self.revisions[i] = None;
            self.incremental.body_keys[i] = None;
            self.incremental.contents[i] = None;
            self.functions -= 1;
        }
        Some(())
    }

    fn add(&mut self, at: (FileId, u32), job: Job) {
        let index = self.jobs.len();
        Arc::make_mut(&mut self.positions).insert(at, index);
        Arc::make_mut(&mut self.jobs).push(job);
        Arc::make_mut(&mut self.sites).push(at);
        let unchecked = Unsupported::new(at.1, "a declaration that was not checked yet");
        self.trees.push((at.0.0, Err(unchecked)));
        self.reads.push(None);
        self.functions += usize::from(matches!(job, Job::Function(_)));
    }
}
