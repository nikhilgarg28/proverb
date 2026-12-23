//! What a live session keeps of type checking goes on to the next revision
//! before that one is checked: each declaration that is still there keeps
//! its number and what was found of it, and only the functions that differ,
//! or that read what differs, are left to check.
//!
//! This follows edits of function bodies anywhere, and functions and
//! imports of a file that came, went or were written differently. After any
//! other edit, every declaration is collected again.

use crate::identity::{Identities, Identity};
use crate::items::{FunctionChanges, Sigs};
use crate::keys::Key;
use crate::replay::{Declarations, Export, ResidentBodies, Revisions};
use crate::ty::FastMap;
use crate::typed_out::Unsupported;
use crate::{FnId, Job, Snapshot};
use proverb_layered::Pages;
use proverb_resolve::{BodyRevision, Displacement, FileId, Resolved};
use proverb_syntax::{Kind, hash::FastSet};
use std::sync::Arc;

/// The functions of a revision that its snapshot does not tell of yet.
pub(crate) struct Unchecked {
    /// those with other text, and new ones
    pub written: Vec<usize>,
    /// Those that read something that is another now, if only its place.
    /// What the check of one read may still say the same.
    pub readers: Vec<Reader>,
    /// The functions that are gone, with the calls that they made.
    pub gone: Vec<Gone>,
    /// What those functions were filed under.
    pub gone_keys: Vec<Identity>,
}

type Gone = ((FileId, u32), Vec<(u32, FnId)>);

/// A function that read a declaration, and whether only its export did.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Reader {
    pub function: usize,
    pub export: bool,
}

/// The functions that read each client declaration.
#[derive(Default)]
pub(crate) struct Readers(FastMap<Key, Vec<Reader>>);

impl Readers {
    pub fn new(identities: &Identities, exports: &Pages<Option<Arc<Export>>>) -> Self {
        let mut readers = Self::default();
        for (i, export) in exports.iter().enumerate() {
            if let Some(export) = export {
                readers.add(identities, i, export);
            }
        }
        readers
    }

    /// What a function reads that an edit can change. The standard library
    /// is fixed, and implementations and types are collected again.
    fn reads<'a>(
        identities: &'a Identities,
        function: usize,
        export: &'a Export,
    ) -> impl Iterator<Item = (Key, Reader)> + 'a {
        let edited = |key: &Key| match key {
            Key::Whole => true,
            Key::Fn(id) | Key::Item(id) | Key::Body(id) => !identities.in_library(id),
            Key::File(id) => !identities.library_file(id),
            _ => false,
        };
        let (check, export) = (export.entry.keys.iter(), export.reads.iter());
        (check.map(|key| (key, false)))
            .chain(export.map(|key| (key, true)))
            .filter(move |(key, _)| edited(key))
            .map(move |(&key, export)| (key, Reader { function, export }))
    }

    pub fn add(&mut self, identities: &Identities, function: usize, export: &Export) {
        for (key, reader) in Self::reads(identities, function, export) {
            self.0.entry(key).or_default().push(reader);
        }
    }

    pub fn remove(&mut self, identities: &Identities, function: usize, export: &Export) {
        for (key, reader) in Self::reads(identities, function, export) {
            if let Some(readers) = self.0.get_mut(&key)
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

impl ResidentBodies {
    /// Take what this keeps on to the next revision, as far as that can be
    /// told without checking any function. Drops the tables that cannot
    /// follow; what each function's check read is still there then.
    pub fn advance(&mut self, resolved: &Resolved) {
        self.unchecked = None;
        let Some(source) = resolved.body_revision() else {
            return;
        };
        let (Some(saved), Some(base)) = (&self.declarations, &self.snapshot) else {
            return;
        };
        if !saved.sigs.diags.is_empty() {
            return;
        }
        let bodies = source.changes_since(&base.source).is_some();
        if bodies && source.displacement(&saved.epoch).is_none()
            || !bodies && source.declarations_since(&base.source).is_none()
        {
            return;
        }
        let (saved, base) = (self.declarations.take(), self.snapshot.take());
        let (Some(mut saved), Some(mut base)) = (saved, base) else {
            return;
        };
        self.namespace = None;
        let done = if bodies {
            let movement = source.movement().expect("a body revision that moved");
            self.move_positions(&mut saved, movement, resolved)
        } else {
            self.follow(&mut saved, &mut base, source, resolved)
        };
        if done.is_some() {
            saved.epoch = resolved
                .declaration_epoch()
                .expect("a live revision")
                .clone();
            self.declarations = Some(saved);
            self.snapshot = Some(base);
        } else {
            self.unchecked = None;
        }
    }

    /// The declarations are the same, and only stand somewhere else.
    fn move_positions(
        &mut self,
        saved: &mut Declarations,
        movement: &Displacement,
        resolved: &Resolved,
    ) -> Option<()> {
        let sigs = Arc::get_mut(&mut saved.sigs)?;
        sigs.project_positions(movement, &saved.positions, resolved)?;
        self.forget_positions(Arc::make_mut(&mut saved.revisions), movement.files());
        Some(())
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
        source: &BodyRevision,
        resolved: &Resolved,
    ) -> Option<()> {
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
            let whole = node(at).declarations().next().is_some()
                || revisions.body_declares(at)
                || !base.positions.contains_key(&at);
            if whole {
                return None;
            }
        }
        let kind = |&(file, node): &(FileId, u32)| Some(revisions.units.root_at(file, node)?.1);
        let mut imports = Vec::new();
        let mut gone = Vec::new();
        for at in &edit.removed {
            match kind(at)? {
                Kind::FnItem => gone.push(*at),
                Kind::UseItem => imports.push(at.0),
                _ => return None,
            }
        }
        let mut changed = Vec::new();
        for at in &edit.changed {
            match kind(at)? {
                Kind::FnItem => changed.push(*at),
                Kind::UseItem => imports.push(at.0),
                _ => return None,
            }
        }
        let mut added = Vec::new();
        for &at in &edit.added {
            match node(at).kind() {
                Kind::FnItem => added.push(at),
                Kind::UseItem => imports.push(at.0),
                _ => return None,
            }
        }
        let has_body = |at: &(FileId, u32)| {
            let block = node(*at).child(Kind::Block);
            block.is_some_and(|block| !crate::check::elided(block))
        };
        if !changed.iter().chain(&added).all(has_body)
            || (edit.bodies.iter().chain(&changed).chain(&gone)).any(|at| base.read.contains(at))
        {
            return None;
        }

        let mut identities = std::mem::take(&mut revisions.identities);
        let ids = Arc::make_mut(&mut identities);
        let mut dropped = Vec::new();
        for change in ids.revise(world, &files) {
            match change.before {
                Some((identity, item)) if change.now.is_none() && gone.contains(&change.at) => {
                    let function = *sigs.fn_of_item.get(&item?)?;
                    dropped.push((change.at, identity, function, item?));
                }
                None if added.contains(&change.at) => {}
                _ => return None,
            }
        }
        if dropped.len() != gone.len() {
            return None;
        }
        let written: FastSet<_> = edit.changed.iter().copied().collect();
        let dependents = revisions.revise(resolved, identities.clone(), &files, &written)?;
        if !(imports.iter()).all(|&file| {
            let module = world.file(file).module;
            revisions.same_module_traits(resolved, module)
        }) {
            return None;
        }
        for &unit in &dependents {
            let root = (revisions.units.file[unit], revisions.units.root[unit]);
            match revisions.units.kind(unit)? {
                Kind::FnItem if has_body(&root) => {}
                Kind::UseItem => {}
                _ => return None,
            }
        }

        let function = |sigs: &Sigs, at: (FileId, u32)| {
            Some((*sigs.fn_of_item.get(&identities.item_at(at.0, at.1)?)?, at))
        };
        let changes = FunctionChanges {
            movement: source.movement(),
            files: &files,
            gone: (dropped.iter())
                .map(|&(_, _, function, item)| (function, item))
                .collect(),
            changed: (changed.iter())
                .map(|&at| function(sigs, at))
                .collect::<Option<_>>()?,
            added,
        };
        let numbers = sigs.revise_functions(
            &changes,
            Arc::make_mut(&mut saved.positions),
            identities.clone(),
            resolved,
        )?;
        let touched = files.iter().copied();
        let moved = changes.movement.iter().flat_map(|m| m.files());
        self.forget_positions(revisions, touched.chain(moved));

        // Whose checks and exports the edit can reach.
        let index = self.readers.get_mut().expect("no check panicked");
        let index = index.get_or_insert_with(|| Readers::new(&identities, &self.exports));
        let mut keys = vec![Key::Whole];
        keys.extend(files.iter().map(|&file| Key::File(identities.file(file))));
        let units = dependents
            .iter()
            .filter_map(|&unit| revisions.units.identity[unit]);
        for id in units.chain(dropped.iter().map(|(_, id, _, _)| *id)) {
            keys.extend([Key::Fn(id), Key::Item(id)]);
        }
        let readers: FastSet<Reader> = (keys.iter())
            .flat_map(|key| index.of(*key).iter().copied())
            .collect();

        // The tables by number, with nothing yet of the new functions.
        let gone_keys = dropped.iter().map(|(_, id, _, _)| *id).collect();
        let mut gone_calls = Vec::new();
        for (at, _, function, _) in dropped {
            let i = function.0 as usize;
            if let Some(export) = self.exports[i].take() {
                index.remove(&identities, i, &export);
                self.bytes -= export.entry.wire.bytes.len();
            }
            self.entries[i] = None;
            base.remove(at, i, sigs)?;
            gone_calls.push((at, std::mem::take(&mut base.calls[i])));
        }
        for (&id, &at) in numbers.iter().zip(&changes.added) {
            assert_eq!(self.entries.len(), id.0 as usize);
            self.entries.push(None);
            self.exports.push(None);
            base.add(at, id);
        }
        let locations = &mut base.incremental.locations;
        match Arc::get_mut(locations) {
            Some(places) => places.revise(
                &gone,
                numbers.iter().copied().zip(changes.added.iter().copied()),
            ),
            None => *locations = Default::default(),
        }

        let bodies = edit.bodies.iter().map(|at| base.function(at));
        let mut written = bodies.collect::<Option<Vec<_>>>()?;
        written.extend(changes.changed.iter().map(|(id, _)| id.0 as usize));
        written.extend(numbers.iter().map(|id| id.0 as usize));
        let known: FastSet<usize> = written.iter().copied().collect();
        let mut readers: Vec<_> = (readers.into_iter())
            .filter(|reader| {
                !known.contains(&reader.function) && self.exports[reader.function].is_some()
            })
            .collect();
        readers.sort_unstable_by_key(|reader| (reader.function, !reader.export));
        readers.dedup_by_key(|reader| reader.function);
        self.unchecked = Some(Unchecked {
            written,
            readers,
            gone: gone_calls,
            gone_keys,
        });
        base.incremental.revisions = saved.revisions.clone();
        Some(())
    }
}

impl Snapshot {
    /// The number of a function that can be checked on its own.
    fn function(&self, at: &(FileId, u32)) -> Option<usize> {
        match self.jobs[*self.positions.get(at)?] {
            Job::Function(i) => Some(i),
            _ => None,
        }
    }

    /// Take away the export of a function that is gone. The last one has
    /// its place then.
    fn remove(&mut self, at: (FileId, u32), function: usize, sigs: &Sigs) -> Option<()> {
        let positions = Arc::make_mut(&mut self.positions);
        let index = positions.remove(&at)?;
        let jobs = Arc::make_mut(&mut self.jobs);
        jobs.swap_remove(index);
        let _ = self.trees.swap_remove(index);
        self.reports.jobs.remove(&index);
        if let Some(Job::Function(moved)) = jobs.get(index) {
            let f = sigs.fns.original(*moved)?;
            positions.insert((f.file, f.node), index);
            if let Some(found) = self.reports.jobs.remove(&jobs.len()) {
                self.reports.jobs.insert(index, found);
            }
        }
        self.revisions[function] = None;
        self.incremental.body_keys[function] = None;
        self.incremental.contents[function] = None;
        self.functions -= 1;
        Some(())
    }

    fn add(&mut self, at: (FileId, u32), id: FnId) {
        let index = self.jobs.len();
        Arc::make_mut(&mut self.positions).insert(at, index);
        Arc::make_mut(&mut self.jobs).push(Job::Function(id.0 as usize));
        let unchecked = Unsupported::new(at.1, "a function that was not checked yet");
        self.trees.push((at.0.0, Err(unchecked)));
        self.calls.push(Vec::new());
        self.revisions.push(None);
        self.incremental.body_keys.push(None);
        self.incremental.contents.push(None);
        self.functions += 1;
    }
}
