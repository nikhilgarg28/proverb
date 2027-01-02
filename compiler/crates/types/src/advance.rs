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
use crate::replay::{Declarations, Export, Place, ResidentBodies, Revisions, SourceCache};
use crate::revise::{Changes, Declared, IsGenerated, Revised};
use crate::ty::FastMap;
use crate::typed_out::{Header, Unsupported};
use crate::{FnId, Job, Snapshot, TypesPrefix};
use proverb_layered::Pages;
use proverb_resolve::organization::BlockKind;
use proverb_resolve::{Declarations as Edit, Displacement, FileId, ItemId, Resolved, World};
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
/// implementations. They are in parts by the hash of what is read, so that
/// they can be found side by side.
pub(crate) struct Readers([FastMap<Key, Vec<Reader>>; Readers::PARTS]);

impl Readers {
    const PARTS: usize = 16;

    fn part(key: &Key) -> usize {
        let of = match key {
            Key::Fn(id) | Key::Item(id) | Key::Impl(id) | Key::Body(id) => id[0],
            Key::ImplsOf(id) | Key::ImplsOfTrait(id) => id[0],
            Key::File(id) | Key::Imports(id) => id[0],
            Key::Whole | Key::Std | Key::Derived(_) => 0,
            Key::Blanket(k) => *k as u8,
        };
        usize::from(of) % Self::PARTS
    }

    fn new(
        identities: &Identities,
        exports: &Pages<Option<Arc<Export>>>,
        snapshot: &Snapshot,
        threads: usize,
    ) -> Self {
        const MANY: usize = 512;
        type Found<'a> = [Vec<(&'a Key, Reader)>; Readers::PARTS];
        let functions = exports.len().div_ceil(MANY);
        let chunks = functions + snapshot.jobs.len().div_ceil(MANY);
        let found = proverb_resolve::in_parallel(chunks, threads, |chunk| {
            let mut found: Found<'_> = Default::default();
            let mut add = |job, key, checked| {
                if Self::edited(identities, key) {
                    found[Self::part(key)].push((key, Reader { job, checked }));
                }
            };
            let rows = |chunk: usize, len: usize| chunk * MANY..len.min((chunk + 1) * MANY);
            if chunk < functions {
                for i in rows(chunk, exports.len()) {
                    for (key, checked) in exports[i].iter().flat_map(|export| export.read()) {
                        add(Job::Function(i), key, checked);
                    }
                }
            } else {
                for i in rows(chunk - functions, snapshot.jobs.len()) {
                    for (key, checked) in snapshot.reads[i].iter().flat_map(|r| header_reads(r)) {
                        add(snapshot.jobs[i], key, checked);
                    }
                }
            }
            found
        });
        let parts = proverb_resolve::in_parallel(Self::PARTS, threads, |part| {
            let mut readers: FastMap<Key, Vec<Reader>> = FastMap::default();
            for &(key, reader) in found.iter().flat_map(|found| &found[part]) {
                readers.entry(*key).or_default().push(reader);
            }
            readers
        });
        let mut parts = parts.into_iter();
        Self(std::array::from_fn(|_| parts.next().unwrap_or_default()))
    }

    /// Whether an edit can change what a key names. The standard library is
    /// fixed, but for the implementations of its traits.
    fn edited(identities: &Identities, key: &Key) -> bool {
        match key {
            Key::Whole | Key::ImplsOf(_) | Key::ImplsOfTrait(_) | Key::Blanket(_) => true,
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
            let readers = (self.0[Self::part(key)].entry(*key)).or_default();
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
            if let Some(readers) = self.0[Self::part(key)].get_mut(key)
                && let Some(i) = readers.iter().position(|r| *r == reader)
            {
                readers.swap_remove(i);
            }
        }
    }

    fn of(&self, key: Key) -> &[Reader] {
        let readers = self.0[Self::part(&key)].get(&key);
        readers.map_or(&[], |readers| readers)
    }
}

/// What a declaration other than a checked body read.
pub(crate) fn header_reads(reads: &[Key]) -> impl Iterator<Item = (&Key, bool)> {
    reads.iter().map(|key| (key, false))
}

/// What an edit made of the declarations, for the tables of what was
/// checked to follow.
struct Followed<'a> {
    edit: &'a Edit,
    changes: Changes<'a>,
    revised: Revised,
    /// What everything that is gone was filed under.
    filed: FastMap<(FileId, u32), Identity>,
}

/// A cache that also answers with what a session keeps, before a check of
/// the session has begun.
struct Beside<'a>(&'a dyn SourceCache, &'a ResidentBodies);

impl SourceCache for Beside<'_> {
    fn resident(&self) -> Option<&ResidentBodies> {
        Some(self.1)
    }
    fn read(
        &self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        at: [u8; 32],
    ) -> Option<Vec<u8>> {
        self.0.read(stage, archive, slot, at)
    }
    fn write(
        &self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        at: [u8; 32],
        bytes: Vec<u8>,
    ) {
        self.0.write(stage, archive, slot, at, bytes);
    }
}

impl ResidentBodies {
    /// Collect every signature of a revision that this could not be taken
    /// on to. No body is checked. None if the revision has an error.
    pub fn begin(
        &mut self,
        prefix: &TypesPrefix,
        resolved: &Resolved,
        threads: usize,
        target: proverb_target::Target,
        cache: Option<&dyn SourceCache>,
    ) -> Option<()> {
        let (source, epoch) = resolved.body_revision().zip(resolved.declaration_epoch())?;
        (self.snapshot, self.unchecked, self.namespace) = (None, None, None);
        self.declarations = None;
        let mut next = Self::default();
        let beside = cache.map(|cache| Beside(cache, self));
        let cache = (beside.as_ref()).map(|cache| (cache as &dyn SourceCache, false));
        let (std, kept) = (Some(prefix), Some(&mut next));
        let found = crate::Collected::of(resolved, threads, target, cache, std, kept);
        self.signatures = next.signatures;
        self.declarations = Some(found.keep(prefix, resolved, source, epoch)?);
        Some(())
    }

    /// Find now who reads each declaration. The first edit that changes one
    /// would do it otherwise.
    pub fn prepare(&mut self, threads: usize) {
        let (Some(saved), Some(base)) = (&self.declarations, &self.snapshot) else {
            return;
        };
        let identities = &saved.revisions.identities;
        let index = self.readers.get_mut().expect("no check panicked");
        index.get_or_insert_with(|| Readers::new(identities, &self.exports, base, threads));
    }

    /// Take what this keeps on to the next revision, as far as that can be
    /// told without checking any function. Drops the tables that cannot
    /// follow; what each function's check read is still there then.
    pub fn advance(&mut self, resolved: &Resolved, threads: usize, is_generated: IsGenerated) {
        let Some(source) = resolved.body_revision() else {
            self.unchecked = None;
            return;
        };
        if (self.snapshot.as_ref()).is_some_and(|base| source.same(&base.source)) {
            self.unchecked.get_or_insert_default();
            return;
        }
        let pending = self.unchecked.take().unwrap_or_default();
        let Some(epoch) = resolved.declaration_epoch() else {
            return;
        };
        let Some(saved) = &self.declarations else {
            return;
        };
        if source.same(&saved.source) || !saved.sigs.diags.is_empty() {
            return;
        }
        let bodies = source.changes_since(&saved.source);
        let edit = source.declarations_since(&saved.source);
        let stays = bodies.is_some() && epoch.same(&saved.epoch);
        if bodies.is_some() && !stays && source.displacement(&saved.epoch).is_none()
            || bodies.is_none() && edit.is_none()
        {
            return;
        }
        let Some(mut saved) = self.declarations.take() else {
            return;
        };
        let known = |base: &Snapshot| base.source.same(&saved.source);
        let mut base = self.snapshot.take().filter(known);
        if !stays {
            self.namespace = None;
        }
        // One owner, so that the tables change in place.
        if let Some(base) = base.as_mut().filter(|_| edit.is_some()) {
            base.incremental.revisions = Arc::default();
        }
        let movement = source.movement();
        let mut next = match (bodies, edit) {
            (Some(bodies), _) => {
                let movement = movement.filter(|_| !stays);
                if self.enter(&mut saved, movement, resolved).is_none() {
                    return;
                }
                base.as_mut()
                    .and_then(|base| base.enter(pending, bodies, movement))
            }
            (None, Some(edit)) => {
                let edit = (edit, movement);
                let followed = self.follow(&mut saved, edit, resolved, threads, is_generated);
                let Some(followed) = followed else {
                    return;
                };
                base.as_mut().and_then(|base| {
                    self.reach(&saved, base, pending, &followed, resolved, threads)
                })
            }
            (None, None) => return,
        };
        // A declaration edit can introduce the very first opaque result.
        // Its provider must be discovered before the new callers are exported.
        if edit.is_some() || !saved.sigs.hidden.is_empty() || !saved.sigs.hidden_reads.is_empty() {
            let (Some(base), Some(next)) = (base.as_ref(), next.as_mut()) else {
                return;
            };
            if self
                .update_hidden(&mut saved, base, next, resolved, threads)
                .is_none()
            {
                return;
            }
        }
        saved.epoch = epoch.clone();
        saved.source = source.clone();
        self.declarations = Some(saved);
        match (base, next) {
            (Some(mut base), Some(next)) => {
                base.source = source.clone();
                self.snapshot = Some(base);
                self.unchecked = Some(next);
            }
            _ => self.namespace = None,
        }
    }

    /// A change of representation is a body edit even when the public
    /// signature is unchanged. Exports record transitive reads of the
    /// defining body, including through another opaque result.
    fn update_hidden(
        &mut self,
        saved: &mut Declarations,
        base: &Snapshot,
        next: &mut Unchecked,
        resolved: &Resolved,
        threads: usize,
    ) -> Option<()> {
        let sigs = &saved.sigs;
        let mut refresh = Vec::new();
        let mut extra = FastSet::default();
        for job in next
            .written
            .iter()
            .chain(next.readers.iter().map(|r| &r.job))
        {
            let Job::Function(i) = *job else { continue };
            let f = &sigs.fns[i];
            let id = FnId(i as u32);
            if f.opaques.is_empty() && !sigs.hidden_reads.contains_key(&id) {
                continue;
            }
            refresh.push(id);
            if base.read.contains(&(f.file, f.node)) {
                let identities = &saved.revisions.identities;
                let key = Key::Body(identities.of(f.file, f.node)?);
                let index = self
                    .readers
                    .get_mut()
                    .expect("no check panicked")
                    .get_or_insert_with(|| Readers::new(identities, &self.exports, base, threads));
                extra.extend(index.of(key).iter().map(|r| r.job));
            }
        }
        if refresh.is_empty() && next.gone.is_empty() {
            return Some(());
        }
        let sigs = Arc::get_mut(&mut saved.sigs)?;
        if !next.gone.is_empty() {
            sigs.hidden_reads
                .retain(|id, _| sigs.fns.lives(id.0 as usize));
            sigs.hidden.retain(|id, _| sigs.fns.lives(id.0 as usize));
        }
        for &job in &extra {
            if let Job::Function(i) = job
                && !sigs.fns[i].opaques.is_empty()
            {
                refresh.push(FnId(i as u32));
            }
        }
        if !extra.is_empty() {
            next.reached.extend(extra.iter().copied());
            next.written.extend(extra);
            next.written.sort_unstable();
            next.written.dedup();
            next.readers
                .retain(|r| next.written.binary_search(&r.job).is_err());
        }
        refresh.sort_unstable_by_key(|id| id.0);
        refresh.dedup();
        refresh.retain(|id| {
            if sigs.fns[id.0 as usize].opaques.is_empty() {
                sigs.hidden.remove(id);
                sigs.hidden_reads.remove(id);
                false
            } else {
                true
            }
        });
        let _ = crate::refresh_hidden(resolved, sigs, threads, &refresh, false);
        // A cycle needs the ordinary reduction's diagnostic.
        refresh
            .iter()
            .all(|id| sigs.hidden.contains_key(id))
            .then_some(())
    }

    /// The declarations are the same, and at most stand somewhere else.
    fn enter(
        &mut self,
        saved: &mut Declarations,
        movement: Option<&Displacement>,
        resolved: &Resolved,
    ) -> Option<()> {
        if let Some(movement) = movement {
            let sigs = Arc::get_mut(&mut saved.sigs)?;
            sigs.project_positions(movement, &saved.positions, resolved)?;
            self.forget_positions(Arc::make_mut(&mut saved.revisions), movement.files());
        }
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

    /// Collect again what an edit to declarations changed.
    fn follow<'a>(
        &mut self,
        saved: &mut Declarations,
        (edit, movement): (&'a Edit, Option<&'a Displacement>),
        resolved: &Resolved,
        threads: usize,
        is_generated: IsGenerated,
    ) -> Option<Followed<'a>> {
        let world = &resolved.world;
        let sigs = Arc::get_mut(&mut saved.sigs)?;
        sigs.identities = Arc::default();
        let revisions = Arc::make_mut(&mut saved.revisions);
        let mut files: Vec<_> = (edit.files.iter().copied())
            .chain((edit.added.iter()).map(|at| at.0))
            .chain((edit.changed.iter()).map(|at| at.0))
            .collect();
        files.sort_unstable_by_key(|file| file.0);
        files.dedup();
        if files.iter().any(|file| revisions.is_std(*file)) {
            return None;
        }
        // A function that another one stands in is left to a whole check.
        let node = |(file, node): (FileId, u32)| world.file(file).parsed.tree.node(node);
        for &at in &edit.bodies {
            if node(at).declarations().next().is_some() || revisions.body_declares(at) {
                return None;
            }
        }

        // The declarations at the roots of the files that hold these.
        let mut written = FastSet::default();
        let mut gone = Vec::new();
        let mut imports = Vec::new();
        let changed = edit.changed.iter().map(|at| (*at, true));
        let removed = edit.removed.iter().map(|at| (*at, false));
        for (at, stays) in changed.chain(removed) {
            let Place::Unit(unit) = revisions.place(at.0, at.1)? else {
                return None;
            };
            let unit = unit as usize;
            let root = (at.0, revisions.units.root[unit]);
            let kind = revisions.units.kind(unit)?;
            if kind == Kind::UseItem {
                imports.push(at.0);
            }
            if stays && node(root).kind() != kind {
                return None;
            }
            if at == root && !stays {
                let item = revisions.identities.item_at(at.0, at.1);
                gone.push(Declared::new(root, kind, item));
            } else {
                written.insert(root);
            }
        }
        // The declarations at the root of the file looked at last.
        let mut roots: (Option<FileId>, Vec<u32>) = Default::default();
        for &(file, at) in &edit.added {
            if roots.0 != Some(file) {
                let all = world.file(file).parsed.tree.root().children();
                roots = (Some(file), all.map(|root| root.index()).collect());
            }
            let root = roots.1[roots.1.partition_point(|&root| root <= at) - 1];
            if node((file, root)).kind() == Kind::UseItem {
                imports.push(file);
            }
            written.insert((file, root));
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
        // One of a specification is another where its copy is, and is left
        // to a whole check.
        let in_spec = |(file, _): &(FileId, u32)| world.is_spec_block(*file);
        if gone.iter().any(|d| in_spec(&(d.file, d.node))) || written.iter().any(in_spec) {
            return None;
        }

        let mut identities = std::mem::take(&mut revisions.identities);
        let ids = Arc::make_mut(&mut identities);
        let mut filed = FastMap::default();
        let went: FastSet<_> = gone.iter().map(|d| (d.file, d.node)).collect();
        for change in ids.revise(world, &files, threads) {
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
        let names = identities.clone();
        let units = revisions.revise(resolved, names, &files, &written, threads)?;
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
            if !followed(kind)
                || kind != Kind::FnItem && decl.child(Kind::Extern).is_some()
                || !stands_apart(world, root, is_generated)
            {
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
            movement,
            files,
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
            threads,
        )?;
        let touched = changes.files.iter().copied();
        let moved = changes.movement.iter().flat_map(|m| m.files());
        self.forget_positions(revisions, touched.chain(moved));
        Some(Followed {
            edit,
            changes,
            revised,
            filed,
        })
    }

    /// Take the tables of what was checked on after the declarations, and
    /// find whose checks and exports the edit can reach.
    fn reach(
        &mut self,
        saved: &Declarations,
        base: &mut Snapshot,
        mut unchecked: Unchecked,
        followed: &Followed<'_>,
        resolved: &Resolved,
        threads: usize,
    ) -> Option<Unchecked> {
        let Followed {
            edit,
            changes,
            revised,
            filed,
        } = followed;
        let (world, sigs) = (&resolved.world, &saved.sigs);
        let identities = &saved.revisions.identities;
        let node = |(file, node): (FileId, u32)| world.file(file).parsed.tree.node(node);
        // What a declaration's own check read is left to a whole check.
        let mut stood = edit.bodies.iter().chain(&edit.changed).chain(&edit.removed);
        if stood.any(|at| base.read.contains(at)) {
            return None;
        }

        let index = self.readers.get_mut().expect("no check panicked");
        let index =
            index.get_or_insert_with(|| Readers::new(identities, &self.exports, base, threads));
        let mut keys = vec![Key::Whole];
        keys.extend((changes.files.iter()).map(|&file| Key::File(identities.file(file))));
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
                    Dep::Blanket(k) => keys.push(Key::Blanket(k)),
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
                index.remove(identities, Job::Function(i), export.read());
                self.bytes -= export.entry.wire.bytes.len();
            }
            self.entries[i] = None;
            base.remove(at, index, identities)?;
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
                base.remove(at, index, identities)?;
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
            Some(places) => places.revise(revised),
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
        base.displace(&mut unchecked, changes.movement)?;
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

/// Whether a declaration at the root of a file has no part in what a
/// module's specification and its implementation say of each other
/// (`mod.spec`). A generated one never has.
fn stands_apart(world: &World, (file, at): (FileId, u32), is_generated: IsGenerated) -> bool {
    let Some(block) = world.spec_blocks.get(&file) else {
        return true;
    };
    if block.kind == BlockKind::Spec || world.completions.contains_key(&(file, at)) {
        return false;
    }
    let source = world.file(file);
    let decl = source.parsed.tree.node(at);
    match decl.kind() {
        Kind::FnItem | Kind::StructItem | Kind::EnumItem => true,
        Kind::TraitItem | Kind::ImplItem => {
            let end = decl.child(Kind::ItemList).map_or(u32::MAX, |n| n.index());
            let mut head = decl.subtree().take_while(|n| n.index() < end);
            head.any(|n| n.kind() == Kind::Ident && is_generated(n.text(&source.text)))
        }
        _ => false,
    }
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
    /// Follow an edit of these bodies, which at most moved the rest.
    fn enter(
        &mut self,
        mut unchecked: Unchecked,
        bodies: &[(FileId, u32)],
        movement: Option<&Displacement>,
    ) -> Option<Unchecked> {
        for at in bodies {
            let index = *self.positions.get(at)?;
            unchecked.written.push(self.jobs[index]);
        }
        unchecked.written.sort_unstable();
        unchecked.written.dedup();
        self.displace(&mut unchecked, movement)?;
        Some(unchecked)
    }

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
