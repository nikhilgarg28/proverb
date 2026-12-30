//! Whether tests only add to a target. The declarations of the target
//! without its tests were then checked with it: they are the same ones, and
//! nothing that they mean depends on what the tests add.
//!
//! This compares the selected sources of both builds. What only the test
//! build has must not be named by any other declaration, itself or through
//! what the compiler generated for it, and must not be an implementation
//! that another declaration could select. The target without the tests can
//! then only have more unused imports, which this finds.
//!
//! What a file says of this is kept for as long as the file and what its
//! names mean stay the same, so an edit costs only the files that it changes
//! and a look at how all files refer to each other.
use super::expansion::Places;
use super::{Failure, Reports, Result, emit};
use crate::build_options::Options;
use crate::package_graph::Reachable;
use proverb_resolve::organization::{FileInput, Rows};
use proverb_resolve::{BodyRevision, Def, FileId, ItemId, ItemKind, ModuleId, Resolved, Uses};
use proverb_syntax::hash::{FastMap, FastSet};
use proverb_syntax::{Diagnostic, Kind, Node, Tree};
use proverb_types::{CallTable, MadeCalls, Through};
use std::sync::Arc;

/// The warnings about imports that only the tests use, each with its file.
pub(crate) type Unused = Vec<(usize, Diagnostic)>;

/// A test build whose names are resolved.
pub(crate) struct TestBuild {
    pub(super) resolved: Arc<Resolved>,
    /// How many files its packages have.
    pub(super) files: usize,
    /// The root package as it was selected, without the calls that run the
    /// tests and with its callbacks as they are written.
    pub(super) source: Rows,
    /// Where the expansion of callbacks put the declarations of each file.
    pub(super) places: Vec<Option<Places>>,
    pub(super) calls: MadeCalls,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Origin {
    /// Both builds have it. The compiler can have written it for one that
    /// they have.
    Shared,
    /// Only the test build has it.
    Added,
    /// The compiler wrote it, and nothing in its file shows that a shared
    /// one needs it.
    Generated,
}

/// Whether the packages that the root is built with are the same ones.
pub(crate) fn same_packages(tests: &Reachable<'_>, without: &Reachable<'_>) -> bool {
    let place = |graph: &Reachable<'_>, i: usize| {
        let unit = graph.units[i];
        (unit.manifest.clone(), unit.root.clone(), unit.name.clone())
    };
    tests.units.len() == without.units.len()
        && (0..tests.units.len()).all(|i| place(tests, i) == place(without, i))
        && (tests.units.iter().zip(&without.units).skip(1))
            .all(|(a, b)| a.configuration == b.configuration)
        && (tests.edges.iter().zip(&without.edges)).all(|(a, b)| a.aliases == b.aliases)
}

impl TestBuild {
    /// Whether this build has all of `without`, the root package as it is
    /// selected without its tests, and what it adds changes nothing of that.
    /// Without these files, only the functions marked as tests are added.
    /// If so, returns the warnings that only the build without them has.
    pub(crate) fn only_adds_to(
        &self,
        without: Option<&Rows>,
        kept: &mut Kept,
        threads: usize,
    ) -> Option<Unused> {
        let found = self.compare(without, kept, threads);
        if cfg!(debug_assertions) {
            let mut fresh = Kept::default();
            let again = self.compare(without, &mut fresh, threads);
            assert_eq!(found, again, "the kept comparison differs from a fresh one");
            let says = |kept: &Kept| {
                kept.files
                    .iter()
                    .map(|f| f.says.clone())
                    .collect::<Vec<_>>()
            };
            assert_eq!(says(kept), says(&fresh));
        }
        found
    }

    fn compare(&self, without: Option<&Rows>, kept: &mut Kept, threads: usize) -> Option<Unused> {
        let first = self.resolved.world.files.len() - self.files;
        let changed = kept.follow(self, first, &others(&self.source, without)?, threads);
        let now = self.resolved.body_revision();
        if let (Some(answer), Some(now), Some(changed)) = (&mut kept.answer, now, changed)
            && answer.holds(self, now, &changed, &kept.files)
        {
            answer.of = now.clone();
            answer.calls.table = self.calls.table().clone();
            return answer.unused.clone();
        }
        let mut calls = Calls {
            table: self.calls.table().clone(),
            traits: FastSet::default(),
            made: FastMap::default(),
        };
        let unused = self.unused_without(first, kept, &mut calls, threads);
        kept.answer = now.cloned().map(|of| Answer {
            of,
            unused: unused.clone(),
            traits: self.imported_traits().collect(),
            calls,
        });
        unused
    }

    /// The traits that nothing names after a module-level import of them.
    fn imported_traits(&self) -> impl Iterator<Item = (FileId, ItemId)> {
        let imports = self.resolved.trait_imports.iter();
        let imports = imports.filter(|import| import.within.is_none());
        imports.map(|import| (import.file, import.trait_id))
    }

    /// The answer of [`Self::only_adds_to`], from what the files say.
    fn unused_without(
        &self,
        first: usize,
        kept: &Kept,
        calls: &mut Calls,
        threads: usize,
    ) -> Option<Unused> {
        let files: Option<Vec<_>> = kept.files.iter().map(|file| file.says.as_deref()).collect();
        let build = Files {
            resolved: &self.resolved,
            first,
            files: files?,
        };
        if !build.implementations_stay_apart() {
            return None;
        }
        let reached = build.reached()?;
        let is_left_out = |file: FileId, node: u32| match build.declaration((file, node)) {
            Some((_, Origin::Shared)) => false,
            Some((node, Origin::Generated)) => !reached.contains(&(file, node)),
            Some((_, Origin::Added)) | None => true,
        };
        let ids: Vec<_> = (first..first + build.files.len())
            .map(|i| FileId(i as u32))
            .collect();
        let unused = (self.resolved).imports_unused_without(&ids, is_left_out, |traits| {
            calls.traits = traits.clone();
            let made = self.calls.through(&self.resolved, traits, threads);
            let made = made.into_iter().map(|one| {
                let origin = build.declaration((one.file, one.node));
                (one.number, (one, origin.map(|(_, origin)| origin)))
            });
            calls.made = made.collect();
            let counted = calls.made.values().map(|(one, _)| one);
            let counted = counted.filter(|one| !is_left_out(one.file, one.node));
            counted.flat_map(|one| &one.called).copied().collect()
        });
        Some(
            unused
                .into_iter()
                .map(|(file, d)| (file.0 as usize, d))
                .collect(),
        )
    }

    /// Print the warnings that `only_adds_to` found, as that build would.
    pub(crate) fn report(
        &self,
        unused: &[(usize, Diagnostic)],
        kept: &mut Kept,
        options: &Options,
    ) -> Result<()> {
        let warnings = unused.iter().map(|(file, d)| (*file, d));
        let files = &self.resolved.world.files;
        let warnings = kept.reports.print(files, warnings, options.json);
        if warnings.new > 0 && !options.json {
            emit(false, crate::warning_count(warnings.new));
        }
        if options.deny_warnings && warnings.all > 0 {
            emit(false, crate::denied_warnings(warnings.all));
            return Err(Failure::reported());
        }
        Ok(())
    }
}

/// What the other build has of a file of the test build.
#[derive(Clone, Copy)]
enum Other<F = Arc<FileInput>> {
    File(F),
    Nothing,
    /// All but the tests.
    Untested,
}

impl Other<&Arc<FileInput>> {
    fn cloned(self) -> Other {
        match self {
            Self::File(file) => Other::File(file.clone()),
            Self::Nothing => Other::Nothing,
            Self::Untested => Other::Untested,
        }
    }
}

/// This for each file. None if the test build lacks one of the others.
fn others<'a>(tests: &Rows, without: Option<&'a Rows>) -> Option<Vec<Other<&'a Arc<FileInput>>>> {
    let Some(without) = without else {
        return Some(vec![Other::Untested; tests.len()]);
    };
    let mut rest = without.iter().peekable();
    let files = tests.iter().map(|file| {
        let same = |other: &&Arc<FileInput>| {
            Arc::ptr_eq(file, other)
                || file.path == other.path
                    && file.module.logical_path == other.module.logical_path
                    && file.module.block == other.module.block
        };
        let other = rest.next_if(same);
        other.map_or(Other::Nothing, Other::File)
    });
    let files = files.collect();
    rest.next().is_none().then_some(files)
}

/// What the files of a test build said when they were last compared.
#[derive(Default)]
pub(crate) struct Kept {
    files: Vec<KeptFile>,
    answer: Option<Answer>,
    reports: Reports,
    /// How many of them were as before, and how many were looked at.
    pub(crate) compared: (usize, usize),
}

/// What the comparison found, and what it was made from apart from what the
/// files say.
struct Answer {
    of: BodyRevision,
    unused: Option<Unused>,
    /// Those of `TestBuild::imported_traits`.
    traits: Vec<(FileId, ItemId)>,
    calls: Calls,
}

/// The calls that decide whether the import of a trait is used.
struct Calls {
    /// What all functions call.
    table: CallTable,
    /// The traits, each with the module of its import.
    traits: FastSet<(ModuleId, ItemId)>,
    /// The functions that call one of them, by number, each with the origin
    /// of its declaration.
    made: FastMap<usize, (Through, Option<Origin>)>,
}

impl Answer {
    /// Whether it is still right for `now`, where all files say the same as
    /// before and only `changed` had to be asked again. If more than this can
    /// follow has changed, or a warning can have moved, this does not try to
    /// tell.
    fn holds(
        &self,
        build: &TestBuild,
        now: &BodyRevision,
        changed: &[FileId],
        files: &[KeptFile],
    ) -> bool {
        if self.of.same(now) {
            return changed.is_empty();
        }
        // Calls find their trait through the header of an implementation.
        let is_header = |&(file, node): &Place| {
            let kind = build.resolved.world.file(file).parsed.tree.node(node);
            matches!(kind.kind(), Kind::ImplItem | Kind::TraitItem)
        };
        let followed = now.changes_since(&self.of).is_some()
            || (now.declarations_since(&self.of))
                .is_some_and(|of| !of.changed.iter().any(is_header));
        let Some(unused) = self.unused.as_ref().filter(|_| followed) else {
            return followed;
        };
        let warned = |(at, _): &(usize, Diagnostic)| changed.contains(&FileId(*at as u32));
        !unused.iter().any(warned)
            && build.imported_traits().eq(self.traits.iter().copied())
            && (self.calls.traits.is_empty() || self.calls.hold(build, changed, files))
    }
}

impl Calls {
    /// Whether functions of the same origins call the same traits as before.
    fn hold(&self, build: &TestBuild, changed: &[FileId], files: &[KeptFile]) -> bool {
        let Some(edited) = build.calls.changed_since(&self.table) else {
            return false;
        };
        let same = |number: &usize| {
            let now = (build.calls).through_one(&build.resolved, &self.traits, *number);
            let before = self.made.get(number).map(|(one, _)| &one.called);
            now.as_ref().map(|one| &one.called) == before
        };
        // One of the compiler's own can be of either build.
        let stays = |(one, origin): &(Through, Option<Origin>)| {
            let says = files.iter().find(|kept| kept.of.file == one.file);
            let says = says.and_then(|kept| kept.says.as_deref());
            let now = says.and_then(|says| says.declaration(one.node));
            matches!(now, Some((_, now)) if Some(now) == *origin && now != Origin::Generated)
        };
        edited.iter().all(same)
            && (self.made.values())
                .filter(|(one, _)| changed.contains(&one.file))
                .all(stays)
    }
}

struct KeptFile {
    of: Revision,
    /// None if the test build changes a declaration of it.
    says: Option<Arc<FileSays>>,
}

/// All that a file's part of the comparison is made from.
struct Revision {
    file: FileId,
    first: usize,
    source: Arc<FileInput>,
    other: Other,
    places: Option<Places>,
    tree: Tree,
    uses: Uses,
}

/// The same of a file as it is now. Most files are as before, so this holds
/// none of it.
struct Now<'a> {
    file: FileId,
    first: usize,
    source: &'a Arc<FileInput>,
    other: Other<&'a Arc<FileInput>>,
    places: Option<&'a Places>,
    tree: &'a Tree,
    uses: &'a Uses,
}

impl<'a> Now<'a> {
    fn new(
        build: &'a TestBuild,
        first: usize,
        slot: usize,
        other: Other<&'a Arc<FileInput>>,
    ) -> Self {
        let file = first + slot;
        Self {
            file: FileId(file as u32),
            first,
            source: &build.source[slot],
            other,
            places: build.places.get(slot).and_then(Option::as_ref),
            tree: &build.resolved.world.files[file].parsed.tree,
            uses: &build.resolved.files[file].uses,
        }
    }

    fn revision(&self) -> Revision {
        Revision {
            file: self.file,
            first: self.first,
            source: self.source.clone(),
            other: self.other.cloned(),
            places: self.places.cloned(),
            tree: self.tree.clone(),
            uses: self.uses.clone(),
        }
    }
}

impl Revision {
    fn is(&self, now: &Now<'_>) -> bool {
        let others = match (&self.other, now.other) {
            (Other::File(a), Other::File(b)) => Arc::ptr_eq(a, b),
            (Other::Nothing, Other::Nothing) | (Other::Untested, Other::Untested) => true,
            _ => false,
        };
        let places = match (&self.places, now.places) {
            (Some(a), Some(b)) => Arc::ptr_eq(a, b),
            (None, None) => true,
            _ => false,
        };
        (self.file, self.first) == (now.file, now.first)
            && Arc::ptr_eq(&self.source, now.source)
            && others
            && places
            && self.tree.shares_layout(now.tree)
            && self.tree.shares_addresses(now.tree)
            && self.uses.same_revision(now.uses)
    }
}

impl Kept {
    /// Look again at the files that are not as before, and return them. None
    /// if one of them says something else now.
    fn follow(
        &mut self,
        build: &TestBuild,
        first: usize,
        others: &[Other<&Arc<FileInput>>],
        threads: usize,
    ) -> Option<Vec<FileId>> {
        let mut same = self.files.len() == others.len();
        self.files.truncate(others.len());
        let mut changed = Vec::new();
        for (slot, other) in others.iter().enumerate() {
            let now = Now::new(build, first, slot, *other);
            match self.files.get(slot) {
                Some(kept) if kept.of.is(&now) => {}
                _ => changed.push((slot, now.revision())),
            }
        }
        let files = changed.iter().map(|(_, of)| of.file).collect();
        self.compared = (others.len() - changed.len(), changed.len());
        let says = proverb_work::map_items(changed.len(), threads, |i| {
            FileSays::new(&changed[i].1, &build.resolved).map(Arc::new)
        });
        for ((slot, of), says) in changed.into_iter().zip(says) {
            let file = KeptFile { of, says };
            match self.files.get_mut(slot) {
                Some(kept) => {
                    same &= match (&kept.says, &file.says) {
                        (Some(before), Some(now)) => before.means_same(now),
                        (before, now) => before.is_none() && now.is_none(),
                    };
                    *kept = file;
                }
                None => self.files.push(file),
            }
        }
        same.then_some(files)
    }
}

/// What one file says of its declarations and of what they name.
#[derive(Debug, Default, PartialEq)]
struct FileSays {
    /// The nodes of each declaration, in order.
    declarations: Vec<(std::ops::Range<u32>, Origin)>,
    /// Whether a declaration of both builds names one of here that is added.
    clashes: bool,
    /// What the declarations of both builds name in other files.
    names: Named,
    /// The heads of each implementation that is added.
    added: Vec<Vec<ItemId>>,
    generated: Vec<Generated>,
    /// The module-level imports that each declaration uses, by the place of
    /// the declaration in `declarations`.
    imports: Vec<(Option<usize>, usize)>,
}

/// What declarations name, without the library.
#[derive(Debug, Default, PartialEq)]
struct Named {
    items: Vec<ItemId>,
    modules: Vec<ModuleId>,
}

#[derive(Debug, PartialEq)]
struct Generated {
    node: u32,
    /// Of an implementation, the type that it is for, if that is a path.
    implements: Option<Option<ItemId>>,
    names: Named,
}

impl FileSays {
    fn new(of: &Revision, resolved: &Resolved) -> Option<Self> {
        let added = match &of.other {
            Other::File(without) => Some(added_items(&of.source, without)?),
            Other::Nothing => None,
            Other::Untested => {
                let items = of.source.parsed.tree.root().children();
                let tests =
                    items.filter(|item| crate::testing::has_attr(*item, &of.source.text, "test"));
                Some(tests.map(|item| item.span().start).collect())
            }
        };
        let rows = origins(of, &added)?;
        let mut says = Self {
            declarations: (rows.iter())
                .map(|&(item, origin)| (item.index()..item.end_index(), origin))
                .collect(),
            ..Self::default()
        };
        let mut open = Vec::new();
        let mut generated = FastMap::default();
        for (at, &(item, origin)) in rows.iter().enumerate() {
            let is_impl = item.kind() == Kind::ImplItem;
            match origin {
                Origin::Shared => open.push(at),
                Origin::Added if is_impl => {
                    let heads = heads(&of.uses, item).into_iter().flatten();
                    says.added.push(heads.collect());
                }
                Origin::Added => {}
                Origin::Generated => {
                    let one = Generated {
                        node: item.index(),
                        implements: is_impl.then(|| heads(&of.uses, item).pop().flatten()),
                        names: Default::default(),
                    };
                    generated.insert(at, one);
                }
            }
        }
        says.reach(of, resolved, &rows, open, &mut generated);
        let mut generated: Vec<_> = generated.into_values().collect();
        generated.sort_unstable_by_key(|one| one.node);
        for one in &mut generated {
            let at = says.position(one.node).expect("a declaration of the file");
            let mut names = Default::default();
            note(of, resolved, rows[at].0, &mut names);
            one.names = names.into();
        }
        says.generated = generated;
        let used = resolved.files[of.file.0 as usize].used_imports().iter();
        let used = used.map(|&(node, import)| (says.position(node), import));
        says.imports = used.collect();
        says.imports.sort_unstable();
        says.imports.dedup();
        Some(says)
    }

    /// Whether both say the same of the same declarations, wherever those
    /// stand.
    fn means_same(&self, other: &Self) -> bool {
        let origins = |says: &Self| -> Vec<_> {
            let origins = says.declarations.iter().map(|&(_, origin)| origin);
            origins.collect()
        };
        let generated = |a: &Generated, b: &Generated| {
            self.position(a.node) == other.position(b.node)
                && (&a.implements, &a.names) == (&b.implements, &b.names)
        };
        origins(self) == origins(other)
            && self.generated.len() == other.generated.len()
            && self
                .generated
                .iter()
                .zip(&other.generated)
                .all(|(a, b)| generated(a, b))
            && (self.clashes, &self.names, &self.added, &self.imports)
                == (other.clashes, &other.names, &other.added, &other.imports)
    }

    /// Find what this file alone shows to be of both builds, from the
    /// declarations `open` on, and take it out of `generated`.
    fn reach(
        &mut self,
        of: &Revision,
        resolved: &Resolved,
        rows: &[(Node<'_>, Origin)],
        mut open: Vec<usize>,
        generated: &mut FastMap<usize, Generated>,
    ) {
        // Who names a generated type can select its implementations, without
        // a name for them.
        let mut implementations: FastMap<usize, Vec<usize>> = FastMap::default();
        for (&at, one) in generated.iter() {
            let Some(receiver) = one.implements else {
                continue;
            };
            let place = receiver.map(|id| resolved.world.item(id));
            match place {
                Some(ty) if ty.file == of.file => match self.position(ty.node) {
                    Some(ty) if rows[ty].1 == Origin::Generated => {
                        implementations.entry(ty).or_default().push(at);
                    }
                    Some(ty) if rows[ty].1 == Origin::Added => {}
                    _ => open.push(at),
                },
                Some(ty) if ty.file.0 as usize >= of.first => {}
                _ => open.push(at),
            }
        }
        let mut names = (FastSet::default(), FastSet::default());
        while let Some(at) = open.pop() {
            if rows[at].1 == Origin::Generated {
                if generated.remove(&at).is_none() {
                    continue;
                }
                self.declarations[at].1 = Origin::Shared;
            }
            let mut found = Default::default();
            note(of, resolved, rows[at].0, &mut found);
            names.1.extend(found.1);
            for id in found.0 {
                let item = resolved.world.item(id);
                if item.file != of.file {
                    names.0.insert(id);
                    continue;
                }
                match self.position(item.node) {
                    Some(at) if rows[at].1 == Origin::Generated => {
                        open.push(at);
                        open.extend(implementations.remove(&at).into_iter().flatten());
                    }
                    Some(at) if rows[at].1 == Origin::Shared => {}
                    _ => self.clashes = true,
                }
            }
        }
        self.names = names.into();
    }

    fn position(&self, node: u32) -> Option<usize> {
        let after = (self.declarations).partition_point(|(nodes, _)| nodes.start <= node);
        let at = after.checked_sub(1)?;
        self.declarations[at].0.contains(&node).then_some(at)
    }

    /// The declaration that a node is in.
    fn declaration(&self, node: u32) -> Option<(u32, Origin)> {
        let (nodes, origin) = &self.declarations[self.position(node)?];
        Some((nodes.start, *origin))
    }
}

/// Add what a declaration names.
fn note(
    of: &Revision,
    resolved: &Resolved,
    item: Node<'_>,
    (items, modules): &mut (FastSet<ItemId>, FastSet<ModuleId>),
) {
    for u in of.uses.within(item.index()..item.end_index()) {
        match u.def {
            Def::Item(id) | Def::Variant(id, _) => {
                if resolved.world.item(id).file.0 as usize >= of.first {
                    items.insert(id);
                }
            }
            Def::Module(id) => {
                modules.insert(id);
            }
            _ => {}
        }
    }
}

impl From<(FastSet<ItemId>, FastSet<ModuleId>)> for Named {
    fn from((items, modules): (FastSet<ItemId>, FastSet<ModuleId>)) -> Self {
        let mut items: Vec<_> = items.into_iter().collect();
        let mut modules: Vec<_> = modules.into_iter().collect();
        items.sort_unstable();
        modules.sort_unstable_by_key(|id| id.0);
        Self { items, modules }
    }
}

/// Where the declarations start that only the test build has of a file.
/// None if it changes one.
fn added_items(tests: &Arc<FileInput>, without: &Arc<FileInput>) -> Option<FastSet<u32>> {
    if Arc::ptr_eq(tests, without) {
        return Some(FastSet::default());
    }
    let clean = tests.parsed.diags.is_empty() && without.parsed.diags.is_empty();
    if !clean || tests.module.visibility != without.module.visibility || tests.text != without.text
    {
        return None;
    }
    let (a, b) = (&tests.parsed.tree, &without.parsed.tree);
    if a.same_layout(b) {
        return Some(FastSet::default());
    }
    let mut rest = b.root().children().peekable();
    let mut added = FastSet::default();
    for item in a.root().children() {
        if rest.next_if(|other| same_node(item, *other)).is_none() {
            added.insert(item.span().start);
        }
    }
    rest.next().is_none().then_some(added)
}

/// Whether both are the same syntax at the same place of one text.
fn same_node(a: Node<'_>, b: Node<'_>) -> bool {
    let row = |n: Node<'_>| (n.kind(), n.span().start, n.span().end);
    row(a) == row(b) && a.subtree().map(row).eq(b.subtree().map(row))
}

/// Where each declaration of a file as it was resolved comes from, given
/// those that are added, or None if all are. None if one of the source is not
/// where the expansion says.
fn origins<'a>(of: &'a Revision, added: &Option<FastSet<u32>>) -> Option<Vec<(Node<'a>, Origin)>> {
    // The expansion was given the calls that run the tests as source too.
    let end = of.source.text.len() as u32;
    // What it wrote in place of a declaration stands before the next one.
    let written = |start: u32| match &of.places {
        Some(places) => {
            let next = places.partition_point(|&(_, to)| to <= start);
            Some(places[next.checked_sub(1)?].0)
        }
        None => Some(start),
    };
    let mut found = FastSet::default();
    let mut origin = |item: Node<'a>| match written(item.span().start).filter(|&at| at < end) {
        Some(at) => {
            found.insert(at);
            match added {
                Some(added) if !added.contains(&at) => Origin::Shared,
                _ => Origin::Added,
            }
        }
        None => Origin::Generated,
    };
    let items = of.tree.root().children();
    let rows = items.map(|item| (item, origin(item))).collect();
    let mut source = of.source.parsed.tree.root().children();
    source
        .all(|item| found.contains(&item.span().start))
        .then_some(rows)
}

/// The items that an implementation names as its trait, if it has one, and
/// then as the type that it is for, where these are paths.
fn heads(uses: &Uses, item: Node<'_>) -> Vec<Option<ItemId>> {
    let heads = item.children().filter(|n| n.kind() == Kind::PathType);
    let head = |path: Node<'_>| {
        let segments = path.children().filter(|n| n.kind() == Kind::PathSeg);
        match uses.def(segments.last()?.child(Kind::Ident)?.index())? {
            Def::Item(id) => Some(id),
            _ => None,
        }
    };
    heads.map(head).collect()
}

/// The file and the node of a declaration.
type Place = (FileId, u32);

/// The root package, with what each of its files says.
struct Files<'a> {
    resolved: &'a Resolved,
    /// The first file of the packages.
    first: usize,
    /// Those of the root package.
    files: Vec<&'a FileSays>,
}

impl Files<'_> {
    fn says(&self, file: FileId) -> Option<&FileSays> {
        let slot = (file.0 as usize).checked_sub(self.first)?;
        self.files.get(slot).copied()
    }

    /// The declaration that a node is in, if the root package has it.
    fn declaration(&self, (file, node): Place) -> Option<(u32, Origin)> {
        self.says(file)?.declaration(node)
    }

    fn of_item(&self, id: ItemId) -> Option<(Place, Origin)> {
        let item = self.resolved.world.item(id);
        let (node, origin) = self.declaration((item.file, item.node))?;
        Some(((item.file, node), origin))
    }

    /// Whether only the test build has the module.
    fn is_added_module(&self, id: ModuleId) -> bool {
        let mut files = (self.resolved.world.module(id).files.iter()).peekable();
        files.peek().is_some()
            && files.all(|&file| {
                self.says(file).is_some_and(|says| {
                    let mut all = says.declarations.iter();
                    !says.declarations.is_empty()
                        && all.all(|&(_, origin)| origin != Origin::Shared)
                })
            })
    }

    /// Whether an implementation that is added is of a trait or for a type
    /// that is added too. Another declaration can then not select it: it
    /// would have to name that trait or have a value of that type.
    fn implementations_stay_apart(&self) -> bool {
        let mut added = self.files.iter().flat_map(|says| &says.added);
        added.all(|heads| heads.iter().any(|&id| self.is_added_nominal(id)))
    }

    /// Whether this is a trait or a type that only the test build declares.
    /// An alias that it declares can stand for a type of both.
    fn is_added_nominal(&self, id: ItemId) -> bool {
        let nominal = matches!(
            self.resolved.world.item(id).kind,
            ItemKind::Struct | ItemKind::Enum | ItemKind::Union | ItemKind::Interface
        );
        nominal && matches!(self.of_item(id), Some((_, Origin::Added)))
    }

    /// The declarations that the compiler generated for those of both
    /// builds. None if any of these names something that is added.
    fn reached(&self) -> Option<FastSet<Place>> {
        let mut reached = FastSet::default();
        let mut open: Vec<&Named> = Vec::new();
        let mut generated: FastMap<Place, &Named> = FastMap::default();
        // Who names a generated type can select its implementations, without
        // a name for them.
        let mut implementations: FastMap<Place, Vec<Place>> = FastMap::default();
        for (slot, says) in self.files.iter().enumerate() {
            if says.clashes {
                return None;
            }
            open.push(&says.names);
            let file = FileId((self.first + slot) as u32);
            for one in &says.generated {
                let place = (file, one.node);
                generated.insert(place, &one.names);
                let Some(receiver) = one.implements else {
                    continue;
                };
                match receiver.and_then(|id| self.of_item(id)) {
                    Some((_, Origin::Added)) => {}
                    Some((ty, Origin::Generated)) => {
                        implementations.entry(ty).or_default().push(place);
                    }
                    Some((_, Origin::Shared)) | None => {
                        reached.insert(place);
                        open.push(&one.names);
                    }
                }
            }
        }
        while let Some(names) = open.pop() {
            if names.modules.iter().any(|&id| self.is_added_module(id)) {
                return None;
            }
            for &id in &names.items {
                match self.of_item(id) {
                    Some((_, Origin::Added)) => return None,
                    // It stands in no declaration.
                    None if self.says(self.resolved.world.item(id).file).is_some() => return None,
                    Some((place, Origin::Generated)) if reached.insert(place) => {
                        open.push(generated[&place]);
                        for of in implementations.remove(&place).into_iter().flatten() {
                            reached.insert(of);
                            open.push(generated[&of]);
                        }
                    }
                    _ => {}
                }
            }
        }
        Some(reached)
    }
}
