//! A live organized target. While its files keep the same declarations,
//! an edit resolves only the functions it changed: every other name still
//! means what it did, and only moved. An edit to a declaration resolves the
//! files that it can change the meaning of a name in (`edit`). Each
//! declaration that is still there keeps its address and each item its
//! number, so that what later stages know of the others stays true.

mod edit;

use super::{
    Def, FileId, FileNames, Inputs, Parsed, Resolved, StdPrefix, TraitImport,
    organization::FileInput, resolve,
};
use proverb_syntax::hash::{FastMap, FastSet};
use proverb_syntax::{Change, Expansion, Kind, Node, Span, Tree, expansion::Assembly};
use std::collections::BTreeMap;
use std::sync::Arc;

/// Process-local identity of numbered declarations and bindings. This
/// never identifies a body, even when its syntax positions are unchanged.
#[derive(Clone)]
pub struct DeclarationEpoch(Arc<()>);

impl DeclarationEpoch {
    pub fn same(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

/// Where the positions of one layout stand in the next one.
#[derive(Clone, Debug)]
pub struct Displacement(Arc<[(FileId, Change)]>);

impl Displacement {
    /// The files in which something moved.
    pub fn files(&self) -> impl Iterator<Item = FileId> + '_ {
        self.0.iter().map(|(file, _)| *file)
    }

    /// None for a range that starts or ends in text that was replaced.
    pub fn project(&self, file: FileId, span: Span) -> Option<Span> {
        match self.0.iter().find(|(moved, _)| *moved == file) {
            Some((_, change)) => change.span(span),
            None => Some(span),
        }
    }
}

/// What an edit did to the declarations of a target. Each is a declaration
/// of a file, or a member of an implementation or a trait.
#[derive(Clone, Debug, Default)]
pub struct Declarations {
    /// The files whose text differs anywhere, even in what no declaration
    /// holds.
    pub files: Vec<FileId>,
    pub added: Vec<(FileId, u32)>,
    /// Those that are gone, by the address that they had.
    pub removed: Vec<(FileId, u32)>,
    /// Those that say something else, outside the body of a function: the
    /// text differs, or a name in it means something else now.
    pub changed: Vec<(FileId, u32)>,
    /// The functions of which only the body says something else.
    pub bodies: Vec<(FileId, u32)>,
}

/// Bounded change history. Retain the previous identity, never the
/// previous syntax or the chain of earlier revisions.
#[derive(Clone)]
pub struct BodyRevision {
    movement: Option<(DeclarationEpoch, Displacement)>,
    id: Arc<()>,
    parent: Option<Arc<()>>,
    /// The files that are not as in the previous revision, if that is known.
    files: Option<Arc<[FileId]>>,
    edits: Arc<[(FileId, u32)]>,
    /// None if the declarations are the same as before.
    declarations: Option<Arc<Declarations>>,
}

impl BodyRevision {
    fn new() -> Self {
        Self {
            movement: None,
            id: Arc::new(()),
            parent: None,
            files: None,
            edits: Arc::default(),
            declarations: None,
        }
    }

    pub fn same(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.id, &other.id)
    }

    /// The files that may be other ones than in `previous`. The rest have the
    /// same tree, text and module path. None if that is not known.
    pub fn files_since(&self, previous: &Self) -> Option<&[FileId]> {
        if self.same(previous) {
            return Some(&[]);
        }
        let next = Arc::ptr_eq(self.parent.as_ref()?, &previous.id);
        self.files.as_deref().filter(|_| next)
    }

    /// Where the positions of a revision with the same declarations stand.
    pub fn displacement(&self, from: &DeclarationEpoch) -> Option<&Displacement> {
        let (epoch, change) = self.movement.as_ref()?;
        (epoch.same(from) && self.declarations.is_none()).then_some(change)
    }

    /// Where the positions of the previous revision stand, if any moved.
    pub fn movement(&self) -> Option<&Displacement> {
        self.movement.as_ref().map(|(_, change)| change)
    }

    /// The functions whose bodies are not those of the previous revision,
    /// if it had the same declarations.
    pub fn changes_since(&self, previous: &Self) -> Option<&[(FileId, u32)]> {
        let next = Arc::ptr_eq(self.parent.as_ref()?, &previous.id);
        (next && self.declarations.is_none()).then_some(&self.edits)
    }

    /// What became of the declarations of the previous revision, if they
    /// are not the same.
    pub fn declarations_since(&self, previous: &Self) -> Option<&Declarations> {
        let next = Arc::ptr_eq(self.parent.as_ref()?, &previous.id);
        self.declarations.as_deref().filter(|_| next)
    }
}

impl Resolved {
    pub fn body_revision(&self) -> Option<&BodyRevision> {
        self.revision.as_ref()
    }

    pub fn declaration_epoch(&self) -> Option<&DeclarationEpoch> {
        self.epoch.as_ref()
    }

    /// Panic unless this says of the files from `first` on what resolving
    /// them afresh does. The two may number the items differently.
    fn assert_same(&self, first: usize, fresh: &Self) {
        let place = |resolved: &Self, id: super::ItemId| {
            let item = resolved.world.item(id);
            (item.file.0, item.node)
        };
        let traits = |resolved: &Self, i: usize| -> Vec<(Span, Vec<_>)> {
            let sorted = |ids: &proverb_syntax::hash::FastSet<super::ItemId>| {
                let mut ids: Vec<_> = ids.iter().map(|id| place(resolved, *id)).collect();
                ids.sort_unstable();
                ids
            };
            (resolved.files[i].block_traits.iter())
                .map(|(at, ids)| (*at, sorted(ids)))
                .collect()
        };
        let uses = |resolved: &Self, i: usize| -> Vec<_> {
            let uses = resolved.files[i].uses.iter().map(|u| match u.def {
                Def::Item(id) => (u.at, None, Some((place(resolved, id), 0))),
                Def::Variant(id, n) => (u.at, None, Some((place(resolved, id), n + 1))),
                def => (u.at, Some(def), None),
            });
            uses.collect()
        };
        // An edit puts the uses in its functions after the others, and an
        // import that it adds after every other one.
        let imported = |resolved: &Self, uses: &[(u32, usize)]| {
            let places = &resolved.world.imports.places;
            let mut uses: Vec<_> = (uses.iter())
                .map(|&(at, leaf)| (at, places[leaf]))
                .collect();
            uses.sort_unstable();
            uses
        };
        let nodes = |file: &super::File| -> Vec<_> {
            (file.parsed.tree.all())
                .map(|n| (n.index(), n.kind(), n.span(), n.end_index()))
                .collect()
        };
        assert_eq!(self.world.files.len(), fresh.world.files.len());
        for i in first..self.world.files.len() {
            let (file, new) = (&self.world.files[i], &fresh.world.files[i]);
            assert_eq!(file.path, new.path);
            assert_eq!(file.text.to_string(), new.text.to_string(), "{}", file.path);
            assert_eq!(nodes(file), nodes(new), "{}", file.path);
            assert_eq!(file.parsed.ordinals, new.parsed.ordinals, "{}", file.path);
            assert_eq!(file.expansion, new.expansion, "{}", file.path);
            assert_eq!(file.expanded_derives, new.expanded_derives, "{}", file.path);
            assert_eq!(uses(self, i), uses(fresh, i), "{}", file.path);
            assert_eq!(traits(self, i), traits(fresh, i), "{}", file.path);
            let (names, new) = (&self.files[i], &fresh.files[i]);
            assert_eq!(names.diags, new.diags, "{}", file.path);
            assert_eq!(names.local_functions, new.local_functions, "{}", file.path);
            assert_eq!(names.local_constants, new.local_constants, "{}", file.path);
            assert_eq!(
                names.owned_assumptions, new.owned_assumptions,
                "{}",
                file.path
            );
            for (uses, new) in [
                (&names.used_imports, &new.used_imports),
                (&names.import_uses, &new.import_uses),
            ] {
                assert_eq!(imported(self, uses), imported(fresh, new), "{}", file.path);
            }
        }
        let imports = |resolved: &Self| -> Vec<_> {
            (resolved.trait_imports.iter())
                .map(|i| {
                    let trait_at = place(resolved, i.trait_id);
                    (i.file.0, i.within, trait_at, i.warning.clone())
                })
                .collect()
        };
        assert_eq!(imports(self), imports(fresh));
        let items = |resolved: &Self| -> Vec<_> {
            let item = |(_, item): (_, &super::Item)| {
                let at = (item.file.0, item.node);
                (at, item.name.clone(), item.name_span, item.variants.clone())
            };
            let mut items: Vec<_> = resolved.world.items.iter().map(item).collect();
            items.sort_unstable_by_key(|item| item.0);
            items
        };
        assert_eq!(items(self), items(fresh));
        let named =
            |resolved: &Self, names: &FastMap<String, Vec<super::ItemId>>| -> BTreeMap<_, _> {
                let places = |ids: &Vec<_>| {
                    ids.iter()
                        .map(|&id| place(resolved, id))
                        .collect::<Vec<_>>()
                };
                (names.iter())
                    .map(|(name, ids)| (name.clone(), places(ids)))
                    .collect()
            };
        assert_eq!(
            named(self, &self.world.by_name),
            named(fresh, &fresh.world.by_name)
        );
        for (module, new) in self.world.modules.iter().zip(&fresh.world.modules) {
            assert_eq!(
                named(self, &module.names),
                named(fresh, &new.names),
                "{}",
                new.shown()
            );
        }
        let watched = |resolved: &Self| -> Vec<_> {
            let imports = &resolved.world.imports;
            let bound = imports.bound();
            let watched = bound.into_iter().filter(|&leaf| imports.watched[leaf]);
            let mut places: Vec<_> = watched.map(|leaf| imports.places[leaf]).collect();
            places.sort_unstable();
            places
        };
        assert_eq!(watched(self), watched(fresh));
        let traits = |resolved: &Self| -> BTreeMap<_, _> {
            let traits = |(module, ids): (&super::ModuleId, &FastSet<super::ItemId>)| {
                let mut ids: Vec<_> = ids.iter().map(|&id| place(resolved, id)).collect();
                ids.sort_unstable();
                (module.0, ids)
            };
            resolved
                .world
                .imports
                .method_traits
                .iter()
                .map(traits)
                .collect()
        };
        assert_eq!(traits(self), traits(fresh));
        for i in (first as u32..)
            .map(FileId)
            .take(self.world.files.len() - first)
        {
            let place = |world: &super::World| {
                let declared = world.declared_in.get(&i).map(|(file, at)| (file.0, *at));
                (
                    declared,
                    world
                        .spec_blocks
                        .get(&i)
                        .map(|b| (b.declared.0.0, b.declared.1)),
                )
            };
            assert_eq!(place(&self.world), place(&fresh.world));
        }
    }
}

#[derive(Default)]
pub struct ResolutionSession(Option<Snapshot>);

/// A file as it was given, before derives add to it.
struct Source {
    given: Arc<FileInput>,
    /// that of `given`, with the addresses it has in the world
    parsed: Parsed,
    mentions: Arc<edit::Mentions>,
}

impl std::ops::Deref for Source {
    type Target = FileInput;
    fn deref(&self) -> &FileInput {
        &self.given
    }
}

struct Snapshot {
    /// Where the declaration of each item stood when its row was written.
    anchors: Arc<Vec<u32>>,
    prefix: Arc<()>,
    inputs: Inputs,
    sources: Vec<Arc<Source>>,
    /// The items of each source, in the order of the text.
    items: Vec<Vec<super::ItemId>>,
    /// How many items the library has.
    library: usize,
    /// How many imports there were when every name was resolved.
    imports: usize,
    /// How many names use each module-level import.
    import_uses: Vec<u32>,
    /// What was given out last. With `broken`, the rest is still of the
    /// revision before it.
    resolved: Arc<Resolved>,
    broken: Option<Broken>,
}

/// How to take a revision with an error back. The next one is compared with
/// the last that has none.
struct Broken {
    world: edit::Undo,
    names: edit::OldNames,
    /// What the revision was made from.
    inputs: Inputs,
    sources: Vec<Arc<Source>>,
    epoch: Option<DeclarationEpoch>,
    revision: Option<BodyRevision>,
}

impl ResolutionSession {
    /// Give the files of the revision resolved last the addresses that they
    /// have in it, to compare with a resolution that knows nothing of it.
    pub fn address(&self, inputs: &mut Inputs) {
        let sources = self.0.as_ref().map_or(&[][..], |last| match &last.broken {
            Some(broken) => &broken.sources,
            None => &last.sources,
        });
        for (i, file) in Arc::make_mut(&mut inputs.files).iter_mut().enumerate() {
            let tree = &mut Arc::make_mut(file).parsed.tree;
            let source = sources.get(i);
            if source.is_none_or(|s| tree.number_as(&s.parsed.tree).is_none()) {
                tree.address_functions();
            }
        }
    }

    /// The same organized standard library is fixed by compiler and target.
    pub fn resolve(
        &mut self,
        std: &StdPrefix,
        inputs: Inputs,
        threads: usize,
    ) -> (Arc<Resolved>, bool) {
        assert!(inputs.crates.iter().all(|c| !c.standard));
        // Somebody still holds a broken revision if it does not mend.
        self.0 = (self.0.take()).and_then(|mut last| last.mend().is_some().then_some(last));
        let last = self.0.as_mut();
        let mut last = last.filter(|s| Arc::ptr_eq(&std.identity, &s.prefix));
        let (given, changes) = Snapshot::sources(last.as_deref(), &inputs, threads);
        let followed = match (&mut last, &changes) {
            (Some(last), Some(changes)) => {
                !last.changes_local_items(&given, changes)
                    && (last.advance(&given, changes).is_some()
                        || last.follow(&given, changes, &inputs, threads).is_some())
            }
            _ => false,
        };
        let whole = |last: Option<&super::World>| {
            let (sources, _, modules, edges) = inputs.clone().into_parts();
            let parsed = given.iter().map(|file| file.parsed.clone()).collect();
            super::resolve_after(std, sources, parsed, modules, edges, threads, last)
        };
        if let Some(snapshot) = last.as_mut().filter(|_| followed) {
            snapshot.place_modules(&inputs);
            if cfg!(debug_assertions) {
                let first = snapshot.resolved.world.files.len() - given.len();
                snapshot.resolved.assert_same(first, &whole(None));
            }
            if snapshot.broken.is_none() {
                (snapshot.sources, snapshot.inputs) = (given, inputs);
            }
            return (snapshot.resolved.clone(), true);
        }
        let last = last.filter(|last| last.is_dense());
        let last = last.as_deref().filter(|_| changes.is_some());
        let mut resolved = whole(last.map(|last| &last.resolved.world));
        let first = resolved.world.files.len() - given.len();
        if cfg!(debug_assertions) && last.is_some() {
            resolved.assert_same(first, &whole(None));
        }
        let clean = (resolved.world.files.iter().zip(&resolved.files))
            .skip(first)
            .all(|(file, names)| {
                file.parsed.diags.is_empty() && names.diags.iter().all(|d| d.is_warning())
            });
        if !clean {
            // The last revision without errors is the one that the next one
            // is compared with.
            return (Arc::new(resolved), false);
        }
        resolved.epoch = Some(DeclarationEpoch(Arc::new(())));
        let revision = last.and_then(|last| last.revision(&resolved));
        resolved.revision = Some(revision.unwrap_or_else(BodyRevision::new));
        let resolved = Arc::new(resolved);
        let world = &resolved.world;
        let mut import_uses = vec![0; world.imports.watched.len()];
        for &(_, leaf) in resolved.files.iter().flat_map(|names| &names.used_imports) {
            import_uses[leaf] += 1;
        }
        let mut anchors = vec![0; world.items.len()];
        let mut items = vec![Vec::new(); given.len()];
        for (id, item) in world.items.iter() {
            let tree = &world.file(item.file).parsed.tree;
            anchors[id.0 as usize] = tree.node(item.node).span().start;
            if let Some(file) = (item.file.0 as usize).checked_sub(first) {
                items[file].push(id);
            }
        }
        for ids in &mut items {
            ids.sort_unstable_by_key(|&id| world.item(id).node);
        }
        self.0 = Some(Snapshot {
            anchors: Arc::new(anchors),
            items,
            library: std.resolved.world.items.len(),
            imports: world.imports.places.len(),
            prefix: std.identity.clone(),
            inputs,
            sources: given,
            import_uses,
            resolved: resolved.clone(),
            broken: None,
        });
        (resolved, false)
    }
}

/// What is new of a file in which only bodies and positions changed.
struct Revision {
    file: super::File,
    /// Each changed function: its address in both, and where it stood.
    bodies: Vec<(u32, Span)>,
    change: Change,
}

/// The parts of a file's names that hold positions, or that a body adds to.
struct Names {
    diags: Vec<super::Diagnostic>,
    block_traits: Vec<(Span, proverb_syntax::hash::FastSet<super::ItemId>)>,
    owned_assumptions: Vec<super::AssumptionSite>,
    used_imports: Vec<(u32, usize)>,
    import_uses: Vec<(u32, usize)>,
    uses: Vec<super::Use>,
}

impl Snapshot {
    /// The files of `inputs`, with the addresses that their declarations
    /// have in the last revision, and what changed in each. None in place
    /// of the changes if these are other files, or if one cannot be followed.
    fn sources(
        last: Option<&Self>,
        inputs: &Inputs,
        threads: usize,
    ) -> (Vec<Arc<Source>>, Option<Vec<Change>>) {
        let old = last.map_or(&[][..], |last| &last.sources);
        let same = last.is_some_and(|last| last.inputs.same_places(inputs));
        // A file that is new or gone moves the others.
        let places: FastMap<_, _> = (old.iter().enumerate())
            .filter(|_| !same)
            .map(|(i, old)| (Arc::as_ptr(&old.given), i))
            .collect();
        let kept = |i: usize| {
            let file = &inputs.files[i];
            let at = if same {
                i
            } else {
                *places.get(&Arc::as_ptr(file))?
            };
            old.get(at).filter(|old| Arc::ptr_eq(&old.given, file))
        };
        let new: Vec<_> = (0..inputs.files.len())
            .filter(|&i| kept(i).is_none())
            .collect();
        let written = super::in_parallel(new.len(), threads, |n| {
            let file = &inputs.files[new[n]];
            let old = old.get(new[n]);
            let is_same = |old: &&Arc<Source>| {
                old.parsed.tree.shares_nodes(&file.parsed.tree) && old.text.same(&file.text)
            };
            let mentions = match old.filter(is_same) {
                Some(old) => old.mentions.clone(),
                None => Arc::new(edit::Mentions::of(&file.parsed.tree, &file.text)),
            };
            let mut parsed = file.parsed.clone();
            let change = old
                .filter(|_| same)
                .and_then(|old| (parsed.tree).follow(&old.parsed.tree, &old.text, &file.text));
            parsed.tree.address_functions();
            let source = Source {
                given: file.clone(),
                parsed,
                mentions,
            };
            (Arc::new(source), change)
        });
        let mut changes = same.then(|| vec![Change::default(); inputs.files.len()]);
        let mut written = new.iter().zip(written).peekable();
        let given = (0..inputs.files.len()).map(|i| {
            let Some((_, (source, change))) = written.next_if(|(at, _)| **at == i) else {
                return kept(i).expect("a file that is not new").clone();
            };
            match (&mut changes, change) {
                (Some(found), Some(change)) => found[i] = change,
                _ => changes = None,
            }
            source
        });
        (given.collect(), changes)
    }

    /// Take where each module of the revision that was followed is declared.
    fn place_modules(&mut self, inputs: &Inputs) {
        let resolved = Arc::get_mut(&mut self.resolved).expect("it was followed in place");
        place_modules(&mut resolved.world, &self.inputs, inputs);
    }

    /// Go back to the last revision without an error. None if the one that
    /// has an error is still in use.
    fn mend(&mut self) -> Option<()> {
        if self.broken.is_none() {
            return Some(());
        }
        let resolved = Arc::get_mut(&mut self.resolved)?;
        let broken = self.broken.take()?;
        place_modules(&mut resolved.world, &broken.inputs, &self.inputs);
        broken.names.restore(resolved);
        broken.world.restore(&mut resolved.world);
        (resolved.epoch, resolved.revision) = (broken.epoch, broken.revision);
        Some(())
    }

    /// Whether most numbers of items and imports are those of ones that are
    /// still there. Those that are gone leave their numbers behind.
    fn is_dense(&self) -> bool {
        let world = &self.resolved.world;
        let used = self.library + self.items.iter().map(Vec::len).sum::<usize>();
        let spare = |all: usize, used: usize| all < 2 * used + 1000;
        spare(world.items.len(), used) && spare(world.imports.places.len(), self.imports)
    }

    /// What `next` changed: the declarations that differ in the text, and
    /// those in which a name means something else. Both number the
    /// declarations and the items that they share alike.
    fn revision(&self, next: &Resolved) -> Option<BodyRevision> {
        let first = next.world.files.len() - self.sources.len();
        let old = &self.resolved;
        let files = (first..next.world.files.len()).map(|i| {
            let id = FileId(i as u32);
            let files = [old.world.file(id), next.world.file(id)];
            FileChange::between(id, files, [&old.files[i], &next.files[i]])
        });
        let (moved, declarations) = summary(files.collect::<Option<_>>()?);
        Some(BodyRevision {
            movement: Some((old.epoch.clone()?, moved)),
            id: Arc::new(()),
            parent: old.revision.as_ref().map(|r| r.id.clone()),
            files: None,
            edits: Arc::default(),
            declarations: Some(Arc::new(declarations)),
        })
    }

    /// Whether a declaration that differs holds a constant or a static of a
    /// block, before or after: those are items (`const.local`), which only a
    /// whole resolution gives numbers.
    fn changes_local_items(&self, given: &[Arc<Source>], changes: &[Change]) -> bool {
        // not from the text, which an edit leaves in pieces
        let holds = |source: &Source, at: &u32| {
            crate::package::has_local_items(source.parsed.tree.node(*at))
        };
        (self.sources.iter().zip(given))
            .zip(changes)
            .any(|((old, new), change)| {
                let both = [change.changed(), change.bodies()].concat();
                (both.iter().chain(change.removed())).any(|at| holds(old, at))
                    || (both.iter().chain(change.added())).any(|at| holds(new, at))
            })
    }

    /// Advance to the revision `given`, whatever differs. None, with nothing
    /// changed, if it has something that this does not follow. After one
    /// with an error, `broken` says how to go back.
    fn follow(
        &mut self,
        given: &[Arc<Source>],
        changes: &[Change],
        inputs: &Inputs,
        threads: usize,
    ) -> Option<()> {
        // Body edits retain the generated suffix in `advance`. Rebuild
        // the complete header batch after changes to the inputs instead
        // of retaining an obsolete name in another module.
        if !self.is_dense()
            || self.resolved.world.module_macros
            || changes.iter().zip(given).any(|(change, file)| {
                change.changed().iter().chain(change.added()).any(|&at| {
                    crate::module_macros::candidate(file.parsed.tree.node(at), &file.text)
                })
            })
        {
            return None;
        }
        let resolved = Arc::get_mut(&mut self.resolved)?;
        let first = resolved.world.files.len() - given.len();
        let last = edit::Last {
            sources: &self.sources,
            items: &self.items,
            import_uses: &self.import_uses,
            names: &resolved.files,
        };
        let anchors = self.anchors.clone();
        let mut edit = edit::Edit::new(&mut resolved.world, last, given, anchors, threads);
        let found = match edit.run(changes) {
            Some(found) if found.has_errors => {
                let world = edit.keep();
                let uses = found.uses(&self.import_uses, resolved.world.imports.places.len());
                let names = found.stood(resolved);
                found.record(resolved, first, &uses);
                self.broken = Some(Broken {
                    world,
                    names,
                    inputs: inputs.clone(),
                    sources: given.to_vec(),
                    epoch: resolved.epoch.take(),
                    revision: resolved.revision.take(),
                });
                return Some(());
            }
            Some(found) => edit.changes(&found).map(|changes| (found, changes)),
            None => None,
        };
        let Some((found, changes)) = found else {
            edit.undo();
            return None;
        };
        let (items, anchors) = edit.finish();
        self.anchors = anchors;
        for (i, ids) in items {
            self.items[i] = ids;
        }
        let imports = resolved.world.imports.places.len();
        self.import_uses = found.uses(&self.import_uses, imports);
        found.record(resolved, first, &self.import_uses);

        let files = (first..).zip(self.sources.iter().zip(given));
        let files = files.filter(|(_, (old, new))| !Arc::ptr_eq(old, new));
        let files = files.map(|(file, _)| FileId(file as u32)).collect();
        let (moved, declarations) = summary(changes);
        let same = declarations.added.is_empty()
            && declarations.removed.is_empty()
            && declarations.changed.is_empty();
        let movement = (!same || moved.files().next().is_some()).then(|| {
            let epoch = DeclarationEpoch(Arc::new(()));
            let prior = resolved.epoch.replace(epoch).expect("a live revision");
            (prior, moved)
        });
        resolved.revision = Some(BodyRevision {
            movement,
            id: Arc::new(()),
            parent: resolved.revision.as_ref().map(|r| r.id.clone()),
            files: Some(files),
            edits: if same {
                declarations.bodies.clone().into()
            } else {
                Arc::default()
            },
            declarations: (!same).then(|| Arc::new(declarations)),
        });
        Some(())
    }

    /// Advance to the revision `given`. None, with nothing changed, if the
    /// declarations are not the same, or if a changed body changes what is
    /// reported somewhere else.
    fn advance(&mut self, given: &[Arc<Source>], changes: &[Change]) -> Option<()> {
        let same = |((old, new), change): ((&Arc<Source>, &Arc<Source>), &Change)| {
            change.keeps_declarations()
                && new.parsed.diags.is_empty()
                && same_ordinals(&old.parsed, &new.parsed, change)
        };
        if !self.sources.iter().zip(given).zip(changes).all(same) {
            return None;
        }
        let first = self.resolved.world.files.len() - given.len();
        let resolved = Arc::get_mut(&mut self.resolved)?;
        let mut revisions = Vec::new();
        let expanded = (resolved.world.files[first..].iter()).any(|f| f.expansion.is_some());
        for (i, change) in changes.iter().enumerate() {
            let (old, new) = (&self.sources[i], &given[i]);
            // A rewritten text can be the same and stand for another source,
            // which diagnostics show.
            if change.is_empty() && (new.text.map().is_none() || new.text.same(&old.text)) {
                continue;
            }
            let id = FileId((first + i) as u32);
            // The names that derives bind avoid every name in the text.
            if expanded && new.text.contains(crate::comparison_derives::PREFIX) {
                return None;
            }
            let file = resolved.world.file(id);
            let stood = |&at: &u32| (at, old.parsed.tree.node(at).span());
            revisions.push((
                id,
                Revision {
                    file: revise(
                        file,
                        old,
                        new,
                        change,
                        resolved.world.module_scopes.get(&id).map(|s| s.len),
                    )?,
                    bodies: change.bodies().iter().map(stood).collect(),
                    change: change.clone(),
                },
            ));
        }
        if revisions.is_empty() {
            return Some(());
        }
        // Resolve against the new files, and put the old ones back on a miss.
        let swap = |resolved: &mut Resolved, revisions: &mut [(FileId, Revision)]| {
            for (id, revision) in revisions {
                std::mem::swap(&mut resolved.world.files[id.0 as usize], &mut revision.file);
            }
        };
        swap(resolved, &mut revisions);
        let Some((names, imports, uses)) = names(resolved, &revisions, &self.import_uses) else {
            swap(resolved, &mut revisions);
            return None;
        };
        self.import_uses = uses;
        resolved.trait_imports = imports;
        for (&(id, ref revision), new) in revisions.iter().zip(names) {
            let tree = &resolved.world.files[id.0 as usize].parsed.tree;
            let names = &mut resolved.files[id.0 as usize];
            replace(names.uses.edit(), tree, &revision.bodies, new.uses, |u| {
                u.at
            });
            names.diags = new.diags;
            names.block_traits = new.block_traits;
            names.owned_assumptions = new.owned_assumptions;
            names.used_imports = new.used_imports;
            names.import_uses = new.import_uses;
        }
        let moved: Arc<[_]> = (revisions.iter())
            .filter(|(_, r)| r.change.moves())
            .map(|(id, r)| (*id, r.change.clone()))
            .collect();
        let movement = (!moved.is_empty()).then(|| {
            let trees =
                (moved.iter()).map(|(id, _)| (*id, resolved.world.file(*id).parsed.tree.clone()));
            let trees: Vec<_> = trees.collect();
            resolved.world.items.advance(self.anchors.clone(), trees);
            let epoch = DeclarationEpoch(Arc::new(()));
            let prior = resolved.epoch.replace(epoch).expect("a live revision");
            (prior, Displacement(moved))
        });
        resolved.revision = Some(BodyRevision {
            movement,
            id: Arc::new(()),
            parent: resolved.revision.as_ref().map(|r| r.id.clone()),
            files: Some(revisions.iter().map(|(id, _)| *id).collect()),
            edits: (revisions.iter())
                .flat_map(|(id, r)| r.bodies.iter().map(|&(at, _)| (*id, at)))
                .collect(),
            declarations: None,
        });
        Some(())
    }
}

/// What an edit did to a file.
struct FileChange {
    file: FileId,
    change: Change,
    /// The declarations that say something else, and the functions of which
    /// only the body does, with those in which a name means something else.
    changed: Vec<u32>,
    bodies: Vec<u32>,
}

impl FileChange {
    /// What differs between two revisions of a file and of its names. None
    /// if that cannot be told by declaration.
    fn between(id: FileId, [old, new]: [&super::File; 2], names: [&FileNames; 2]) -> Option<Self> {
        let trees = [&old.parsed.tree, &new.parsed.tree];
        let change = trees[1].change_from(trees[0], [&old.text, &new.text])?;
        let mut changed = change.changed().to_vec();
        let mut bodies = change.bodies().to_vec();
        for (node, first) in reinterpreted(names, trees)? {
            let at = node.index();
            let body = node.child(Kind::Block).map(|body| body.index());
            if change.changed().binary_search(&at).is_ok() {
            } else if !matches!(node.kind(), Kind::FnItem | Kind::MacroItem)
                || (node.kind() == Kind::MacroItem
                    && !proverb_syntax::macros::has_expression_body(node, &new.text))
                || body.is_none_or(|body| first < body)
            {
                bodies.retain(|body| *body != at);
                changed.push(at);
            } else if change.bodies().binary_search(&at).is_err() {
                bodies.push(at);
            }
        }
        changed.sort_unstable();
        bodies.sort_unstable();
        Some(Self {
            file: id,
            change,
            changed,
            bodies,
        })
    }
}

/// Say where each module is declared, if `to` differs from `from` in that.
fn place_modules(world: &mut super::World, from: &Inputs, to: &Inputs) {
    let mut files = from.files.iter().zip(&*to.files);
    if files.all(|(a, b)| Arc::ptr_eq(a, b) || a.module == b.module) {
        return;
    }
    let first = world.files.len() - to.files.len();
    world.place_modules(first, to.files.iter().map(|file| &file.module));
}

/// Where the text of these files moved, and what became of their
/// declarations.
fn summary(files: Vec<FileChange>) -> (Displacement, Declarations) {
    let mut found = Declarations::default();
    let mut moved = Vec::new();
    for file in files {
        let named = |list: &[u32]| list.iter().map(|&at| (file.file, at)).collect::<Vec<_>>();
        found.added.extend(named(file.change.added()));
        found.removed.extend(named(file.change.removed()));
        found.changed.extend(named(&file.changed));
        found.bodies.extend(named(&file.bodies));
        if !file.change.is_empty() {
            found.files.push(file.file);
        }
        if file.change.moves() {
            moved.push((file.file, file.change));
        }
    }
    (Displacement(moved.into()), found)
}

/// Each declaration of a file with the names in it, less those that its
/// members have. None if the declarations have no addresses.
fn by_declaration<'a>(
    names: &'a FileNames,
    tree: &'a Tree,
) -> Option<impl Iterator<Item = (Node<'a>, &'a [super::Use])>> {
    let mut rest = &names.uses[..];
    let mut nodes = tree.declarations()?.peekable();
    Some(std::iter::from_fn(move || {
        let node = nodes.next()?;
        let next = nodes.peek().map_or(u32::MAX, |next| next.index());
        let own;
        (own, rest) = rest.split_at(rest.partition_point(|u| u.at < next));
        Some((node, own))
    }))
}

/// The declarations of the second tree that the first has too in which a
/// name means something else, each with the first name that does.
fn reinterpreted<'a>(
    names: [&'a FileNames; 2],
    trees: [&'a Tree; 2],
) -> Option<Vec<(Node<'a>, u32)>> {
    let mut found = Vec::new();
    if names[0].uses[..] == names[1].uses[..] {
        return Some(found);
    }
    let mut old = by_declaration(names[0], trees[0])?.peekable();
    for (node, new) in by_declaration(names[1], trees[1])? {
        while old
            .next_if(|(gone, _)| gone.index() < node.index())
            .is_some()
        {}
        let Some((_, old)) = old.next_if(|(old, _)| old.index() == node.index()) else {
            continue;
        };
        let same = old.iter().zip(new).take_while(|(a, b)| a == b).count();
        let rest = old[same..].first().into_iter().chain(new[same..].first());
        if let Some(first) = rest.map(|u| u.at).min() {
            found.push((node, first));
        }
    }
    Some(found)
}

/// Whether every declaration has the ordinal that it had.
fn same_ordinals(old: &Parsed, new: &Parsed, change: &Change) -> bool {
    match (&old.ordinals, &new.ordinals) {
        (None, None) => true,
        (Some(old), Some(new)) => {
            old.len() == new.len()
                && old.iter().zip(new.iter()).all(|(&(a, m), &(b, n))| {
                    m == n && change.span(Span::at(a)) == Some(Span::at(b))
                })
        }
        _ => false,
    }
}

/// The file of the world for a revision of what it was made from. What
/// derives added stands after the text as before.
fn revise(
    file: &super::File,
    old: &Source,
    new: &Source,
    change: &Change,
    module_len: Option<u32>,
) -> Option<super::File> {
    let mut next = super::File {
        text: new.text.clone(),
        parsed: new.parsed.clone(),
        ..file.clone()
    };
    if let Some(expansion) = &file.expansion {
        let (from, to) = (old.text.len() as u32, new.text.len() as u32);
        let root = file.parsed.tree.root();
        // Reproduce the boundary between compiler derives and the
        // module macro batch. Their addressing schemes are different.
        let end = file.text.len() as u32;
        let split = end.checked_sub(module_len.unwrap_or(0))?;
        if split < from {
            return None;
        }
        for (range, generated) in [(from..split, false), (split..end, true)] {
            if range.is_empty() {
                continue;
            }
            let mut suffix = Assembly::new(root);
            let added = root.children().filter(|n| range.contains(&n.span().start));
            suffix.copy(&file.text, range.clone(), added);
            let (tree, text, _) = suffix.finish();
            let offset = next.text.len() as u32;
            if generated {
                next.parsed.tree.append_generated(&tree, offset);
            } else {
                next.parsed.tree.append_items(&tree, offset);
            }
            next.text.extend(|whole| whole.push_str(&text));
        }
        let moved = |span: Span| Span::new(span.start - from + to, span.end - from + to);
        let origins = expansion.origins.iter().map(|origin| {
            Some(proverb_syntax::Origin {
                generated: moved(origin.generated),
                at: change.span(origin.at)?,
                what: origin.what.clone(),
            })
        });
        next.expansion = Some(Expansion {
            written: to,
            origins: origins.collect::<Option<_>>()?,
        });
    }
    Some(next)
}

/// Put what the changed functions of a file hold now where their rows were.
fn replace<T>(
    rows: &mut Vec<T>,
    tree: &Tree,
    bodies: &[(u32, Span)],
    new: Vec<T>,
    at: impl Fn(&T) -> u32,
) {
    let mut new = new.into_iter().peekable();
    for &(start, _) in bodies {
        // Its nodes before the edit can go on past those it has now.
        let end = tree.node(start).declaration_limit();
        let from = rows.partition_point(|row| at(row) < start);
        let to = rows.partition_point(|row| at(row) < end);
        let inside = std::iter::from_fn(|| new.next_if(|row| at(row) < end));
        rows.splice(from..to, inside);
    }
}

/// The names of the changed files, the unused trait imports, and how many
/// names use each import. None if a changed body has an error, or decides
/// whether an import outside it is used.
fn names(
    resolved: &Resolved,
    revisions: &[(FileId, Revision)],
    import_uses: &[u32],
) -> Option<(Vec<Names>, Vec<TraitImport>, Vec<u32>)> {
    let mut uses = import_uses.to_vec();
    let mut trait_imports = resolved.trait_imports.clone();
    let mut all = Vec::new();
    for (id, revision) in revisions {
        let tree = &resolved.world.file(*id).parsed.tree;
        let old = &resolved.files[id.0 as usize];
        let mut found = FileNames::default();
        for &(at, _) in &revision.bodies {
            let (_, parents) = tree.function_at(tree.node(at).span().start)?;
            let owner = parents.map_or(at, |parents| parents[0]);
            let names = resolve::function(&resolved.world, *id, owner, at);
            if names.diags.iter().any(|d| !d.is_warning()) || !names.local_functions.is_empty() {
                return None;
            }
            found.uses.edit().extend(names.uses.iter().copied());
            found.diags.extend(names.diags);
            found.block_traits.extend(names.block_traits);
            found.owned_assumptions.extend(names.owned_assumptions);
            found.used_imports.extend(names.used_imports);
            found.import_uses.extend(names.import_uses);
            found.trait_imports.extend(names.trait_imports);
        }
        // What stood in a function that changed is gone. The rest moved.
        let gone = |span: Span| {
            let n = (revision.bodies).partition_point(|(_, body)| body.start <= span.start);
            n > 0 && span.end <= revision.bodies[n - 1].1.end
        };
        let owned = |at: u32| {
            let n = revision.bodies.partition_point(|(body, _)| *body <= at);
            n > 0 && at < tree.node(revision.bodies[n - 1].0).declaration_limit()
        };
        // Diagnostics stand in the order of the text.
        let kept = (old.diags.iter().filter(|d| !gone(d.primary.span)))
            .map(|d| d.moved(|span| revision.change.span(span)));
        let mut diags = kept.collect::<Option<Vec<_>>>()?;
        diags.extend(found.diags);
        diags.sort_by_key(|d| d.primary.span.start);
        let mut block_traits = (old.block_traits.iter().filter(|(block, _)| !gone(*block)))
            .map(|(block, traits)| Some((revision.change.span(*block)?, traits.clone())))
            .collect::<Option<Vec<_>>>()?;
        block_traits.extend(found.block_traits);
        let imports = |rows: &[(u32, usize)], new: Vec<(u32, usize)>| {
            let kept = rows.iter().copied().filter(|(at, _)| !owned(*at));
            kept.chain(new).collect::<Vec<_>>()
        };
        for &(_, leaf) in old.used_imports.iter().filter(|(at, _)| owned(*at)) {
            uses[leaf] -= 1;
        }
        for &(_, leaf) in &found.used_imports {
            uses[leaf] += 1;
        }
        let assumptions = (old.owned_assumptions.iter()).filter(|a| !owned(a.expression));
        all.push(Names {
            diags,
            block_traits,
            owned_assumptions: assumptions
                .copied()
                .chain(found.owned_assumptions)
                .collect(),
            used_imports: imports(&old.used_imports, found.used_imports),
            import_uses: imports(&old.import_uses, found.import_uses),
            uses: found.uses.to_vec(),
        });
        // An import of a whole module comes before those in blocks, which
        // stand in the order of their files and functions.
        let mut imports = Vec::new();
        for import in trait_imports {
            if import.file != *id {
                imports.push(import);
                continue;
            }
            if import.within.is_some_and(gone) {
                continue;
            }
            let within = match import.within {
                Some(block) => Some(revision.change.span(block)?),
                None => None,
            };
            imports.push(TraitImport {
                within,
                warning: import.warning.moved(|span| revision.change.span(span))?,
                ..import
            });
        }
        for import in found.trait_imports {
            let start = |import: &TraitImport| import.within.map(|block| block.start);
            let before = |other: &TraitImport| {
                other.within.is_none()
                    || (other.file.0, start(other)) < (import.file.0, start(&import))
            };
            imports.insert(imports.partition_point(before), import);
        }
        trait_imports = imports;
    }
    // Whether an import is used is reported where it is written.
    let watched = &resolved.world.imports.watched;
    let same = |(i, watched): (usize, &bool)| !watched || (uses[i] == 0) == (import_uses[i] == 0);
    (watched.iter().enumerate())
        .all(same)
        .then_some((all, trait_imports, uses))
}
