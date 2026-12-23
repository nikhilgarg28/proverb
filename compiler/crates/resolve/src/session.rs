//! A live organized target. While its files keep the same declarations,
//! an edit resolves only the functions it changed: every other name still
//! means what it did, and only moved.

use super::{
    CrateEdges, FileId, FileNames, PackageSource, Parsed, Resolved, StdPrefix, TraitImport,
    organization::ModuleInput, resolve,
};
use proverb_syntax::{Change, Expansion, SourceText, Span, Tree, expansion::Assembly};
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

/// Bounded change history. Retain the previous identity, never the
/// previous syntax or the chain of earlier revisions.
#[derive(Clone)]
pub struct BodyRevision {
    movement: Option<(DeclarationEpoch, Displacement)>,
    id: Arc<()>,
    parent: Option<Arc<()>>,
    edits: Arc<[(FileId, u32)]>,
}

impl BodyRevision {
    fn new() -> Self {
        Self {
            movement: None,
            id: Arc::new(()),
            parent: None,
            edits: Arc::default(),
        }
    }

    pub fn displacement(&self, from: &DeclarationEpoch) -> Option<&Displacement> {
        let (epoch, change) = self.movement.as_ref()?;
        epoch.same(from).then_some(change)
    }

    /// Where the positions of the previous revision stand, if any moved.
    pub fn movement(&self) -> Option<&Displacement> {
        self.movement.as_ref().map(|(_, change)| change)
    }

    /// The functions whose bodies are not those of the previous revision.
    pub fn changes_since(&self, previous: &Self) -> Option<&[(FileId, u32)]> {
        Arc::ptr_eq(self.parent.as_ref()?, &previous.id).then_some(&self.edits)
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
    /// them afresh does.
    fn assert_same(&self, first: usize, fresh: &Self) {
        let traits = |names: &FileNames| -> Vec<(Span, Vec<u32>)> {
            let sorted = |ids: &proverb_syntax::hash::FastSet<super::ItemId>| {
                let mut ids: Vec<_> = ids.iter().map(|id| id.0).collect();
                ids.sort_unstable();
                ids
            };
            (names.block_traits.iter())
                .map(|(at, ids)| (*at, sorted(ids)))
                .collect()
        };
        // An edit puts the uses in its functions after the others.
        let imported = |uses: &[(u32, usize)]| {
            let mut uses = uses.to_vec();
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
            let (names, new) = (&self.files[i], &fresh.files[i]);
            assert_eq!(names.uses[..], new.uses[..], "{}", file.path);
            assert_eq!(names.diags, new.diags, "{}", file.path);
            assert_eq!(traits(names), traits(new), "{}", file.path);
            assert_eq!(names.local_functions, new.local_functions, "{}", file.path);
            assert_eq!(
                names.owned_assumptions, new.owned_assumptions,
                "{}",
                file.path
            );
            for (uses, new) in [
                (&names.used_imports, &new.used_imports),
                (&names.import_uses, &new.import_uses),
            ] {
                assert_eq!(imported(uses), imported(new), "{}", file.path);
            }
        }
        let imports = |resolved: &Self| -> Vec<_> {
            (resolved.trait_imports.iter())
                .map(|i| (i.file.0, i.within, i.trait_id.0, i.warning.clone()))
                .collect()
        };
        assert_eq!(imports(self), imports(fresh));
        assert_eq!(self.world.items.len(), fresh.world.items.len());
        for (item, new) in self.world.items.iter().zip(fresh.world.items.iter()) {
            assert_eq!(
                (
                    &item.name,
                    item.file.0,
                    item.node,
                    item.name_span,
                    &item.variants
                ),
                (
                    &new.name,
                    new.file.0,
                    new.node,
                    new.name_span,
                    &new.variants
                )
            );
        }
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

struct Inputs {
    packages: Vec<(String, String, usize)>,
    modules: Vec<Option<ModuleInput>>,
    edges: Vec<CrateEdges>,
}

impl Inputs {
    fn same_places(&self, other: &Self) -> bool {
        self.packages == other.packages
            && self.edges == other.edges
            && self.modules.len() == other.modules.len()
            && (self.modules.iter().zip(&other.modules)).all(|pair| match pair {
                (Some(a), Some(b)) => a.same_place(b),
                (a, b) => a.is_none() && b.is_none(),
            })
    }
}

/// A file as it was given, before derives add to it, with the addresses
/// it has in the world.
struct Source {
    path: String,
    text: SourceText,
    parsed: Parsed,
}

struct Snapshot {
    /// Where the declaration of each item stood when `resolved` was new.
    anchors: Arc<Vec<u32>>,
    prefix: Arc<()>,
    inputs: Inputs,
    sources: Vec<Source>,
    /// How many names use each module-level import.
    import_uses: Vec<u32>,
    resolved: Arc<Resolved>,
}

impl ResolutionSession {
    /// Give the files of the revision resolved last the addresses that they
    /// have in it, to compare with a resolution that knows nothing of it.
    pub fn address(&self, parsed: &mut [Parsed]) {
        let sources = self.0.as_ref().map_or(&[][..], |last| &last.sources);
        for (i, file) in parsed.iter_mut().enumerate() {
            let source = sources.get(i);
            if source.is_none_or(|s| file.tree.number_as(&s.parsed.tree).is_none()) {
                file.tree.address_functions();
            }
        }
    }

    /// The same organized standard library is fixed by compiler and target.
    pub fn resolve(
        &mut self,
        std: &StdPrefix,
        sources: Vec<PackageSource>,
        parsed: Vec<Parsed>,
        modules: Vec<Option<ModuleInput>>,
        edges: Vec<CrateEdges>,
        threads: usize,
    ) -> (Arc<Resolved>, bool) {
        assert!(sources.iter().all(|s| !s.standard));
        let inputs = Inputs {
            packages: sources
                .iter()
                .map(|s| (s.name.clone(), s.shown_under.clone(), s.files.len()))
                .collect(),
            modules,
            edges,
        };
        let mut given: Vec<_> = sources
            .iter()
            .flat_map(|s| {
                s.files
                    .iter()
                    .map(move |(path, text)| (&s.shown_under, path, text))
            })
            .zip(parsed)
            .map(|((under, path, text), parsed)| Source {
                path: match under.as_str() {
                    "" => path.clone(),
                    under => format!("{under}/{path}"),
                },
                text: text.clone(),
                parsed,
            })
            .collect();
        let live = self
            .0
            .as_mut()
            .filter(|s| Arc::ptr_eq(&std.identity, &s.prefix));
        let followed = live.and_then(|snapshot| snapshot.follow(&inputs, &mut given));
        for file in &mut given {
            file.parsed.tree.address_functions();
        }
        let whole = || {
            let parsed = given.iter().map(|file| file.parsed.clone()).collect();
            let (modules, edges) = (inputs.modules.clone(), inputs.edges.clone());
            super::resolve_organized_beside(std, sources, parsed, modules, edges, threads)
        };
        if followed.is_some() {
            let snapshot = self.0.as_mut().expect("the snapshot that was followed");
            if cfg!(debug_assertions) {
                let first = snapshot.resolved.world.files.len() - given.len();
                snapshot.resolved.assert_same(first, &whole());
            }
            snapshot.sources = given;
            snapshot.inputs = inputs;
            return (snapshot.resolved.clone(), true);
        }
        let mut resolved = whole();
        let clean = (resolved.world.files.iter().zip(&resolved.files))
            .skip(resolved.world.files.len() - given.len())
            .all(|(file, names)| {
                file.parsed.diags.is_empty() && names.diags.iter().all(|d| d.is_warning())
            });
        if clean {
            resolved.revision = Some(BodyRevision::new());
            resolved.epoch = Some(DeclarationEpoch(Arc::new(())));
        }
        let resolved = Arc::new(resolved);
        self.0 = clean.then(|| {
            let world = &resolved.world;
            let mut import_uses = vec![0; world.imports.watched.len()];
            for &(_, leaf) in resolved.files.iter().flat_map(|names| &names.used_imports) {
                import_uses[leaf] += 1;
            }
            let start = |item: &super::Item| {
                let tree = &world.file(item.file).parsed.tree;
                tree.node(item.node).span().start
            };
            Snapshot {
                anchors: Arc::new(world.items.iter().map(start).collect()),
                prefix: std.identity.clone(),
                inputs,
                sources: given,
                import_uses,
                resolved: resolved.clone(),
            }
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
    /// Advance to the revision `given`. None, with nothing changed, if the
    /// declarations are not the same, or if a changed body changes what is
    /// reported somewhere else. The trees of the files that could be
    /// followed so far are numbered as before in either case.
    fn follow(&mut self, inputs: &Inputs, given: &mut [Source]) -> Option<()> {
        if !self.inputs.same_places(inputs) || self.sources.len() != given.len() {
            return None;
        }
        let first = self.resolved.world.files.len() - given.len();
        // Follow every file, so that all that can keep their addresses do.
        let follow = |old: &Source, new: &mut Source| {
            let change = (new.parsed.tree).follow(&old.parsed.tree, &old.text, &new.text)?;
            (old.path == new.path
                && new.parsed.diags.is_empty()
                && same_ordinals(&old.parsed, &new.parsed, &change))
            .then_some(change)
        };
        let changes: Vec<_> = (self.sources.iter().zip(given.iter_mut()))
            .map(|(old, new)| follow(old, new))
            .collect();
        let changes = changes.into_iter().collect::<Option<Vec<_>>>()?;
        let resolved = Arc::get_mut(&mut self.resolved)?;
        let mut revisions = Vec::new();
        let expanded = (resolved.world.files[first..].iter()).any(|f| f.expansion.is_some());
        for (i, change) in changes.into_iter().enumerate() {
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
                    file: revise(file, old, new, &change)?,
                    bodies: change.bodies().iter().map(stood).collect(),
                    change,
                },
            ));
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
        resolved.world.place_modules(first, &inputs.modules);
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
            edits: (revisions.iter())
                .flat_map(|(id, r)| r.bodies.iter().map(|&(at, _)| (*id, at)))
                .collect(),
        });
        Some(())
    }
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
fn revise(file: &super::File, old: &Source, new: &Source, change: &Change) -> Option<super::File> {
    let mut next = super::File {
        text: new.text.clone(),
        parsed: new.parsed.clone(),
        ..file.clone()
    };
    if let Some(expansion) = &file.expansion {
        let (from, to) = (old.text.len() as u32, new.text.len() as u32);
        let root = file.parsed.tree.root();
        let mut suffix = Assembly::new(root);
        let added = root.children().filter(|n| n.span().start >= from);
        suffix.copy(&file.text, from..file.text.len() as u32, added);
        let (tree, text, _) = suffix.finish();
        next.parsed.tree.append_items(&tree, to);
        next.text.extend(|whole| whole.push_str(&text));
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
