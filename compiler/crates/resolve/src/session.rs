//! A live organized target. While its files keep the same declarations,
//! an edit resolves only the functions it changed: every other name still
//! means what it did, and only moved. An edit to a declaration resolves
//! every name again, but each declaration that is still there keeps its
//! address and each item its number, so that what later stages know of the
//! others stays true.

use super::{
    CrateEdges, Def, FileId, FileNames, PackageSource, Parsed, Resolved, StdPrefix, TraitImport,
    organization::ModuleInput, resolve,
};
use proverb_syntax::{Change, Expansion, Kind, Node, SourceText, Span, Tree, expansion::Assembly};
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
            edits: Arc::default(),
            declarations: None,
        }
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
            assert_eq!(uses(self, i), uses(fresh, i), "{}", file.path);
            assert_eq!(traits(self, i), traits(fresh, i), "{}", file.path);
            let (names, new) = (&self.files[i], &fresh.files[i]);
            assert_eq!(names.diags, new.diags, "{}", file.path);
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
        let last = self.0.as_mut();
        let mut last = last.filter(|s| Arc::ptr_eq(&std.identity, &s.prefix));
        let changes = last.as_ref().and_then(|s| s.compare(&inputs, &mut given));
        let followed = match (&mut last, &changes) {
            (Some(last), Some(changes)) => last.advance(&inputs, &given, changes).is_some(),
            _ => false,
        };
        for file in &mut given {
            file.parsed.tree.address_functions();
        }
        let whole = |last: Option<&super::World>| {
            let parsed = given.iter().map(|file| file.parsed.clone()).collect();
            let (modules, edges) = (inputs.modules.clone(), inputs.edges.clone());
            super::resolve_after(std, sources.clone(), parsed, modules, edges, threads, last)
        };
        if let Some(snapshot) = last.as_mut().filter(|_| followed) {
            if cfg!(debug_assertions) {
                let first = snapshot.resolved.world.files.len() - given.len();
                snapshot.resolved.assert_same(first, &whole(None));
            }
            snapshot.sources = given;
            snapshot.inputs = inputs;
            return (snapshot.resolved.clone(), true);
        }
        // Items that are gone leave their numbers behind. When there are
        // more of these than of the others, start again.
        let last = last.filter(|last| {
            let items = &last.resolved.world.items;
            items.len() < 2 * items.iter().count()
        });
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
        for (id, item) in world.items.iter() {
            let tree = &world.file(item.file).parsed.tree;
            anchors[id.0 as usize] = tree.node(item.node).span().start;
        }
        self.0 = Some(Snapshot {
            anchors: Arc::new(anchors),
            prefix: std.identity.clone(),
            inputs,
            sources: given,
            import_uses,
            resolved: resolved.clone(),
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
    /// Give the declarations of `given` the addresses that they have here,
    /// and tell what changed in each file. None if these are other files.
    fn compare(&self, inputs: &Inputs, given: &mut [Source]) -> Option<Vec<Change>> {
        if !self.inputs.same_places(inputs) || self.sources.len() != given.len() {
            return None;
        }
        (self.sources.iter().zip(given))
            .map(|(old, new)| {
                let change = (new.parsed.tree).follow(&old.parsed.tree, &old.text, &new.text)?;
                (old.path == new.path).then_some(change)
            })
            .collect()
    }

    /// What `next` changed: the declarations that differ in the text, and
    /// those in which a name means something else. Both number the
    /// declarations and the items that they share alike.
    fn revision(&self, next: &Resolved) -> Option<BodyRevision> {
        let first = next.world.files.len() - self.sources.len();
        let mut found = Declarations::default();
        let mut moved = Vec::new();
        for i in first..next.world.files.len() {
            let id = FileId(i as u32);
            let (old, new) = (self.resolved.world.file(id), next.world.file(id));
            let tree = &new.parsed.tree;
            let change = tree.change_from(&old.parsed.tree, [&old.text, &new.text])?;
            let named = |list: &[u32]| list.iter().map(|&at| (id, at)).collect::<Vec<_>>();
            found.added.extend(named(change.added()));
            found.removed.extend(named(change.removed()));
            let mut changed = change.changed().to_vec();
            let mut bodies = change.bodies().to_vec();
            let names = [&self.resolved.files[i], &next.files[i]];
            for (node, first) in reinterpreted(names, [&old.parsed.tree, tree])? {
                let at = node.index();
                let body = node.child(Kind::Block).map(|body| body.index());
                if change.changed().binary_search(&at).is_ok() {
                } else if node.kind() != Kind::FnItem || body.is_none_or(|body| first < body) {
                    bodies.retain(|body| *body != at);
                    changed.push(at);
                } else if change.bodies().binary_search(&at).is_err() {
                    bodies.push(at);
                }
            }
            changed.sort_unstable();
            bodies.sort_unstable();
            found.changed.extend(named(&changed));
            found.bodies.extend(named(&bodies));
            if !change.is_empty() {
                found.files.push(id);
            }
            if change.moves() {
                moved.push((id, change));
            }
        }
        let epoch = self.resolved.epoch.clone()?;
        Some(BodyRevision {
            movement: Some((epoch, Displacement(moved.into()))),
            id: Arc::new(()),
            parent: self.resolved.revision.as_ref().map(|r| r.id.clone()),
            edits: Arc::default(),
            declarations: Some(Arc::new(found)),
        })
    }

    /// Advance to the revision `given`. None, with nothing changed, if the
    /// declarations are not the same, or if a changed body changes what is
    /// reported somewhere else.
    fn advance(&mut self, inputs: &Inputs, given: &[Source], changes: &[Change]) -> Option<()> {
        let same = |((old, new), change): ((&Source, &Source), &Change)| {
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
                    file: revise(file, old, new, change)?,
                    bodies: change.bodies().iter().map(stood).collect(),
                    change: change.clone(),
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
            declarations: None,
        });
        Some(())
    }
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
