//! Follow any edit in place. What an edit can change of the other files is
//! what the names mean that it declares, imports, or no longer does. So the
//! files that it wrote are resolved again, and those that mention such a
//! name, and nothing else is looked at. An edit after which the target has
//! an error is not followed, and leaves everything as it was.

use super::{FileChange, Source};
use crate::imports::{ImportNote, OldScope};
use crate::positions::OldItems;
use crate::{
    File, FileId, FileNames, Item, ItemId, ItemKind, ModuleId, Resolved, Vis, World, codes,
    comparison_derives, exposure, imports, resolve,
};
use proverb_syntax::hash::{FastHasher, FastMap, FastSet};
use proverb_syntax::{Change, Diagnostic, Kind, Node, SourceText, Tree};
use std::hash::Hasher;
use std::sync::Arc;

/// The names in a file that can mean a declaration, by a hash of each. One
/// that stands alone means a declaration of the file's module, or what the
/// module imports. One in a path or an import can be of any module.
#[derive(Default)]
pub(super) struct Mentions {
    alone: Box<[u32]>,
    in_paths: Box<[u32]>,
}

fn hash(name: &str) -> u32 {
    let mut hasher = FastHasher::default();
    hasher.write(name.as_bytes());
    (hasher.finish() >> 32) as u32
}

impl Mentions {
    pub(super) fn of(tree: &Tree, text: &SourceText) -> Self {
        let (mut alone, mut in_paths) = (Vec::new(), Vec::new());
        let mut last = Kind::Eof;
        let mut import_end = 0;
        for node in tree.all() {
            if node.kind() == Kind::UseItem {
                import_end = node.end_index();
            }
            if !node.is_token() {
                continue;
            }
            // what follows a dot is a member
            if node.kind() == Kind::Ident && last != Kind::Dot {
                let path = last == Kind::ColonColon || node.index() < import_end;
                let names = if path { &mut in_paths } else { &mut alone };
                names.push(hash(node.text(text)));
            }
            last = node.kind();
        }
        let set = |mut names: Vec<u32>| {
            names.sort_unstable();
            names.dedup();
            names.into_boxed_slice()
        };
        Self {
            alone: set(alone),
            in_paths: set(in_paths),
        }
    }

    /// Whether the file has this name where it can be one of its own module
    /// (`own`), or of another.
    fn has(&self, name: u32, own: bool) -> bool {
        self.in_paths.binary_search(&name).is_ok() || own && self.alone.binary_search(&name).is_ok()
    }

    /// Those of some names that the file has, by their places in the list,
    /// which has the hash of each, sorted.
    fn among<'n>(&self, names: &'n [(u32, usize)]) -> impl Iterator<Item = usize> + 'n {
        let mut found = Vec::new();
        for own in [&self.in_paths, &self.alone] {
            // Look the fewer ones up among the others.
            if names.len() < own.len() / 16 {
                let has = |name: &&(u32, usize)| own.binary_search(&name.0).is_ok();
                found.extend(names.iter().filter(has).map(|(_, i)| *i));
            } else {
                let mut names = names.iter().peekable();
                for name in own {
                    while names.next_if(|(other, _)| other < name).is_some() {}
                    while let Some((_, i)) = names.next_if(|(other, _)| other == name) {
                        found.push(*i);
                    }
                }
            }
        }
        found.sort_unstable();
        found.dedup();
        found.into_iter()
    }
}

/// Whether one of some names stands in a part of a declaration.
fn mentions(node: Node<'_>, text: &SourceText, one: impl Fn(&str) -> bool) -> bool {
    let mut names = node.subtree().filter(|n| n.kind() == Kind::Ident);
    names.any(|n| one(n.text(text)))
}

/// The parts of a declaration that the resolution of others reads, besides
/// its name: its parameters, what makes it logical, its variants, what an
/// alias stands for, and the names and parameters of the members of a trait.
fn interface<'t>(item: &Item, file: &'t File) -> Vec<Node<'t>> {
    use Kind::{Bounds, Generics, ItemList, PermWord, VariantList};
    let node = file.parsed.tree.node(item.node);
    let member = |member: Node<'t>| [crate::package::name_of(member), member.child(Generics)];
    match item.kind {
        ItemKind::Type => vec![node],
        ItemKind::Interface => (node.child(Generics).into_iter())
            .chain((node.child(ItemList).into_iter()).flat_map(|list| {
                let members = list.children().flat_map(member);
                members.flatten().collect::<Vec<_>>()
            }))
            .collect(),
        _ => (node.children())
            .filter(|part| matches!(part.kind(), Bounds | Generics | PermWord | VariantList))
            .collect(),
    }
}

/// Whether two revisions of an item are the same but for what is written.
fn same_marks(old: &Item, new: &Item) -> bool {
    let marks = |item: &Item| (item.vis, item.constructor, item.unlisted);
    marks(old) == marks(new)
}

/// Whether others see the same of what is written of an item.
fn same_interface(old: (&Item, &File), new: (&Item, &File)) -> bool {
    let shown = |(item, file): (&Item, &File)| {
        let part = |node: Node<'_>| {
            let span = node.span();
            let text = file.text.part(span.start as usize..span.end as usize);
            text.map(|text| text.into_owned())
        };
        interface(item, file)
            .into_iter()
            .map(part)
            .collect::<Vec<_>>()
    };
    let names = |item: &Item| -> Vec<_> { item.variants.iter().map(|(v, _)| v.clone()).collect() };
    names(old.0) == names(new.0) && shown(old) == shown(new)
}

/// A name in the module that it is one of.
type Name = (ModuleId, String);

/// What an entry of the module's names and the entry of all names were.
type OldName = (Name, [Option<Vec<ItemId>>; 2]);

/// The items of some files.
type FileItems = Vec<(usize, Vec<ItemId>)>;

/// The last revision, less what an edit changes in place.
pub(super) struct Last<'a> {
    pub(super) sources: &'a [Arc<Source>],
    pub(super) items: &'a [Vec<ItemId>],
    pub(super) import_uses: &'a [u32],
    pub(super) names: &'a [FileNames],
}

/// An edit while it is followed: what it changed so far, and what stood
/// there before.
pub(super) struct Edit<'a> {
    world: &'a mut World,
    first: usize,
    last: Last<'a>,
    given: &'a [Arc<Source>],
    threads: usize,
    /// Where the declaration of each item stood when its row was written.
    anchors: Arc<Vec<u32>>,
    /// The items of each file with another text.
    items: FileItems,
    /// Whether it changed anything that another package can name.
    public: bool,
    /// The names that can mean something else now, and whether a
    /// declaration that mentions one can pass that on.
    names: FastMap<Name, bool>,
    pending: Vec<Name>,
    /// What the edit takes of each file.
    reached: Vec<Reached>,
    /// The files that were written: those with another text, and those with
    /// derives to expand again.
    written: Vec<(FileId, File)>,
    old_items: Option<OldItems>,
    old_names: Vec<OldName>,
    old_scopes: Vec<OldScope>,
    old_imports: (usize, usize),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Reached {
    Nothing,
    /// Its names are resolved again.
    Names,
    /// Its names are, and it was written.
    Text,
}

/// What some names that can mean something else do to a file that has one.
struct Passed {
    /// The names of its module that can mean something else through them, and
    /// whether that can go on.
    names: Vec<(String, bool)>,
    /// Whether a type derives something by one of them.
    derives: bool,
}

/// What stood in the world before an edit.
pub(super) struct Undo {
    written: Vec<(FileId, File)>,
    items: Option<OldItems>,
    names: Vec<OldName>,
    scopes: Vec<OldScope>,
    imports: (usize, usize),
}

/// What stood in the names of a program before those of an edit.
pub(super) struct OldNames {
    files: Vec<(FileId, FileNames)>,
    trait_imports: Vec<crate::TraitImport>,
    watched: Vec<bool>,
}

/// What an edit made of the files that it reached.
#[derive(Default)]
pub(super) struct Found {
    /// Whether one of the files has an error.
    pub(super) has_errors: bool,
    pub(super) names: Vec<(FileId, FileNames)>,
    notes: FastMap<usize, Option<ImportNote>>,
    /// How many names use each import now, where that changed.
    pub(super) import_uses: FastMap<usize, u32>,
}

impl<'a> Edit<'a> {
    pub(super) fn new(
        world: &'a mut World,
        last: Last<'a>,
        given: &'a [Arc<Source>],
        anchors: Arc<Vec<u32>>,
        threads: usize,
    ) -> Self {
        Self {
            first: world.files.len() - given.len(),
            old_imports: world.imports.len(),
            world,
            last,
            given,
            threads,
            anchors,
            items: Vec::new(),
            public: false,
            names: FastMap::default(),
            pending: Vec::new(),
            reached: vec![Reached::Nothing; given.len()],
            written: Vec::new(),
            old_items: None,
            old_names: Vec::new(),
            old_scopes: Vec::new(),
        }
    }

    fn id(&self, i: usize) -> FileId {
        FileId((self.first + i) as u32)
    }

    /// Resolve what the edit reaches. None if something there has an error
    /// that is not in the text or the names of one file.
    pub(super) fn run(&mut self, changes: &[Change]) -> Option<Found> {
        let differs = |i: &usize| {
            // A rewritten text can be the same and stand for another source,
            // which diagnostics show.
            let (old, new) = (&self.last.sources[*i], &self.given[*i]);
            !changes[*i].is_empty() || new.text.map().is_some() && !new.text.same(&old.text)
        };
        // A spec that stands in one file with what was edited says the same
        // as before, in another place.
        let (moved, edited): (Vec<_>, Vec<_>) =
            (0..self.given.len()).filter(differs).partition(|&i| {
                let change = &changes[i];
                let same = change.keeps_declarations() && change.bodies().is_empty();
                same && !self.stands_apart(self.id(i))
            });
        let mut imported = Vec::new();
        for &i in &edited {
            let id = self.id(i);
            let new = &self.given[i];
            // The names that derives bind avoid every name in the text.
            if new.text.contains(comparison_derives::PREFIX)
                || !(self.world.organized_modules).contains_key(&self.world.file(id).module)
                || !self.stands_apart(id)
            {
                return None;
            }
            imported.push(imports::imported_names(self.world, id));
            self.write(i);
        }
        for &i in &moved {
            self.write(i);
        }
        self.declare(&edited, &moved, changes)?;
        let mut other_imports = false;
        for (&i, old) in edited.iter().zip(imported) {
            let id = self.id(i);
            let new = imports::imported_names(self.world, id);
            let differ = (old
                .iter()
                .filter(|import| new.binary_search(import).is_err()))
            .chain(
                new.iter()
                    .filter(|import| old.binary_search(import).is_err()),
            );
            for (_, name, public) in differ {
                self.public |= *public;
                other_imports = true;
                self.touch((self.world.file(id).module, name.clone()), true);
            }
        }
        self.spread()?;
        let mut found = Found::default();
        let mut names = FastMap::default();
        let reached = (0..self.given.len()).filter(|&i| self.reached[i] > Reached::Nothing);
        let mut files: Vec<_> = reached.map(|i| self.id(i)).collect();
        self.import(&files, &mut found, &mut names)?;
        let mut expanded = Vec::new();
        for (id, _) in &self.written {
            // The edit has already assigned IDs to the written declarations.
            // A new companion also needs an ID in the module's name table.
            if comparison_derives::expand_file(self.world, *id).is_some() {
                return None;
            }
            let file = self.world.file(*id);
            let given = &self.given[id.0 as usize - self.first].parsed;
            if file.parsed.diags.len() != given.diags.len() {
                return None;
            }
            found.has_errors |= !given.diags.is_empty();
            expanded.extend(file.expansion.is_some().then_some(*id));
        }
        self.import(&expanded, &mut found, &mut names)?;
        while !files.is_empty() {
            self.resolve(&files, &mut found, &mut names)?;
            files = self.used_otherwise(&found);
            if !files.iter().all(|&id| self.stands_apart(id)) {
                return None;
            }
            self.import(&files, &mut found, &mut names)?;
        }
        if other_imports && !resolve::package_cycles(self.world).is_empty() {
            return None;
        }
        self.exposes_nothing(&found).then_some(found)
    }

    /// Whether a file has no part in a spec. Those rules compare files with
    /// each other, so an edit that reaches one is not followed. Only a file
    /// declared under a spec or an implementation, at any depth, can name
    /// what an implementation declares. If a name in a spec means something
    /// else, the spec's own file is reached.
    fn stands_apart(&self, id: FileId) -> bool {
        let world = &*self.world;
        if world.spec_blocks.is_empty() {
            return true;
        }
        let blocks = |id: FileId| {
            let mut files = world.module(world.file(id).module).files.iter();
            files.any(|file| world.spec_blocks.contains_key(file))
        };
        let declares = |id: &FileId| world.declared_in.get(id).map(|&(parent, _)| parent);
        // Where a module has no implementation, a warning says so in the file
        // that declares it.
        let warned = |d: &Diagnostic| d.code == codes::INCOMPLETE_MODULE;
        !std::iter::successors(Some(id), declares).any(blocks)
            && !self.last.names[id.0 as usize].diags.iter().any(warned)
    }

    /// Put a file as it is written now in its place.
    fn write(&mut self, i: usize) {
        let id = self.id(i);
        let new = &self.given[i];
        let file = &mut self.world.files[id.0 as usize];
        let next = File {
            module: file.module,
            path: file.path.clone(),
            text: new.text.clone(),
            parsed: new.parsed.clone(),
            expansion: None,
            expanded_derives: Box::default(),
        };
        self.written.push((id, std::mem::replace(file, next)));
        self.reached[i] = Reached::Text;
    }

    /// Declare the items of the files with another text. One that is still
    /// there keeps its number, and no other takes the number of one that is
    /// gone. None if two have one name. The items of the `moved` files only
    /// stand somewhere else.
    fn declare(&mut self, edited: &[usize], moved: &[usize], changes: &[Change]) -> Option<()> {
        let world = &*self.world;
        let anchors = Arc::make_mut(&mut self.anchors);
        let mut rows: Vec<(ItemId, Option<Item>)> = Vec::new();
        let mut names = Vec::new();
        let mut touched = Vec::new();
        for (&i, (id, old_file)) in edited.iter().zip(&self.written) {
            let file = world.file(*id);
            let mut ids = Vec::new();
            let mut last = self.last.items[i].iter().copied().peekable();
            let mut gone = |id: ItemId, rows: &mut Vec<_>| {
                let item = world.item(id);
                names.push((item.module, item.name.clone()));
                touched.push((item.vis, item.kind, item.module, item.name.clone()));
                rows.push((id, None));
            };
            let mut added = Vec::new();
            for item in world.declared_items(*id) {
                while let Some(old) = last.next_if(|&id| world.item(id).node < item.node) {
                    gone(old, &mut rows);
                }
                let old = last.next_if(|&id| world.item(id).node == item.node);
                let same = |id: &ItemId| {
                    let old = world.item(*id);
                    (old.kind, &old.name) == (item.kind, &item.name)
                };
                let start = file.parsed.tree.node(item.node).span().start;
                let number = match old {
                    Some(old) if same(&old) => {
                        let before = world.item(old);
                        // A trait's members change on their own.
                        let written = item.kind == ItemKind::Interface
                            || changes[i].changed().binary_search(&item.node).is_ok();
                        if !same_marks(before, &item)
                            || written && !same_interface((before, old_file), (&item, file))
                        {
                            added.push((before.vis, item.kind, item.module, item.name.clone()));
                            added.push((item.vis, item.kind, item.module, item.name.clone()));
                        }
                        anchors[old.0 as usize] = start;
                        old
                    }
                    _ => {
                        if let Some(old) = old {
                            gone(old, &mut rows);
                        }
                        added.push((item.vis, item.kind, item.module, item.name.clone()));
                        anchors.push(start);
                        ItemId(anchors.len() as u32 - 1)
                    }
                };
                ids.push(number);
                rows.push((number, Some(item)));
            }
            for old in last {
                gone(old, &mut rows);
            }
            touched.extend(added);
            self.items.push((i, ids));
        }
        for &i in moved {
            let id = FileId((self.first + i) as u32);
            let tree = &world.file(id).parsed.tree;
            // What an implementation writes again has no item of its own.
            let mut stand = world.declared_items(id).into_iter();
            for &id in &self.last.items[i] {
                let item = stand.find(|item| world.item(id).node == item.node)?;
                anchors[id.0 as usize] = tree.node(item.node).span().start;
                rows.push((id, Some(item)));
            }
        }
        let len = world.items.len();
        let is_new = |id: ItemId| id.0 as usize >= len;
        for (id, row) in &rows {
            if let Some(item) = row.as_ref().filter(|_| is_new(*id)) {
                names.push((item.module, item.name.clone()));
            }
        }
        let gone: FastSet<_> = (rows.iter())
            .filter_map(|(id, row)| row.is_none().then_some(*id))
            .collect();
        let mut new: Vec<_> = (rows.iter())
            .filter_map(|(id, row)| row.is_some().then_some(*id).filter(|id| is_new(*id)))
            .collect();
        let files: Vec<_> = self.written.iter().map(|(id, _)| *id).collect();
        let anchors = &self.anchors;
        self.old_items = Some(self.world.items.revise(&files, rows, anchors));
        let items = &self.world.items;
        new.sort_by(|a, b| items.row(*a).name.cmp(&items.row(*b).name));
        names.sort_unstable_by(|a, b| (a.0.0, &a.1).cmp(&(b.0.0, &b.1)));
        names.dedup();
        for name in names {
            self.rename(name, &gone, &new)?;
        }
        for (vis, kind, module, name) in touched {
            self.public |= vis == Vis::Public;
            self.touch((module, name), resolve::is_type_like(kind));
        }
        Some(())
    }

    /// Take the items that are gone from a name, and give it the new ones.
    /// None if two items of the module have it that cannot. `new` has all
    /// that are new, in the order of their names.
    fn rename(&mut self, name: Name, gone: &FastSet<ItemId>, new: &[ItemId]) -> Option<()> {
        let world = &mut *self.world;
        let (module, text) = (name.0.0 as usize, &name.1);
        let items = &world.items;
        let new = &new[new.partition_point(|&id| items.row(id).name < *text)..];
        let new = &new[..new.partition_point(|&id| items.row(id).name == *text)];
        let revised = |old: Option<&Vec<ItemId>>, own: bool| {
            // Two modules with the name write the entry of all names twice.
            let mut ids = old.cloned().unwrap_or_default();
            ids.retain(|id| !gone.contains(id) && !new.contains(id));
            for &id in new {
                if !own || items.row(id).module == name.0 {
                    let place = |id: ItemId| (items.row(id).file, items.row(id).node);
                    ids.insert(ids.partition_point(|&id_| place(id_) < place(id)), id);
                }
            }
            ids
        };
        let own = revised(world.modules[module].names.get(text), true);
        let all = revised(world.by_name.get(text), false);
        let set = |names: &mut FastMap<String, Vec<ItemId>>, ids: Vec<ItemId>| match ids.len() {
            0 => names.remove(text),
            _ => names.insert(text.clone(), ids),
        };
        let old = [
            set(&mut world.modules[module].names, own),
            set(&mut world.by_name, all),
        ];
        self.old_names.push((name.clone(), old));
        let names = &self.world.module(name.0).names;
        let ids = names.get(&name.1).map_or(&[][..], |ids| ids);
        resolve::clashes(self.world, ids)
            .next()
            .is_none()
            .then_some(())
    }

    /// Note that a name can mean something else now.
    fn touch(&mut self, name: Name, passed_on: bool) {
        let known = self.names.get(&name).copied();
        if known.is_none_or(|known| passed_on && !known) {
            self.names.insert(name.clone(), passed_on);
            self.pending.push(name);
        }
    }

    /// Find the files that a name reaches which can mean something else,
    /// and what else can through them. None if one has a part in a spec.
    fn spread(&mut self) -> Option<()> {
        while !self.pending.is_empty() {
            let names = std::mem::take(&mut self.pending);
            let hashes = names.iter().enumerate();
            let mut hashes: Vec<_> = hashes.map(|(n, (_, text))| (hash(text), n)).collect();
            hashes.sort_unstable();
            // A few are done before another thread has started.
            let threads = if names.len() < 8 { 1 } else { self.threads };
            let edit = &*self;
            let passed = crate::in_parallel(self.given.len(), threads, |i| {
                edit.passes(i, &names, &hashes)
            });
            for (i, passed) in passed.into_iter().enumerate() {
                let Some(passed) = passed else { continue };
                if !self.stands_apart(self.id(i)) {
                    return None;
                }
                let here = self.world.file(self.id(i)).module;
                for (name, on) in passed.names {
                    self.touch((here, name), on);
                }
                if passed.derives && self.reached[i] < Reached::Text {
                    self.write(i);
                }
                self.reached[i] = self.reached[i].max(Reached::Names);
            }
        }
        Some(())
    }

    /// What those of some names do to a file that it has. `hashes` has the
    /// hash of each name with its place, sorted. None if it has none.
    fn passes(&self, i: usize, names: &[Name], hashes: &[(u32, usize)]) -> Option<Passed> {
        let id = self.id(i);
        let file = self.world.file(id);
        let mentioned = &self.given[i].mentions;
        // Whether each can be passed on.
        let mut here: FastMap<&str, bool> = FastMap::default();
        for n in mentioned.among(hashes) {
            let name = &names[n];
            if mentioned.has(hash(&name.1), file.module == name.0) {
                *here.entry(&name.1).or_default() |= self.names[name];
            }
        }
        if here.is_empty() {
            return None;
        }
        let mut through = imports::imported_through(self.world, id, |name| here.get(name).copied());
        if here.values().any(|on| *on) {
            let edited = (self.items).binary_search_by_key(&i, |(edited, _)| *edited);
            let items = edited.map_or(&self.last.items[i], |n| &self.items[n].1);
            let items = items.iter().map(|&id| self.world.items.row(id));
            let goes_on = |name: &str| here.get(name) == Some(&true);
            let mentioned = |item: &&Item| {
                let mut parts = interface(item, file).into_iter();
                parts.any(|part| mentions(part, &file.text, goes_on))
            };
            let items = items.filter(mentioned);
            through.extend(items.map(|item| (item.name.clone(), true)));
        }
        let derives = |node: Node<'_>| {
            let bounds = node.child(Kind::Bounds);
            matches!(node.kind(), Kind::StructItem | Kind::EnumItem)
                && bounds.is_some_and(|b| mentions(b, &file.text, |name| here.contains_key(name)))
        };
        Some(Passed {
            names: through,
            derives: file.parsed.tree.root().children().any(derives),
        })
    }

    /// Resolve the imports of these files.
    fn import(
        &mut self,
        files: &[FileId],
        found: &mut Found,
        names: &mut FastMap<FileId, FileNames>,
    ) -> Option<()> {
        if files.is_empty() {
            return Some(());
        }
        let mut imports = std::mem::take(&mut self.world.imports);
        let revised = imports.revise(self.world, files, &mut self.old_scopes);
        self.world.imports = imports;
        let revised = revised?;
        names.extend(files.iter().copied().zip(revised.files));
        found.notes.extend(revised.notes);
        Some(())
    }

    /// Resolve the names of these files, whose imports are resolved.
    fn resolve(
        &mut self,
        files: &[FileId],
        found: &mut Found,
        imported: &mut FastMap<FileId, FileNames>,
    ) -> Option<()> {
        // A few are done before another thread has started.
        let threads = if files.len() < 8 { 1 } else { self.threads };
        let world = &*self.world;
        let resolved = crate::in_parallel(files.len(), threads, |i| {
            resolve::file(world, files[i], None)
        });
        for (&id, mut names) in files.iter().zip(resolved) {
            let imports = imported.remove(&id)?;
            let uses = names.uses.edit();
            uses.extend(&imports.uses);
            uses.sort_by_key(|use_| use_.at);
            names.used_imports.extend(imports.used_imports);
            names.diags.extend(imports.diags);
            found.has_errors |= names.diags.iter().any(|d| !d.is_warning());
            let old = &self.last.names[id.0 as usize].used_imports;
            let count = |leaf: usize| self.last.import_uses.get(leaf).copied().unwrap_or(0);
            for &(_, leaf) in &names.used_imports {
                *found.import_uses.entry(leaf).or_insert_with(|| count(leaf)) += 1;
            }
            for &(_, leaf) in old {
                *found.import_uses.entry(leaf).or_insert_with(|| count(leaf)) -= 1;
            }
            found.names.push((id, names));
        }
        Some(())
    }

    /// The files not yet resolved again in which an import has got its first
    /// use or lost its last one, which is reported there.
    fn used_otherwise(&mut self, found: &Found) -> Vec<FileId> {
        let mut files = Vec::new();
        let imports = &self.world.imports;
        for (&leaf, &uses) in &found.import_uses {
            let old = self.last.import_uses.get(leaf).copied().unwrap_or(0);
            let (id, _) = imports.places[leaf];
            let Some(i) = (id.0 as usize).checked_sub(self.first) else {
                continue;
            };
            if (old == 0) != (uses == 0) && self.reached[i] == Reached::Nothing {
                self.reached[i] = Reached::Names;
                files.push(id);
            }
        }
        files.sort_unstable();
        files
    }

    /// Whether no declaration exposes a package that it should not.
    fn exposes_nothing(&self, found: &Found) -> bool {
        if !exposure::possible(self.world) {
            return true;
        }
        let new: FastMap<_, _> = found.names.iter().map(|(id, new)| (*id, new)).collect();
        let last = |id: FileId| &self.last.names[id.0 as usize];
        if !self.public && (new.iter()).all(|(id, new)| new.exposes_as(last(*id))) {
            return true;
        }
        let names = |id: FileId| new.get(&id).copied().unwrap_or_else(|| last(id));
        exposure::find(self.world, names).is_empty()
    }

    /// The change of each file that was resolved again. None if it is too
    /// large to tell.
    pub(super) fn changes(&self, found: &Found) -> Option<Vec<FileChange>> {
        let written: FastMap<_, _> = self.written.iter().map(|(id, old)| (*id, old)).collect();
        let names = &found.names;
        let threads = if names.len() < 8 { 1 } else { self.threads };
        let changes = crate::in_parallel(names.len(), threads, |i| {
            let (id, new) = &names[i];
            let file = self.world.file(*id);
            let old = written.get(id).copied().unwrap_or(file);
            let names = [&self.last.names[id.0 as usize], new];
            FileChange::between(*id, [old, file], names)
        });
        changes.into_iter().collect()
    }

    /// The items of each file with another text, and where the declaration
    /// of each item stood when its row was written.
    pub(super) fn finish(self) -> (FileItems, Arc<Vec<u32>>) {
        (self.items, self.anchors)
    }

    /// Leave the edit in the world.
    pub(super) fn keep(self) -> Undo {
        self.take().1
    }

    fn take(self) -> (&'a mut World, Undo) {
        let undo = Undo {
            written: self.written,
            items: self.old_items,
            names: self.old_names,
            scopes: self.old_scopes,
            imports: self.old_imports,
        };
        (self.world, undo)
    }

    /// Put everything back.
    pub(super) fn undo(self) {
        let (world, undo) = self.take();
        undo.restore(world);
    }
}

impl Undo {
    pub(super) fn restore(self, world: &mut World) {
        world.imports.restore(self.scopes, self.imports);
        for ((module, name), [own, all]) in self.names.into_iter().rev() {
            let modules = &mut world.modules[module.0 as usize].names;
            for (names, old) in [(modules, own), (&mut world.by_name, all)] {
                match old {
                    Some(ids) => names.insert(name.clone(), ids),
                    None => names.remove(&name),
                };
            }
        }
        if let Some(items) = self.items {
            world.items.restore(items);
        }
        for (id, file) in self.written {
            world.files[id.0 as usize] = file;
        }
    }
}

impl OldNames {
    pub(super) fn restore(self, resolved: &mut Resolved) {
        for (id, names) in self.files {
            resolved.files[id.0 as usize] = names;
        }
        resolved.trait_imports = self.trait_imports;
        resolved.world.imports.watched = self.watched;
    }
}

impl Found {
    /// What `record` will change.
    pub(super) fn stood(&self, resolved: &Resolved) -> OldNames {
        let old = |id: FileId| (id, resolved.files[id.0 as usize].clone());
        OldNames {
            files: self.names.iter().map(|(id, _)| old(*id)).collect(),
            trait_imports: resolved.trait_imports.clone(),
            watched: resolved.world.imports.watched.clone(),
        }
    }

    /// How many names use each import now, where `before` says it of the
    /// last revision and there are `imports` of them.
    pub(super) fn uses(&self, before: &[u32], imports: usize) -> Vec<u32> {
        let mut all = before.to_vec();
        all.resize(imports, 0);
        for (&leaf, &uses) in &self.import_uses {
            all[leaf] = uses;
        }
        all
    }

    /// Write the names of the files that were resolved again, with a warning
    /// for each import that nothing uses.
    pub(super) fn record(self, resolved: &mut Resolved, first: usize, import_uses: &[u32]) {
        let imports = &mut resolved.world.imports;
        imports.watched.resize(imports.places.len(), false);
        let mut unused = Vec::new();
        for (leaf, note) in self.notes {
            imports.watched[leaf] = note.is_some();
            unused.extend(note.filter(|_| import_uses[leaf] == 0));
        }
        unused.sort_by_key(ImportNote::place);
        let own = |id: FileId| (id.0 as usize).checked_sub(first);
        let mut reached = vec![false; resolved.files.len() - first];
        for (id, _) in &self.names {
            reached[own(*id).expect("a file of the target")] = true;
        }
        let mut traits = std::mem::take(&mut resolved.trait_imports);
        traits.retain(|import| own(import.file).is_none_or(|i| !reached[i]));
        for (id, names) in self.names {
            resolved.files[id.0 as usize] = names;
        }
        for note in unused {
            let diags = &mut resolved.files[note.file.0 as usize].diags;
            note.report(&resolved.world, None, diags, &mut traits);
        }
        let files = &resolved.world.files[first..];
        let names = resolved.files[first..].iter_mut().zip(files).zip(reached);
        for ((names, file), _) in names.filter(|(_, reached)| *reached) {
            traits.append(&mut names.trait_imports);
            (names.diags).extend(file.parsed.diags.iter().cloned());
            (names.diags).sort_by_key(|d| d.primary.span.start);
        }
        // those of the libraries, then of modules, then of blocks
        traits.sort_by_key(|import| match own(import.file) {
            Some(i) => (true, import.within.is_some(), i),
            None => (false, false, 0),
        });
        resolved.trait_imports = traits;
    }
}
