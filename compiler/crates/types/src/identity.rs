//! Path-based identities of declarations (RFC 0056, Identities).
//!
//! A stored result is filed under its item's identity, and names every
//! declaration it refers to by identity, so that numbering (`ItemId`,
//! `FnId`, `ImplId`, node indices) never reaches a stored result. An
//! identity hashes the package, the module path, the file, and the chain of
//! enclosing declarations, each by its kind, its head and its ordinal among
//! the siblings with the same kind and head (`proverb_syntax::identity`).

use crate::ty::FastMap;
use blake3::Hasher;
use proverb_resolve::{FileId, ItemId, World};
use proverb_syntax::identity::{head, ordinal, ordinals};
use proverb_syntax::{Kind, Node};
use std::sync::Arc;

pub type Identity = [u8; 32];

fn encode_mark(s: Identity) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut text = String::with_capacity(s.len() * 2);
    for byte in s {
        text.push(HEX[(byte >> 4) as usize] as char);
        text.push(HEX[(byte & 15) as usize] as char);
    }
    text
}

/// The identity of every declaration of every file, by file and node.
#[derive(Default, Clone)]
pub struct Identities {
    // Exactly one complete library and a disjoint suffix of client files.
    // Reverse lookups search the suffix first to preserve insertion order.
    base: Arc<Index>,
    own: Index,
}

#[derive(serde::Serialize, serde::Deserialize, Default, Clone)]
pub(crate) struct Index {
    files: Vec<FastMap<u32, Identity>>,
    /// each file's own identity: its package, module path and path
    roots: Vec<Identity>,
    /// the declarations written at the top of a file, each by its module
    /// rather than its file, where no other declaration of the module
    /// shares that identity
    by_module: FastMap<(FileId, u32), Identity>,
    /// where each identity is declared now
    located: FastMap<Identity, (FileId, u32)>,
    /// the item declared at a file's node
    items: FastMap<(FileId, u32), ItemId>,
    /// each file by its identity
    file_at: FastMap<Identity, FileId>,
    /// each item's identity, by item
    by_item: Vec<Option<Identity>>,
}

impl Identities {
    /// Seal the complete standard library before building any client.
    pub(crate) fn freeze(&mut self) {
        assert!(self.base.files.is_empty());
        self.base = Arc::new(std::mem::take(&mut self.own));
    }

    pub(crate) fn library(&self) -> &Index {
        assert!(self.own.files.is_empty());
        &self.base
    }

    pub(crate) fn from_library(index: Index) -> Self {
        Self {
            base: Arc::new(index),
            own: Index::default(),
        }
    }

    /// Number of shared library items and client items in this index.
    pub fn item_counts(&self) -> (usize, usize) {
        (self.base.by_item.len(), self.own.by_item.len())
    }

    fn file_index(&self, file: FileId) -> (&Index, usize) {
        let n = file.0 as usize;
        match n.checked_sub(self.base.files.len()) {
            None => (&self.base, n),
            Some(local) => (&self.own, local),
        }
    }

    pub fn new(world: &World, threads: usize) -> Self {
        let mut out = Self::default();
        out.extend(world, threads);
        out
    }

    /// Add the files of `world` after those already here, which keep
    /// theirs: a prefix of the world, as the standard library is, is not
    /// walked again.
    pub fn extend(&mut self, world: &World, threads: usize) {
        let from = self.base.files.len() + self.own.files.len();
        let mut unique = Unique::default();
        let mut unloaded = FastMap::default();
        let files = &world.files[from..];
        let mut roots = Vec::with_capacity(files.len());
        for (local, file) in files.iter().enumerate() {
            let module = world.module(file.module);
            let package = &world.packages[module.package.0 as usize].name;
            // the file by its name alone: the path it was read from
            // differs between machines and between the ways the standard
            // library is found, and a module's files have distinct names
            let name = std::path::Path::new(&file.path)
                .file_name()
                .map_or(file.path.clone(), |name| {
                    name.to_string_lossy().into_owned()
                });
            let mut hash = Hasher::new();
            for part in std::iter::once(package)
                .chain(&module.path)
                .chain(std::iter::once(&name))
            {
                hash.update(&(part.len() as u64).to_le_bytes());
                hash.update(part.as_bytes());
            }
            // A module's spec and implementation blocks can be written in
            // one file (`mod.spec`): each is a file of its own, by its
            // kind. A block that is not loaded has no declarations, and is
            // told apart by how many like it are declared before.
            let id = FileId((from + local) as u32);
            if let Some(block) = world.spec_blocks.get(&id) {
                let kind: u8 = match block.kind {
                    proverb_resolve::organization::BlockKind::Spec => 1,
                    proverb_resolve::organization::BlockKind::Implementation => 2,
                };
                hash.update(&[kind]);
                if block.unloaded.is_some() {
                    let before = unloaded.entry(*hash.finalize().as_bytes()).or_insert(0u64);
                    hash.update(&before.to_le_bytes());
                    *before += 1;
                }
            }
            let mut module_hash = Hasher::new();
            for part in std::iter::once(package).chain(&module.path) {
                module_hash.update(&(part.len() as u64).to_le_bytes());
                module_hash.update(part.as_bytes());
            }
            roots.push([
                *hash.finalize().as_bytes(),
                *module_hash.finalize().as_bytes(),
            ]);
        }
        let indexed = proverb_resolve::in_parallel(files.len(), threads, |i| {
            FileIndex::of(&files[i], roots[i])
        });
        for (local, (index, [root, _])) in indexed.into_iter().zip(roots).enumerate() {
            let id = FileId((from + local) as u32);
            unique.add(id, index.tops);
            let map = index.map;
            self.own
                .located
                .extend(map.iter().map(|(&node, &identity)| (identity, (id, node))));
            self.own.files.push(map);
            self.own.file_at.insert(root, id);
            self.own.roots.push(root);
        }
        // The prefix contains only complete modules. If two siblings
        // have the same module identity, both keep their file identities.
        self.own.by_module.extend(unique.found());
        let (shared, local) = self.item_counts();
        let known = shared + local;
        self.own.items.reserve(world.items.len() - known);
        self.own.by_item.reserve(world.items.len() - known);
        self.number_items(world);
    }

    /// Go on to a revision of some client files, in which each declaration
    /// that is still there has its node. Tells the declarations that are
    /// gone, those that are new, and those that are told apart from others
    /// by something else now.
    pub(crate) fn revise(
        &mut self,
        world: &World,
        files: &[FileId],
        threads: usize,
    ) -> Vec<IdentityChange> {
        let found = proverb_resolve::in_parallel(files.len(), threads, |i| {
            let id = files[i];
            let local = id.0 as usize - self.base.files.len();
            let file = world.file(id);
            let mut module = Hasher::new();
            let place = world.module(file.module);
            let package = &world.packages[place.package.0 as usize].name;
            for part in std::iter::once(package).chain(&place.path) {
                module.update(&(part.len() as u64).to_le_bytes());
                module.update(part.as_bytes());
            }
            let roots = [self.own.roots[local], *module.finalize().as_bytes()];
            let index = FileIndex::of(file, roots);
            let (before, map) = (&self.own.files[local], &index.map);
            let mut changes = Vec::new();
            for (&node, &identity) in before {
                if map.get(&node) != Some(&identity) {
                    let item = self.own.items.get(&(id, node)).copied();
                    changes.push(IdentityChange {
                        at: (id, node),
                        before: Some((identity, item)),
                        now: map.get(&node).copied(),
                    });
                }
            }
            for (&node, &identity) in map {
                if !before.contains_key(&node) {
                    changes.push(IdentityChange {
                        at: (id, node),
                        before: None,
                        now: Some(identity),
                    });
                }
            }
            (local, index, changes)
        });
        let mut changes = Vec::new();
        let mut unique = Unique::default();
        for (&id, (local, index, found)) in files.iter().zip(found) {
            unique.add(id, index.tops);
            self.own.files[local] = index.map;
            changes.extend(found);
        }
        changes.sort_unstable_by_key(|change| (change.at.0.0, change.at.1));
        for change in &changes {
            if let Some((identity, item)) = change.before {
                self.own.located.remove(&identity);
                self.own.by_module.remove(&change.at);
                if let Some(item) = item {
                    let row = item.0 as usize - self.base.by_item.len();
                    self.own.by_item[row] = change.now;
                    if change.now.is_none() {
                        self.own.items.remove(&change.at);
                    }
                }
            }
        }
        for change in &changes {
            if let Some(identity) = change.now {
                self.own.located.insert(identity, change.at);
            }
        }
        // Resolution refuses two declarations of one name in a module, and
        // the caller goes on only from those that have a name.
        for (at, identity) in unique.found() {
            if changes
                .binary_search_by_key(&(at.0.0, at.1), |c| (c.at.0.0, c.at.1))
                .is_ok()
            {
                self.own.by_module.insert(at, identity);
            }
        }
        self.number_items(world);
        changes
    }

    /// Take in the items of `world` numbered after those already here.
    fn number_items(&mut self, world: &World) {
        let (shared, local) = self.item_counts();
        for (id, item) in world.items.iter_from(shared + local) {
            self.own.items.insert((item.file, item.node), id);
            let identity = self.of(item.file, item.node);
            self.own.by_item.resize(id.0 as usize - shared, None);
            self.own.by_item.push(identity);
        }
    }

    /// What tells apart declarations that share a written name, such as
    /// two functions of one name in different blocks. Marks are part of
    /// semantic paths, including the symbols used by native code. Keep
    /// the whole identity independent of the other declarations present.
    pub fn mark(&self, file: FileId, node: u32) -> String {
        let identity = self
            .of(file, node)
            .expect("every declaration has an identity");
        encode_mark(identity)
    }

    /// The mark of a declaration written at the top of a file, by its
    /// module rather than its file, so that it stays when the declaration
    /// moves to another file of the module (the standard library's
    /// integer implementations are one generated file or one file per
    /// type). Declarations nested deeper take [`Identities::mark`].
    pub fn module_mark(&self, file: FileId, node: u32) -> String {
        let identity = match self.file_index(file).0.by_module.get(&(file, node)) {
            Some(identity) => *identity,
            None => self
                .of(file, node)
                .expect("every declaration has an identity"),
        };
        encode_mark(identity)
    }

    /// Where the declaration with this identity is now, if it exists.
    pub fn locate(&self, identity: &Identity) -> Option<(FileId, u32)> {
        self.own
            .located
            .get(identity)
            .or_else(|| self.base.located.get(identity))
            .copied()
    }

    /// The identity of an item.
    pub fn item(&self, _world: &World, id: ItemId) -> Option<Identity> {
        self.item_identity(id)
    }

    /// The identity of an item.
    pub fn item_identity(&self, id: ItemId) -> Option<Identity> {
        let n = id.0 as usize;
        let offset = self.item_counts().0;
        if n < offset {
            return self.base.by_item[n];
        }
        *self.own.by_item.get(n - offset)?
    }

    /// The item with this identity now.
    pub fn item_of(&self, identity: &Identity) -> Option<ItemId> {
        let (file, node) = self.locate(identity)?;
        self.item_at(file, node)
    }

    /// The item declared at this syntax node in the current revision.
    pub(crate) fn item_at(&self, file: FileId, node: u32) -> Option<ItemId> {
        self.file_index(file).0.items.get(&(file, node)).copied()
    }

    /// The identity of the declaration at `node` of `file`.
    pub fn of(&self, file: FileId, node: u32) -> Option<Identity> {
        let (index, n) = self.file_index(file);
        index.files.get(n)?.get(&node).copied()
    }

    /// Whether the standard library declares this.
    pub(crate) fn in_library(&self, identity: &Identity) -> bool {
        self.base.located.contains_key(identity)
    }

    pub(crate) fn library_file(&self, identity: &Identity) -> bool {
        self.base.file_at.contains_key(identity)
    }

    /// Whether some declaration of `file` has its node in a range.
    pub(crate) fn any_within(&self, file: FileId, nodes: std::ops::Range<u32>) -> bool {
        let (index, n) = self.file_index(file);
        index.files[n].keys().any(|node| nodes.contains(node))
    }

    /// The file with this identity now.
    pub fn file_of(&self, identity: &Identity) -> Option<FileId> {
        self.own
            .file_at
            .get(identity)
            .or_else(|| self.base.file_at.get(identity))
            .copied()
    }

    /// The identity of a file: what its module's stored archives are
    /// addressed by.
    pub fn file(&self, file: FileId) -> Identity {
        let (index, n) = self.file_index(file);
        index.roots[n]
    }
}

/// A declaration that another revision has not, or tells apart from others
/// by something else.
pub(crate) struct IdentityChange {
    pub at: (FileId, u32),
    /// with the item that it declared
    pub before: Option<(Identity, Option<ItemId>)>,
    pub now: Option<Identity>,
}

/// The declaration with each identity by its module alone, none where two
/// have the same.
#[derive(Default)]
struct Unique(FastMap<Identity, Option<(FileId, u32)>>);

impl Unique {
    fn add(&mut self, file: FileId, tops: Vec<(Identity, u32)>) {
        for (identity, node) in tops {
            (self.0.entry(identity))
                .and_modify(|at| *at = None)
                .or_insert(Some((file, node)));
        }
    }

    fn found(self) -> impl Iterator<Item = ((FileId, u32), Identity)> {
        let rows = self.0.into_iter();
        rows.filter_map(|(identity, at)| Some((at?, identity)))
    }
}

struct FileIndex<'a> {
    text: &'a str,
    table: &'a [(u32, u32)],
    module_root: Identity,
    scratch: Vec<u8>,
    found: Indexed,
}

#[derive(Default)]
struct Indexed {
    map: FastMap<u32, Identity>,
    /// Each declaration at the top, by its module's identity too.
    tops: Vec<(Identity, u32)>,
}

impl<'a> FileIndex<'a> {
    /// The identity of every declaration of `file`, given its own and its
    /// module's.
    fn of(file: &proverb_resolve::File, [root, module_root]: [Identity; 2]) -> Indexed {
        let counted;
        let table = match &file.parsed.ordinals {
            Some(table) => table.as_ref(),
            None => {
                counted = ordinals(&file.parsed.tree, &file.text);
                counted.as_slice()
            }
        };
        let mut index = FileIndex {
            text: &file.text,
            table,
            module_root,
            scratch: vec![],
            found: Indexed::default(),
        };
        index.walk(file.parsed.tree.root(), &root, true);
        index.found
    }

    fn walk(&mut self, parent: Node<'_>, within: &Identity, top: bool) {
        for child in parent.declarations() {
            let head = head(child, self.text);
            let ordinal = ordinal(self.table, child.span().start);
            // The two keys have identical suffixes. Encode that suffix
            // once and reuse the allocation across the whole traversal.
            let bytes = &mut self.scratch;
            bytes.clear();
            bytes.extend_from_slice(within);
            bytes.extend(child.kind().tag());
            bytes.extend_from_slice(&(head.len() as u64).to_le_bytes());
            bytes.extend_from_slice(head.as_bytes());
            bytes.extend_from_slice(&ordinal.to_le_bytes());
            let identity = *blake3::hash(bytes).as_bytes();
            if top {
                bytes[..self.module_root.len()].copy_from_slice(&self.module_root);
                let by_module = *blake3::hash(bytes).as_bytes();
                self.found.tops.push((by_module, child.index()));
            }
            self.found.map.insert(child.index(), identity);
            // a trait's constant is more functions than one: that of its
            // value stands at the constant's name, and that of its default
            // at the word `const` (`const.trait`)
            if child.kind() == Kind::ConstItem
                && matches!(parent.kind(), Kind::TraitItem | Kind::ImplItem)
            {
                for (token, part) in [(Kind::Ident, "value"), (Kind::Const, "default")] {
                    let Some(token) = child.child(token) else {
                        continue;
                    };
                    bytes.clear();
                    bytes.extend_from_slice(&identity);
                    bytes.extend_from_slice(part.as_bytes());
                    let part = *blake3::hash(bytes).as_bytes();
                    self.found.map.insert(token.index(), part);
                }
            }
            self.walk(child, &identity, false);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn selected_siblings_keep_file_and_module_keys_and_nested_parent() {
        use proverb_syntax::{Kind, configuration::select, parse};
        let text = "#[cfg(false)] fn example() {} fn example() { fn inner() {} }";
        let parsed = select(parse(text), text, &Default::default());
        assert!(parsed.diags.is_empty());
        let mut index = FileIndex {
            text,
            table: parsed.ordinals.as_ref().unwrap(),
            module_root: [5; 32],
            scratch: vec![],
            found: Indexed::default(),
        };
        index.walk(parsed.tree.root(), &[4; 32], true);
        let Indexed { map, tops } = index.found;
        let mut decls = parsed.tree.all().filter(|n| n.kind() == Kind::FnItem);
        let outer = decls.next().unwrap().index();
        let inner = decls.next().unwrap().index();
        assert!(decls.next().is_none());
        let key = |parent: Identity, name: &str, ordinal: u32| {
            let mut hash = Hasher::new();
            hash.update(&parent);
            hash.update(&(Kind::FnItem as u16).to_le_bytes());
            hash.update(&(name.len() as u64).to_le_bytes());
            hash.update(name.as_bytes());
            hash.update(&ordinal.to_le_bytes());
            *hash.finalize().as_bytes()
        };
        let parent = key([4; 32], "example", 1);
        assert_eq!(map[&outer], parent);
        assert_eq!(map[&inner], key(parent, "inner", 0));
        assert_eq!(tops, [(key([5; 32], "example", 1), outer)]);
    }

    #[test]
    fn exported_marks_preserve_identity_beyond_a_common_prefix() {
        // Both forms of mark become part of semantic names. A collision in
        // their display prefix cannot merge two methods or nested functions.
        let file = FileId(0);
        let a = [7; 32];
        let mut b = a;
        b[31] = 8;
        let mut ids = Identities::default();
        ids.own.files.push([(1, a), (2, b)].into_iter().collect());
        ids.own.by_module.insert((file, 1), b);
        ids.own.by_module.insert((file, 2), a);
        assert_ne!(ids.mark(file, 1), ids.mark(file, 2));
        assert_ne!(ids.module_mark(file, 1), ids.module_mark(file, 2));
        assert_eq!(ids.module_mark(file, 1), ids.mark(file, 2));
        ids.own.by_module.clear();
        assert_eq!(ids.module_mark(file, 1), ids.mark(file, 1));
    }
}
