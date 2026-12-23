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
use proverb_syntax::Node;
use proverb_syntax::identity::{head, ordinal, ordinals};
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

    pub fn new(world: &World) -> Self {
        let mut out = Self::default();
        out.extend(world);
        out
    }

    /// Add the files of `world` after those already here, which keep
    /// theirs: a prefix of the world, as the standard library is, is not
    /// walked again.
    pub fn extend(&mut self, world: &World) {
        let offset = self.base.files.len();
        let from = offset + self.own.files.len();
        let mut unique = FastMap::default();
        let mut unloaded = FastMap::default();
        let mut scratch = Vec::new();
        for file in &world.files[from..] {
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
            let id = FileId((offset + self.own.files.len()) as u32);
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
            let module_root = *module_hash.finalize().as_bytes();
            let root = *hash.finalize().as_bytes();
            let counted;
            let table = match &file.parsed.ordinals {
                Some(table) => table.as_ref(),
                None => {
                    counted = ordinals(&file.parsed.tree, &file.text);
                    counted.as_slice()
                }
            };
            let mut builder = FileIndex {
                file: id,
                text: &file.text,
                table,
                module_root,
                unique: &mut unique,
                scratch: &mut scratch,
                map: FastMap::default(),
            };
            builder.walk(file.parsed.tree.root(), &root, true);
            self.own.located.extend(
                builder
                    .map
                    .iter()
                    .map(|(&node, &identity)| (identity, (id, node))),
            );
            self.own.files.push(builder.map);
            self.own.file_at.insert(root, id);
            self.own.roots.push(root);
        }
        // The prefix contains only complete modules. If two siblings
        // have the same module identity, both keep their file identities.
        self.own.by_module.extend(
            unique
                .into_iter()
                .filter_map(|(identity, at)| Some((at?, identity))),
        );
        let (shared, local) = self.item_counts();
        let known = shared + local;
        self.own.items.reserve(world.items.len() - known);
        self.own.by_item.reserve(world.items.len() - known);
        for (id, item) in world.items.iter_from(known) {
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

struct FileIndex<'a> {
    file: FileId,
    text: &'a str,
    table: &'a [(u32, u32)],
    module_root: Identity,
    unique: &'a mut FastMap<Identity, Option<(FileId, u32)>>,
    scratch: &'a mut Vec<u8>,
    map: FastMap<u32, Identity>,
}

impl FileIndex<'_> {
    fn walk(&mut self, parent: Node<'_>, within: &Identity, top: bool) {
        for child in parent.declarations() {
            let head = head(child, self.text);
            let ordinal = ordinal(self.table, child.span().start);
            // The two keys have identical suffixes. Encode that suffix
            // once and reuse the allocation across the whole traversal.
            let bytes = &mut self.scratch;
            bytes.clear();
            bytes.extend_from_slice(within);
            bytes.push(child.kind() as u8);
            bytes.extend_from_slice(&(head.len() as u64).to_le_bytes());
            bytes.extend_from_slice(head.as_bytes());
            bytes.extend_from_slice(&ordinal.to_le_bytes());
            let identity = *blake3::hash(bytes).as_bytes();
            if top {
                bytes[..self.module_root.len()].copy_from_slice(&self.module_root);
                self.unique
                    .entry(*blake3::hash(bytes).as_bytes())
                    .and_modify(|at| *at = None)
                    .or_insert(Some((self.file, child.index())));
            }
            self.map.insert(child.index(), identity);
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
        let mut unique = FastMap::default();
        let mut scratch = Vec::new();
        let mut index = FileIndex {
            file: FileId(3),
            text,
            table: parsed.ordinals.as_ref().unwrap(),
            module_root: [5; 32],
            unique: &mut unique,
            scratch: &mut scratch,
            map: FastMap::default(),
        };
        index.walk(parsed.tree.root(), &[4; 32], true);
        let mut decls = parsed.tree.all().filter(|n| n.kind() == Kind::FnItem);
        let outer = decls.next().unwrap().index();
        let inner = decls.next().unwrap().index();
        assert!(decls.next().is_none());
        let key = |parent: Identity, name: &str, ordinal: u32| {
            let mut hash = Hasher::new();
            hash.update(&parent);
            hash.update(&[Kind::FnItem as u8]);
            hash.update(&(name.len() as u64).to_le_bytes());
            hash.update(name.as_bytes());
            hash.update(&ordinal.to_le_bytes());
            *hash.finalize().as_bytes()
        };
        let parent = key([4; 32], "example", 1);
        assert_eq!(index.map[&outer], parent);
        assert_eq!(index.map[&inner], key(parent, "inner", 0));
        assert_eq!(unique.len(), 1);
        assert_eq!(
            unique[&key([5; 32], "example", 1)],
            Some((FileId(3), outer))
        );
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
