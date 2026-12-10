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
use proverb_syntax::identity::{head, is_declaration, ordinal, ordinals};

pub type Identity = [u8; 32];

/// The identity of every declaration of every file, by file and node.
pub struct Identities {
    files: Vec<FastMap<u32, Identity>>,
    /// each file's own identity: its package, module path and path
    roots: Vec<Identity>,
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
    pub fn new(world: &World) -> Self {
        let mut files = Vec::with_capacity(world.files.len());
        let mut roots = Vec::with_capacity(world.files.len());
        for file in &world.files {
            let module = world.module(file.module);
            let package = &world.packages[module.package.0 as usize].name;
            let mut hash = Hasher::new();
            for part in std::iter::once(package)
                .chain(&module.path)
                .chain(std::iter::once(&file.path))
            {
                hash.update(&(part.len() as u64).to_le_bytes());
                hash.update(part.as_bytes());
            }
            let root = *hash.finalize().as_bytes();
            let counted;
            let table = match &file.parsed.ordinals {
                Some(table) => table.as_slice(),
                None => {
                    counted = ordinals(&file.parsed.tree, &file.text);
                    counted.as_slice()
                }
            };
            let mut map = FastMap::default();
            walk(file.parsed.tree.root(), &file.text, table, &root, &mut map);
            files.push(map);
            roots.push(root);
        }
        let mut located = FastMap::default();
        for (file, map) in files.iter().enumerate() {
            for (&node, &identity) in map {
                located.insert(identity, (FileId(file as u32), node));
            }
        }
        let items = world
            .items
            .iter()
            .enumerate()
            .map(|(i, item)| ((item.file, item.node), ItemId(i as u32)))
            .collect();
        let file_at = roots
            .iter()
            .enumerate()
            .map(|(i, root)| (*root, FileId(i as u32)))
            .collect();
        let by_item = world
            .items
            .iter()
            .map(|item| files.get(item.file.0 as usize)?.get(&item.node).copied())
            .collect();
        Self {
            files,
            roots,
            located,
            items,
            file_at,
            by_item,
        }
    }

    /// Where the declaration with this identity is now, if it exists.
    pub fn locate(&self, identity: &Identity) -> Option<(FileId, u32)> {
        self.located.get(identity).copied()
    }

    /// The identity of an item.
    pub fn item(&self, _world: &World, id: ItemId) -> Option<Identity> {
        *self.by_item.get(id.0 as usize)?
    }

    /// The item with this identity now.
    pub fn item_of(&self, identity: &Identity) -> Option<ItemId> {
        self.items.get(&self.locate(identity)?).copied()
    }

    /// The identity of the declaration at `node` of `file`.
    pub fn of(&self, file: FileId, node: u32) -> Option<Identity> {
        self.files.get(file.0 as usize)?.get(&node).copied()
    }

    /// The file with this identity now.
    pub fn file_of(&self, identity: &Identity) -> Option<FileId> {
        self.file_at.get(identity).copied()
    }

    /// The identity of a file: what its module's stored archives are
    /// addressed by.
    pub fn file(&self, file: FileId) -> Identity {
        self.roots[file.0 as usize]
    }
}

fn walk(
    parent: Node<'_>,
    text: &str,
    table: &[(u32, u32)],
    within: &Identity,
    out: &mut FastMap<u32, Identity>,
) {
    for child in parent.children() {
        if child.is_token() {
            continue;
        }
        if is_declaration(child.kind()) {
            let mut hash = Hasher::new();
            hash.update(within);
            hash.update(&[child.kind() as u8]);
            let head = head(child, text);
            hash.update(&(head.len() as u64).to_le_bytes());
            hash.update(head.as_bytes());
            hash.update(&ordinal(table, child.span().start).to_le_bytes());
            let identity = *hash.finalize().as_bytes();
            out.insert(child.index(), identity);
            walk(child, text, table, &identity, out);
        } else {
            walk(child, text, table, within, out);
        }
    }
}
