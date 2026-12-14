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
    pub fn new(world: &World) -> Self {
        let mut out = Self::default();
        out.extend(world);
        out
    }

    /// Add the files of `world` after those already here, which keep
    /// theirs: a prefix of the world, as the standard library is, is not
    /// walked again.
    pub fn extend(&mut self, world: &World) {
        let from = self.files.len();
        let mut files = Vec::with_capacity(world.files.len() - from);
        let mut roots = Vec::with_capacity(world.files.len() - from);
        let mut by_module: FastMap<(FileId, u32), Identity> = FastMap::default();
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
            // told apart by where it is declared.
            let id = FileId((from + files.len()) as u32);
            if let Some(block) = world.spec_blocks.get(&id) {
                let kind: u8 = match block.kind {
                    proverb_resolve::organization::BlockKind::Spec => 1,
                    proverb_resolve::organization::BlockKind::Implementation => 2,
                };
                hash.update(&[kind]);
                if block.unloaded.is_some() {
                    hash.update(&u64::from(block.declared.1.start).to_le_bytes());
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
                Some(table) => table.as_slice(),
                None => {
                    counted = ordinals(&file.parsed.tree, &file.text);
                    counted.as_slice()
                }
            };
            let mut map = FastMap::default();
            let mut top = FastMap::default();
            walk(
                file.parsed.tree.root(),
                &file.text,
                table,
                &root,
                &mut map,
                Some((&module_root, &mut top)),
            );
            by_module.extend(
                top.into_iter()
                    .map(|(node, identity)| ((id, node), identity)),
            );
            files.push(map);
            roots.push(root);
        }
        for (file, map) in files.iter().enumerate() {
            for (&node, &identity) in map {
                self.located
                    .insert(identity, (FileId((from + file) as u32), node));
            }
        }
        // the items not already here: the prefix's come first
        let known = self.by_item.len();
        for (i, item) in world.items.iter().enumerate().skip(known) {
            self.items.insert((item.file, item.node), ItemId(i as u32));
        }
        for (i, root) in roots.iter().enumerate() {
            self.file_at.insert(*root, FileId((from + i) as u32));
        }
        self.files.extend(files);
        self.roots.extend(roots);
        let by_item: Vec<Option<Identity>> = world.items[known..]
            .iter()
            .map(|item| {
                self.files
                    .get(item.file.0 as usize)?
                    .get(&item.node)
                    .copied()
            })
            .collect();
        self.by_item.extend(by_item);
        // two declarations of one module that would share an identity (the
        // same head at the top of two of its files) keep their files'. A
        // module is all in the prefix or all after it.
        let mut count: FastMap<Identity, u32> = FastMap::default();
        for identity in by_module.values() {
            *count.entry(*identity).or_default() += 1;
        }
        by_module.retain(|_, identity| count[identity] == 1);
        self.by_module.extend(by_module);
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
        let identity = match self.by_module.get(&(file, node)) {
            Some(identity) => *identity,
            None => self
                .of(file, node)
                .expect("every declaration has an identity"),
        };
        encode_mark(identity)
    }

    /// Where the declaration with this identity is now, if it exists.
    pub fn locate(&self, identity: &Identity) -> Option<(FileId, u32)> {
        self.located.get(identity).copied()
    }

    /// The identity of an item.
    pub fn item(&self, _world: &World, id: ItemId) -> Option<Identity> {
        *self.by_item.get(id.0 as usize)?
    }

    /// The identity of an item.
    pub fn item_identity(&self, id: ItemId) -> Option<Identity> {
        *self.by_item.get(id.0 as usize)?
    }

    /// The item with this identity now.
    pub fn item_of(&self, identity: &Identity) -> Option<ItemId> {
        self.items.get(&self.locate(identity)?).copied()
    }

    /// The item declared at this syntax node in the current revision.
    pub(crate) fn item_at(&self, file: FileId, node: u32) -> Option<ItemId> {
        self.items.get(&(file, node)).copied()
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
    mut module: Option<(&Identity, &mut FastMap<u32, Identity>)>,
) {
    for child in parent.children() {
        if child.is_token() {
            continue;
        }
        if is_declaration(child.kind()) {
            let head = head(child, text);
            let ordinal = ordinal(table, child.span().start);
            let at = |within: &Identity| {
                let mut hash = Hasher::new();
                hash.update(within);
                hash.update(&[child.kind() as u8]);
                hash.update(&(head.len() as u64).to_le_bytes());
                hash.update(head.as_bytes());
                hash.update(&ordinal.to_le_bytes());
                *hash.finalize().as_bytes()
            };
            let identity = at(within);
            if let Some((root, top)) = &mut module {
                top.insert(child.index(), at(root));
            }
            out.insert(child.index(), identity);
            walk(child, text, table, &identity, out, None);
        } else {
            walk(
                child,
                text,
                table,
                within,
                out,
                module.as_mut().map(|(r, t)| (*r, &mut **t)),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exported_marks_preserve_identity_beyond_a_common_prefix() {
        // Both forms of mark become part of semantic names. A collision in
        // their display prefix cannot merge two methods or nested functions.
        let file = FileId(0);
        let a = [7; 32];
        let mut b = a;
        b[31] = 8;
        let mut ids = Identities::default();
        ids.files.push([(1, a), (2, b)].into_iter().collect());
        ids.by_module.insert((file, 1), b);
        ids.by_module.insert((file, 2), a);
        assert_ne!(ids.mark(file, 1), ids.mark(file, 2));
        assert_ne!(ids.module_mark(file, 1), ids.module_mark(file, 2));
        assert_eq!(ids.module_mark(file, 1), ids.mark(file, 2));
        ids.by_module.clear();
        assert_eq!(ids.module_mark(file, 1), ids.mark(file, 1));
    }
}
