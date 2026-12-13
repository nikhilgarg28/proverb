//! Recorded dependencies as stored, and their revisions now (RFC 0056).
//!
//! A computation records [`Dep`]s, which name declarations by number. A
//! stored result keeps them as [`Key`]s, which name them by identity, and
//! is reused only when every key's revision now equals the revision it
//! had when the result was computed. A key whose declaration no longer
//! exists has no revision, and the result is not reused.

use crate::foreign;
use crate::identity::{Identities, Identity};
use crate::record::Dep;
use crate::replay::{Place, Revision, Revisions};
use crate::{FnId, ImplId, Sigs};
use blake3::Hasher;
use proverb_resolve::{FileId, ItemId, Resolved};
use proverb_syntax::Node;
use serde::{Deserialize, Serialize};
use std::sync::OnceLock;

/// A dependency by identity: what a stored result keeps.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Key {
    Whole,
    Fn(Identity),
    Item(Identity),
    Impl(Identity),
    ImplsOf(Identity),
    ImplsOfTrait(Identity),
    File(Identity),
    Std,
    Derived(u8),
    /// the text of the function with this identity, for a declaration
    /// inside its body
    Body(Identity),
    /// what the module of the file with this identity brings into scope
    Imports(Identity),
}

/// The revisions of this build, worked out once for each key asked for.
pub struct Current<'a> {
    resolved: &'a Resolved,
    revisions: &'a Revisions,
    sigs: &'a Sigs,
    impl_equalities: bool,
    /// each function by where it is declared
    functions: OnceLock<crate::ty::FastMap<(FileId, u32), FnId>>,
    /// each declaration a derive generated, by identity: where it was read
    /// from, and the function it is
    generated: OnceLock<Generated>,
    files: Vec<OnceLock<Revision>>,
    imports: Vec<OnceLock<Revision>>,
    impls_of: Vec<OnceLock<Revision>>,
    impls_of_trait: Vec<OnceLock<Revision>>,
    derived: [OnceLock<Revision>; 5],
    whole: OnceLock<Revision>,
}

/// The declarations derives generated, by identity: where each was read
/// from, and the function it is.
type Generated = crate::ty::FastMap<Identity, ((FileId, u32), Option<FnId>)>;

fn hash(value: &impl Serialize) -> Revision {
    let bytes = postcard::to_allocvec(value).expect("revision data is serializable");
    *blake3::hash(&bytes).as_bytes()
}

impl<'a> Current<'a> {
    pub(crate) fn new(
        resolved: &'a Resolved,
        revisions: &'a Revisions,
        sigs: &'a Sigs,
        layouts: Revision,
        impl_equalities: bool,
    ) -> Self {
        let derived: [OnceLock<Revision>; 5] = Default::default();
        let _ = derived[2].set(layouts);
        let items = resolved.world.items.len();
        Self {
            resolved,
            revisions,
            sigs,
            impl_equalities,
            functions: OnceLock::new(),
            generated: OnceLock::new(),
            files: (0..resolved.world.files.len())
                .map(|_| OnceLock::new())
                .collect(),
            imports: (0..resolved.world.files.len())
                .map(|_| OnceLock::new())
                .collect(),
            impls_of: (0..items).map(|_| OnceLock::new()).collect(),
            impls_of_trait: (0..items).map(|_| OnceLock::new()).collect(),
            derived,
            whole: OnceLock::new(),
        }
    }

    /// The text of a declaration: its content hash (RFC 0056).
    pub fn content(&self, file: FileId, decl: Node<'_>) -> Revision {
        self.revisions.content(self.resolved, file, decl)
    }

    /// The function a key names, if it names one now.
    pub fn function(&self, key: &Key) -> Option<FnId> {
        let Key::Fn(identity) = key else { return None };
        let Some((file, node)) = self.identities().locate(identity) else {
            return self.generated().get(identity)?.1;
        };
        self.functions
            .get_or_init(|| {
                self.sigs
                    .fns
                    .unrecorded()
                    .iter()
                    .enumerate()
                    .filter(|(_, f)| f.generated.is_none())
                    .map(|(i, f)| ((f.file, f.node), FnId(i as u32)))
                    .collect()
            })
            .get(&(file, node))
            .copied()
    }

    /// The declarations derives generated (`macro.fn.tier`), by identity.
    fn generated(&self) -> &Generated {
        self.generated.get_or_init(|| {
            let fns = self
                .sigs
                .fns
                .unrecorded()
                .iter()
                .enumerate()
                .filter_map(|(i, f)| {
                    let identity = f.generated?.identity?;
                    Some((identity, ((f.file, f.node), Some(FnId(i as u32)))))
                });
            let impls = self.sigs.impls.unrecorded().iter().filter_map(|d| {
                let identity = d.generated?.identity?;
                Some((identity, ((d.file, d.node), None)))
            });
            fns.chain(impls).collect()
        })
    }

    /// What a function is known by: a generated one by its own identity,
    /// since the template it is read from may generate others.
    fn function_identity(&self, f: &crate::items::FnSig) -> Option<Identity> {
        match f.generated {
            Some(g) => g.identity,
            None => self.identities().of(f.file, f.node),
        }
    }

    /// What an implementation is known by, as [`Self::function_identity`].
    fn impl_identity(&self, d: &crate::items::ImplSig) -> Option<Identity> {
        match d.generated {
            Some(g) => g.identity,
            None => self.identities().of(d.file, d.node),
        }
    }

    /// The revision of a declaration a derive generated: that of the
    /// declaration holding its template, and the template's own text,
    /// which tells apart the templates a run may yield.
    fn generated_revision(&self, (file, node): (FileId, u32)) -> Option<Revision> {
        let decl = self.resolved.world.file(file).parsed.tree.node(node);
        Some(hash(&(
            self.declaration(file, node)?,
            self.revisions.content(self.resolved, file, decl),
        )))
    }

    /// The item a key names, if it names one now.
    pub fn item(&self, key: &Key) -> Option<ItemId> {
        let Key::Item(identity) = key else {
            return None;
        };
        self.identities().item_of(identity)
    }

    /// The identities of this build, shared.
    pub(crate) fn shared_identities(&self) -> std::sync::Arc<Identities> {
        self.revisions.identities.clone()
    }

    pub(crate) fn identities(&self) -> &'a Identities {
        &self.revisions.identities
    }

    /// A recorded dependency by identity; none for a declaration that has
    /// no identity, whose result is then not stored.
    pub(crate) fn key(&self, dep: Dep) -> Option<Key> {
        let identities = self.identities();
        let world = &self.resolved.world;
        let item = |id: ItemId| identities.item(world, id);
        Some(match dep {
            Dep::Whole => Key::Whole,
            Dep::Fn(id) => {
                let f = self.sigs.fns.unrecorded().get(id.0 as usize)?;
                Key::Fn(self.function_identity(f)?)
            }
            Dep::Item(id) => Key::Item(item(id)?),
            Dep::Impl(id) => {
                let d = self.sigs.impls.unrecorded().get(id.0 as usize)?;
                Key::Impl(self.impl_identity(d)?)
            }
            Dep::ImplsOf(id) => Key::ImplsOf(item(id)?),
            Dep::ImplsOfTrait(id) => Key::ImplsOfTrait(item(id)?),
            Dep::File(file) => Key::File(identities.file(file)),
            Dep::Std => Key::Std,
            Dep::Derived(set) => Key::Derived(set),
            Dep::At(file, node) => match self.revisions.place(file, node)? {
                Place::Unit(unit) => Key::Item(self.revisions.units.identity[unit as usize]?),
                Place::Body(file, function) => Key::Body(identities.of(file, function)?),
                Place::Std => Key::Std,
            },
            Dep::Imports(file) => Key::Imports(identities.file(file)),
        })
    }

    /// What a body's check recorded, by identity, sorted: none if a
    /// declaration it read has no identity. A read inside the body's own
    /// declaration is covered by its text; the declaration that holds it
    /// (an implementation or trait, for a member) is always a key.
    pub fn keys(&self, deps: &[Dep], file: FileId, decl: Node<'_>) -> Option<Vec<Key>> {
        let own = decl.index()..decl.end_index();
        let mut keys = Vec::with_capacity(deps.len() + 1);
        for &dep in deps {
            if let Dep::At(at, node) = dep
                && at == file
                && own.contains(&node)
            {
                continue;
            }
            keys.push(self.key(dep)?);
        }
        match self.revisions.place(file, decl.index())? {
            Place::Unit(unit) if self.revisions.units.root[unit as usize] != decl.index() => {
                keys.push(Key::Item(self.revisions.units.identity[unit as usize]?));
            }
            Place::Body(file, function) => {
                keys.push(Key::Body(self.identities().of(file, function)?));
            }
            // in a spec or its implementation, what a declaration is
            // depends on its counterpart in the other (`mod.spec`), which
            // its own declaration's revision holds
            Place::Unit(unit) if self.resolved.world.spec_blocks.contains_key(&file) => {
                keys.push(Key::Item(self.revisions.units.identity[unit as usize]?));
            }
            _ => {}
        }
        keys.sort_unstable();
        keys.dedup();
        Some(keys)
    }

    /// The keys of what collecting a file's signatures read: reads of the
    /// file itself are covered by its text. None if it read something
    /// only signatures answer (sets of implementations, derived sets, the
    /// whole program), which this stage cannot revise before it runs.
    pub(crate) fn file_keys(&self, deps: &[Dep], file: FileId) -> Option<Vec<Key>> {
        let world = &self.resolved.world;
        let mut keys = Vec::with_capacity(deps.len());
        for &dep in deps {
            match dep {
                Dep::At(at, _) | Dep::File(at) | Dep::Imports(at) if at == file => continue,
                Dep::Item(id) if world.item(id).file == file => continue,
                // collecting a file fills its own tables, whose functions
                // and implementations are numbered within the file
                Dep::Fn(_) | Dep::Impl(_) => continue,
                Dep::Item(_) | Dep::At(..) | Dep::File(_) | Dep::Imports(_) | Dep::Std => {
                    keys.push(self.key(dep)?)
                }
                _ => return None,
            }
        }
        // which declarations a spec or implementation file holds depends
        // on what completes what (`mod.spec`): its declarations' revisions
        // hold their counterparts
        if world.spec_blocks.contains_key(&file) {
            for unit in self.revisions.units_of(file) {
                keys.push(Key::Item(self.revisions.units.identity[unit]?));
            }
        }
        keys.sort_unstable();
        keys.dedup();
        Some(keys)
    }

    /// The revision of a list of keys: none if any key's declaration is
    /// gone.
    pub fn list(&self, keys: &[Key]) -> Option<Revision> {
        let mut hash = Hasher::new();
        for key in keys {
            hash.update(&self.revision(key)?);
        }
        Some(*hash.finalize().as_bytes())
    }

    pub fn revision(&self, key: &Key) -> Option<Revision> {
        let identities = self.identities();
        match key {
            Key::Whole => Some(*self.whole.get_or_init(|| self.whole())),
            Key::Fn(identity) | Key::Item(identity) | Key::Impl(identity) => {
                match identities.locate(identity) {
                    Some((file, node)) => self.declaration(file, node),
                    None => self.generated_revision(self.generated().get(identity)?.0),
                }
            }
            Key::ImplsOf(identity) => {
                let id = identities.item_of(identity)?;
                Some(
                    *self.impls_of[id.0 as usize].get_or_init(|| {
                        self.implementations(self.sigs.impls_of.unrecorded().get(&id))
                    }),
                )
            }
            Key::ImplsOfTrait(identity) => {
                let id = identities.item_of(identity)?;
                Some(*self.impls_of_trait[id.0 as usize].get_or_init(|| {
                    self.implementations(self.sigs.impls_of_trait.unrecorded().get(&id))
                }))
            }
            Key::File(identity) => {
                let file = identities.file_of(identity)?;
                Some(*self.files[file.0 as usize].get_or_init(|| self.file(file)))
            }
            Key::Std => Some(self.revisions.std),
            Key::Body(identity) => {
                let (file, node) = identities.locate(identity)?;
                let decl = self.resolved.world.file(file).parsed.tree.node(node);
                Some(self.revisions.content(self.resolved, file, decl))
            }
            Key::Imports(identity) => {
                let file = identities.file_of(identity)?;
                Some(*self.imports[file.0 as usize].get_or_init(|| self.imports(file)))
            }
            Key::Derived(set) => {
                let cell = self.derived.get(*set as usize)?;
                Some(*cell.get_or_init(|| self.derived(*set)))
            }
        }
    }

    /// A declaration's header with those it names; inside a function
    /// body, that function's whole text.
    fn declaration(&self, file: FileId, node: u32) -> Option<Revision> {
        let revisions = self.revisions;
        match revisions.place(file, node)? {
            Place::Unit(unit) => Some(revisions.units.revision[unit as usize]),
            Place::Body(file, function) => {
                let decl = self.resolved.world.file(file).parsed.tree.node(function);
                Some(revisions.content(self.resolved, file, decl))
            }
            Place::Std => Some(revisions.std),
        }
    }

    /// A set of implementations, each by identity with its header, in
    /// identity order; an empty set is a revision too.
    fn implementations(&self, impls: Option<&Vec<ImplId>>) -> Revision {
        let mut all: Vec<(Option<Identity>, Option<Revision>)> = impls
            .into_iter()
            .flatten()
            .map(|id| {
                let d = &self.sigs.impls.unrecorded()[id.0 as usize];
                let revision = match d.generated {
                    Some(_) => self.generated_revision((d.file, d.node)),
                    None => self.declaration(d.file, d.node),
                };
                (self.impl_identity(d), revision)
            })
            .collect();
        all.sort_unstable();
        hash(&all)
    }

    /// A file's declarations, each by identity with its own header.
    fn file(&self, file: FileId) -> Revision {
        let revisions = self.revisions;
        if revisions.is_std(file) {
            return revisions.std;
        }
        let units = &revisions.units;
        let mut all: Vec<(Option<Identity>, Revision)> = revisions
            .units_of(file)
            .map(|unit| (units.identity[unit], units.own[unit]))
            .collect();
        all.sort_unstable();
        hash(&(self.identities().file(file), all))
    }

    /// The traits a file's module imports, by identity, and whether the
    /// module is organized.
    fn imports(&self, file: FileId) -> Revision {
        let world = &self.resolved.world;
        let module = world.file(file).module;
        let mut traits: Vec<_> = self
            .resolved
            .module_traits(module)
            .into_iter()
            .flatten()
            .map(|&id| self.identities().item(world, id))
            .collect();
        traits.sort_unstable();
        hash(&(world.organized_modules.contains_key(&module), traits))
    }

    fn derived(&self, set: u8) -> Revision {
        let identities = self.identities();
        let world = &self.resolved.world;
        let item = |id: ItemId| identities.item(world, id);
        let members = |ids: &std::collections::HashSet<ItemId>| {
            let mut all: Vec<_> = ids.iter().map(|&id| item(id)).collect();
            all.sort_unstable();
            all
        };
        match set {
            0 => hash(&(0u8, members(&self.sigs.self_requiring_traits))),
            1 => hash(&(1u8, members(&self.sigs.invalid_associated_traits))),
            // computed once with the extern values (`layouts`)
            2 => unreachable!("the extern layouts are given"),
            3 => {
                let mut all: Vec<_> = self
                    .sigs
                    .short_heads
                    .unknown()
                    .map(|(file, interface, represented)| {
                        (identities.file(file), item(interface), represented)
                    })
                    .collect();
                all.sort_unstable();
                hash(&(3u8, all))
            }
            _ => hash(&(4u8, self.impl_equalities)),
        }
    }

    /// Everything: the program as the older whole-program key saw it, and
    /// every header with those it names.
    fn whole(&self) -> Revision {
        hash(&(self.revisions.environment(), &self.revisions.units.revision))
    }
}

/// The revision of the extern types' layouts (`Key::Derived(2)`).
pub(crate) fn layouts(
    identities: &Identities,
    world: &proverb_resolve::World,
    foreign: &foreign::Values<'_>,
) -> Revision {
    let mut all: Vec<_> = foreign
        .layouts()
        .map(|(id, r)| (identities.item(world, id), r.cloned()))
        .collect();
    all.sort_unstable();
    hash(&(2u8, all))
}

/// The stored form of the key lists of one text (RFC 0056).
pub fn encode_lists(lists: &[Vec<Key>]) -> Option<Vec<u8>> {
    postcard::to_allocvec(lists).ok()
}

pub fn decode_lists(bytes: &[u8]) -> Option<Vec<Vec<Key>>> {
    postcard::from_bytes(bytes).ok()
}
