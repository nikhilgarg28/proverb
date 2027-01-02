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
use proverb_resolve::{FileId, ItemId, Resolved};
use proverb_syntax::Node;
use serde::{Deserialize, Serialize};
use std::sync::{Arc, OnceLock};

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
    Blanket(u32),
}

/// A numbered declaration is unique only within its kind. Never let
/// a later insertion turn an ambiguous location back into a cache hit.
type Locations<T> = crate::ty::FastMap<(FileId, u32), Option<T>>;

fn locations<T>(places: impl Iterator<Item = (T, (FileId, u32))>) -> Locations<T> {
    let mut index = Locations::default();
    index.reserve(places.size_hint().1.unwrap_or(0));
    for (id, at) in places {
        index
            .entry(at)
            .and_modify(|v| *v = None)
            .or_insert(Some(id));
    }
    index
}

#[test]
fn ambiguous_locations_do_not_name_a_declaration() {
    let a = (FileId(0), 4);
    let b = (FileId(1), 4);
    let c = (FileId(0), 5);
    let index = locations((0..).map(FnId).zip([a, b, a, c, a, c]));
    assert_eq!(index[&a], None);
    assert_eq!(index[&b], Some(FnId(1)));
    assert_eq!(index[&c], None);
}

/// Reverse lookup depends only on the sealed signature numbering.
/// In particular, decoding the first call in a replacement body must
/// not rebuild a table of every function in each target on every edit.
#[derive(Default)]
pub(crate) struct LocationIndex {
    functions: OnceLock<Locations<FnId>>,
    implementations_at: OnceLock<Locations<ImplId>>,
}

impl LocationIndex {
    pub(crate) fn function_at(&self, sigs: &Sigs, at: (FileId, u32)) -> Option<FnId> {
        let functions = self
            .functions
            .get_or_init(|| locations(sigs.fns.locations()));
        functions.get(&at).copied().flatten()
    }

    /// Take functions and implementations away, and add others.
    pub(crate) fn revise(&mut self, revised: &crate::revise::Revised) {
        if let Some(functions) = self.functions.get_mut() {
            for (at, _) in &revised.gone {
                functions.remove(at);
            }
            functions.extend(revised.added.iter().map(|&(at, id)| (at, Some(id))));
        }
        if let Some(impls) = self.implementations_at.get_mut() {
            for (at, _) in &revised.gone_impls {
                impls.remove(at);
            }
            impls.extend(revised.added_impls.iter().map(|&(at, id)| (at, Some(id))));
        }
    }
}

/// One revision for each number below a bound, worked out when it is asked
/// for. An edit asks for a few of all the items of a program, so they are in
/// parts that are made on their own.
struct Answers(Vec<OnceLock<Box<AnswerPart>>>);

const PART: usize = 256;
type AnswerPart = [OnceLock<Revision>; PART];

impl Answers {
    fn below(bound: usize) -> Self {
        let parts = 0..bound.div_ceil(PART);
        Self(parts.map(|_| OnceLock::new()).collect())
    }

    fn get(&self, at: u32, answer: impl FnOnce() -> Revision) -> Revision {
        let at = at as usize;
        let part = || Box::new([const { OnceLock::new() }; PART]);
        *self.0[at / PART].get_or_init(part)[at % PART].get_or_init(answer)
    }
}

/// The revisions of this build, worked out once for each key asked for.
pub struct Current<'a> {
    resolved: &'a Resolved,
    revisions: &'a Revisions,
    sigs: &'a Sigs,
    impl_equalities: bool,
    locations: Arc<LocationIndex>,
    files: Answers,
    imports: Answers,
    impls_of: Answers,
    impls_of_trait: Answers,
    derived: [OnceLock<Revision>; 6],
    whole: OnceLock<Revision>,
}

fn hash(value: &impl Serialize) -> Revision {
    let bytes = postcard::to_allocvec(value).expect("revision data is serializable");
    *blake3::hash(&bytes).as_bytes()
}

/// The directory can name several historical read sets for one source.
/// Different questions can have identical answers (e.g. two empty impl
/// sets). Bind both to the payload address, even on a partial cache miss.
fn list_revision(
    keys: &[Key],
    mut answer: impl FnMut(&Key) -> Option<Revision>,
) -> Option<Revision> {
    // Hashed in one piece, which is much faster than key by key.
    let mut bytes = Vec::with_capacity(32 + keys.len() * 2 * (1 + size_of::<Identity>()));
    bytes.extend_from_slice(b"typed dependencies v2");
    for key in keys {
        bytes = postcard::to_extend(key, bytes).ok()?;
        bytes.extend_from_slice(&answer(key)?);
    }
    Some(*blake3::hash(&bytes).as_bytes())
}

#[test]
fn empty_lookups_cannot_supply_each_others_payloads() {
    let a = Key::ImplsOf([1; 32]);
    let b = Key::ImplsOf([2; 32]);
    let c = Key::ImplsOfTrait([1; 32]);
    let content = [9; 32];
    let address = |key, value| {
        crate::replay::entry_at(
            content,
            list_revision(&[key], |_| Some([value; 32])).unwrap(),
        )
    };
    assert_ne!(address(a, 0), address(b, 0));
    assert_ne!(address(a, 0), address(c, 0));
    assert_ne!(address(a, 0), address(a, 1));
    assert_eq!(list_revision(&[a], |_| None), None);
}

impl<'a> Current<'a> {
    pub(crate) fn new(
        resolved: &'a Resolved,
        revisions: &'a Revisions,
        sigs: &'a Sigs,
        layouts: Revision,
        impl_equalities: bool,
        locations: Arc<LocationIndex>,
    ) -> Self {
        let derived: [OnceLock<Revision>; 6] = Default::default();
        let _ = derived[2].set(layouts);
        Self {
            resolved,
            revisions,
            sigs,
            impl_equalities,
            locations,
            files: Answers::below(resolved.world.files.len()),
            imports: Answers::below(resolved.world.files.len()),
            impls_of: Answers::below(resolved.world.items.len()),
            impls_of_trait: Answers::below(resolved.world.items.len()),
            derived,
            whole: OnceLock::new(),
        }
    }

    /// The text of a declaration: its content hash (RFC 0056).
    pub fn content(&self, file: FileId, decl: Node<'_>) -> Revision {
        self.revisions.content(self.resolved, file, decl)
    }

    pub(crate) fn signature_content(&self, file: FileId) -> Revision {
        self.revisions.signature_content(self.resolved, file)
    }

    /// The function a key names, if it names one now.
    pub fn function(&self, key: &Key) -> Option<FnId> {
        let Key::Fn(identity) = key else { return None };
        self.sigs
            .generated_function_at(identity)
            .or_else(|| self.function_at(self.identities().locate(identity)?))
    }

    pub(crate) fn function_at(&self, at: (FileId, u32)) -> Option<FnId> {
        self.locations.function_at(self.sigs, at)
    }

    pub(crate) fn impl_at(&self, at: (FileId, u32)) -> Option<ImplId> {
        self.locations
            .implementations_at
            .get_or_init(|| {
                let impls = (0..).map(ImplId).zip(self.sigs.impls.unrecorded());
                let impls = impls.filter(|(_, d)| !d.gone());
                locations(impls.map(|(id, d)| (id, (d.file, d.node))))
            })
            .get(&at)
            .copied()
            .flatten()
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

    pub(crate) fn function_identity(&self, id: FnId, at: (FileId, u32)) -> Option<Identity> {
        self.sigs
            .generated_fn(id)
            .or_else(|| self.identities().of(at.0, at.1))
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
                let f = self.sigs.fns.original(id.0 as usize)?;
                Key::Fn(self.function_identity(id, (f.file, f.node))?)
            }
            Dep::Item(id) => Key::Item(item(id)?),
            Dep::Impl(id) => {
                let d = self.sigs.impls.unrecorded().get(id.0 as usize)?;
                Key::Impl(
                    self.sigs
                        .generated_impl(id)
                        .or_else(|| identities.of(d.file, d.node))?,
                )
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
            Dep::Blanket(k) => Key::Blanket(k),
        })
    }

    /// What a body's check recorded, by identity, sorted: none if a
    /// declaration it read has no identity. A read inside the body's own
    /// declaration is covered by its text; the declaration that holds it
    /// (an implementation or trait, for a member) is always a key.
    pub fn keys(&self, deps: &[Dep], file: FileId, decl: Node<'_>) -> Option<Vec<Key>> {
        let own = decl.index()..decl.end_index();
        let mut keys: Vec<Key> = Vec::with_capacity(deps.len() + 1);
        for &dep in deps {
            if let Dep::At(at, node) = dep
                && at == file
                && own.contains(&node)
            {
                continue;
            }
            // reads of one declaration's nodes follow each other
            let key = self.key(dep)?;
            if keys.last() != Some(&key) {
                keys.push(key);
            }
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
    /// Reuse a *validated* answer only when the exact tables that
    /// answered it are still live. A nested declaration can read its
    /// enclosing body. Keep those reads and mixed sets on normal replay.
    pub(crate) fn unchanged(&self, old: &crate::replay::Declarations, keys: &[Key]) -> bool {
        std::ptr::eq(self.revisions, old.revisions.as_ref())
            && std::ptr::eq(self.sigs, old.sigs.as_ref())
            && self.header_reads(keys)
    }

    /// The functions whose bodies are among some keys.
    pub(crate) fn bodies(&self, keys: &[Key]) -> Option<Vec<(FileId, u32)>> {
        let bodies = keys.iter().filter_map(|key| match key {
            Key::Body(id) => Some(self.identities().locate(id)),
            _ => None,
        });
        bodies.collect()
    }

    /// The functions whose bodies are among some reads.
    pub(crate) fn bodies_at(&self, deps: &[Dep]) -> Option<Vec<(FileId, u32)>> {
        let bodies = deps.iter().filter_map(|dep| match *dep {
            Dep::At(file, node) => match self.revisions.place(file, node) {
                Some(Place::Body(file, function)) => Some(Some((file, function))),
                Some(_) => None,
                None => Some(None),
            },
            _ => None,
        });
        bodies.collect()
    }

    pub(crate) fn header_reads(&self, keys: &[Key]) -> bool {
        keys.iter().all(|key| match key {
            Key::Whole | Key::File(_) | Key::Std | Key::Imports(_) => true,
            Key::Fn(id) | Key::Item(id) | Key::Impl(id) => matches!(
                self.identities()
                    .locate(id)
                    .and_then(|(file, node)| self.revisions.place(file, node)),
                Some(Place::Unit(_) | Place::Std)
            ),
            Key::Body(_) => false,
            // The derived sets come from the sealed signature tables.
            Key::Derived(0..=5) => true,
            Key::Derived(_) => false,
            Key::Blanket(k) => self
                .sigs
                .blanket_by_name
                .get(k)
                .into_iter()
                .flatten()
                .all(|id| {
                    let d = &self.sigs.impls.unrecorded()[id.0 as usize];
                    matches!(
                        self.revisions.place(d.file, d.node),
                        Some(Place::Unit(_) | Place::Std)
                    )
                }),
            Key::ImplsOf(id) | Key::ImplsOfTrait(id) => {
                let Some(item) = self.identities().item_of(id) else {
                    return false;
                };
                let set = if matches!(key, Key::ImplsOf(_)) {
                    self.sigs.impls_of.unrecorded().get(&item).map(|v| &v[..])
                } else {
                    self.sigs
                        .impls_of_trait
                        .unrecorded()
                        .get(&item)
                        .map(|v| &v[..])
                };
                set.into_iter().flatten().all(|id| {
                    let d = &self.sigs.impls.unrecorded()[id.0 as usize];
                    matches!(
                        self.revisions.place(d.file, d.node),
                        Some(Place::Unit(_) | Place::Std)
                    )
                })
            }
        })
    }

    pub fn list(&self, keys: &[Key]) -> Option<Revision> {
        list_revision(keys, |key| self.revision(key))
    }

    pub fn revision(&self, key: &Key) -> Option<Revision> {
        let identities = self.identities();
        match key {
            Key::Whole => Some(*self.whole.get_or_init(|| self.whole())),
            Key::Fn(identity) | Key::Item(identity) | Key::Impl(identity) => {
                if let Some(generated) = self.sigs.generated_source(identity) {
                    let header = self.declaration(generated.file, generated.node)?;
                    if generated.projects {
                        // A projected result type belongs to the interface.
                        // The template's own text can stay identical.
                        let item = self.resolved.world.item(generated.subject);
                        let subject = self.declaration(item.file, item.node)?;
                        if let Some(id) = self.sigs.generated_impl_at(identity) {
                            // Member names, signatures and selected fields
                            // can change solely through a helper edit.
                            let methods = &self.sigs.impls.unrecorded()[id.0 as usize].methods;
                            let rows = methods
                                .iter()
                                .map(|&f| {
                                    let key = self.sigs.generated_fn(f)?;
                                    Some((key, self.revision(&Key::Fn(key))?))
                                })
                                .collect::<Option<Vec<_>>>()?;
                            return Some(hash(&(header, subject, rows)));
                        }
                        return Some(hash(&(header, subject)));
                    }
                    return Some(header);
                }
                let (file, node) = identities.locate(identity)?;
                self.declaration(file, node)
            }
            Key::ImplsOf(identity) => {
                let id = identities.item_of(identity)?;
                let of = self.sigs.impls_of.unrecorded();
                let answer = || self.implementations(of.get(&id).map(|v| &v[..]));
                Some(self.impls_of.get(id.0, answer))
            }
            Key::Blanket(k) => {
                // Most names have no blanket candidate. Empty answers
                // share one revision, while the key still names the lookup.
                static EMPTY: OnceLock<Revision> = OnceLock::new();
                Some(match self.sigs.blanket_by_name.get(k) {
                    Some(ids) if !ids.is_empty() => self.implementations(Some(ids)),
                    _ => *EMPTY.get_or_init(|| self.implementations(None)),
                })
            }
            Key::ImplsOfTrait(identity) => {
                let id = identities.item_of(identity)?;
                let of = self.sigs.impls_of_trait.unrecorded();
                let answer = || self.implementations(of.get(&id).map(|v| &v[..]));
                Some(self.impls_of_trait.get(id.0, answer))
            }
            Key::File(identity) => {
                let file = identities.file_of(identity)?;
                Some(self.files.get(file.0, || self.file(file)))
            }
            Key::Std => Some(self.revisions.std),
            Key::Body(identity) => {
                let (file, node) = identities.locate(identity)?;
                let decl = self.resolved.world.file(file).parsed.tree.node(node);
                Some(self.revisions.content(self.resolved, file, decl))
            }
            Key::Imports(identity) => {
                let file = identities.file_of(identity)?;
                Some(self.imports.get(file.0, || self.imports(file)))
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
    fn implementations(&self, impls: Option<&[ImplId]>) -> Revision {
        let identities = self.identities();
        let mut all: Vec<(Option<Identity>, Option<Revision>)> = impls
            .into_iter()
            .flatten()
            .map(|id| {
                let d = &self.sigs.impls.unrecorded()[id.0 as usize];
                if let Some(key) = self.sigs.generated_impl(*id) {
                    return (Some(key), self.revision(&Key::Impl(key)));
                }
                (
                    identities.of(d.file, d.node),
                    self.declaration(d.file, d.node),
                )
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
            4 => hash(&(4u8, self.impl_equalities)),
            _ => {
                let mut all: Vec<_> = self
                    .sigs
                    .universal_methods()
                    .filter_map(|(name, id)| {
                        let (file, node) = self.sigs.fns.original_location(id.0 as usize)?;
                        Some((name, identities.of(file, node)))
                    })
                    .collect();
                all.sort_unstable();
                hash(&(5u8, all))
            }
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
