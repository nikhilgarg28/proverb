use crate::HashMap;
use crate::{Names, lower::LoweredFunction};
use blake3::Hasher;
use proverb_core::{TypedPostcondition, proof_kernel::Definition};
use proverb_resolve::{ItemId, Resolved};
use proverb_syntax::Node;
use proverb_types::keys::{Current, Key};
use proverb_types::{
    Checked, FnId,
    identity::Identity,
    replay::{Reuse, Revision, SourceCache},
};
use serde::{Deserialize, Serialize};

/// What every lowering may consult of [`Names`] besides the names of the
/// declarations it records: the permission and lifetime tables, each
/// entry by identity, in order (RFC 0056).
pub(crate) fn names_revision(resolved: &Resolved, checked: &Checked, names: &Names) -> Revision {
    let sigs = &checked.sigs;
    let identities = &sigs.identities;
    let world = &resolved.world;
    let function = |id: &FnId| {
        let f = &sigs.fns[id.0 as usize];
        identities.of(f.file, f.node)
    };
    let item = |id: &ItemId| identities.item(world, *id);
    let implementation = |id: &proverb_types::ImplId| {
        let d = &sigs.impls[id.0 as usize];
        identities.of(d.file, d.node)
    };
    fn sorted<T: Ord>(mut all: Vec<T>) -> Vec<T> {
        all.sort();
        all
    }
    let functions = |set: &HashMap<FnId, Vec<proverb_core::Param>>| {
        sorted(
            set.iter()
                .map(|(id, params)| {
                    (
                        function(id),
                        serde_json::to_string(params).unwrap_or_default(),
                    )
                })
                .collect(),
        )
    };
    let items = |set: &std::collections::HashSet<ItemId>| sorted(set.iter().map(item).collect());
    let tables = (
        sorted(
            names
                .logical_types
                .iter()
                .map(|(id, n)| (item(id), n.clone()))
                .collect(),
        ),
        items(&names.abstract_logical_types),
        items(&names.std_logical_props),
        sorted(
            names
                .std_implementations
                .iter()
                .map(implementation)
                .collect(),
        ),
        functions(&names.lifetime_needs),
        functions(&names.lifetime_gives),
        sorted(
            names
                .ordinary_permissions
                .iter()
                .map(|(id, p)| (function(id), p.inputs, p.output))
                .collect(),
        ),
        sorted(
            names
                .deed_steps
                .iter()
                .map(|&n| function(&FnId(n)))
                .collect(),
        ),
        items(&names.deed_records),
        items(&names.erased_permission_heads),
        sorted(
            names
                .permission_layouts
                .iter()
                .map(|(id, l)| (item(id), l.clone()))
                .collect(),
        ),
        names.has_permission_fields,
        sorted(
            names
                .lifetime_bindings
                .iter()
                .map(|(id, b)| (function(id), serde_json::to_string(b).unwrap_or_default()))
                .collect(),
        ),
        names
            .shared_scope
            .map(|(a, b)| (function(&a), function(&b))),
        names
            .mutable_scope
            .map(|(a, b)| (function(&a), function(&b))),
    );
    let mut hash = Hasher::new();
    serde_json::to_writer(&mut hash, &tables).expect("name tables are serializable");
    *hash.finalize().as_bytes()
}

/// Where a body's lowered entries are filed (RFC 0056): the lists of keys
/// stored for its text, then the entry of the list whose revisions are
/// this build's.
pub(crate) fn lists_at(content: Revision) -> Revision {
    let mut hash = Hasher::new();
    hash.update(b"lowered lists");
    hash.update(&content);
    *hash.finalize().as_bytes()
}

pub(crate) fn entry_at(content: Revision, revision: Revision) -> Revision {
    let mut hash = Hasher::new();
    hash.update(b"lowered entry");
    hash.update(&content);
    hash.update(&revision);
    *hash.finalize().as_bytes()
}

/// The revision of a lowered entry's keys: their revisions, the Core name
/// of each function and item they name, the names of the functions
/// declared inside the body, and the name tables.
pub(crate) fn lowered_revision(
    current: &Current<'_>,
    keys: &[Key],
    names: &Names,
    nested: &[String],
    tables: Revision,
) -> Option<Revision> {
    let mut hash = Hasher::new();
    hash.update(&current.list(keys)?);
    for key in keys {
        let name = match (current.function(key), current.item(key)) {
            (Some(id), _) => names.fns.get(&id),
            (_, Some(id)) => names.items.get(&id),
            _ => None,
        };
        serde_json::to_writer(&mut hash, &name).expect("core names are serializable");
    }
    serde_json::to_writer(&mut hash, nested).expect("core names are serializable");
    hash.update(&tables);
    Some(*hash.finalize().as_bytes())
}

#[derive(Serialize)]
struct WriteLowered<'a> {
    node: u32,
    start: u32,
    typed: bool,
    function: &'a LoweredFunction,
}

#[derive(Deserialize)]
struct ReadLowered {
    node: u32,
    start: u32,
    typed: bool,
    function: LoweredFunction,
}

pub(crate) fn encode_lowered(
    typed: bool,
    function: &LoweredFunction,
    decl: Node<'_>,
) -> Option<Vec<u8>> {
    // MessagePack with field names: Core skips absent fields when
    // writing, which a format without names cannot read back
    rmp_serde::to_vec_named(&WriteLowered {
        node: decl.index(),
        start: decl.span().start,
        typed,
        function,
    })
    .ok()
}

/// A stored lowered body: an error if it cannot be read back (which
/// `--verify-incremental` reports: a body nested past the reader's depth
/// limit would otherwise be lowered again in every build, unnoticed),
/// none if it is read but has moved in ways it cannot follow.
pub(crate) fn decode_lowered(
    bytes: &[u8],
    decl: Node<'_>,
) -> Result<Option<(bool, LoweredFunction)>, rmp_serde::decode::Error> {
    let read: ReadLowered = rmp_serde::from_slice(bytes)?;
    Ok(relocate_lowered(read, decl))
}

fn relocate_lowered(read: ReadLowered, decl: Node<'_>) -> Option<(bool, LoweredFunction)> {
    let ReadLowered {
        node,
        start,
        typed,
        mut function,
    } = read;
    // Literal symbols use file deed indices, and typed proof metadata
    // contains both source nodes and byte spans. Recompute when these
    // position-dependent artifacts move.
    if !function.literals.is_empty() && decl.index() != node
        || !function.proofs.events.is_empty()
            && (decl.index() != node || decl.span().start != start)
    {
        return None;
    }
    if let Some(markers) = &mut function.source_scopes {
        markers.relocate_locations(node, decl.index(), decl.end_index())?;
    }
    for site in &mut function.charter_sites {
        for source in std::iter::once(&mut site.source)
            .chain(site.snapshots.iter_mut().map(|capture| &mut capture.source))
            .chain(site.snapshot_binding.iter_mut())
        {
            let relative = source.checked_sub(node)?;
            *source = decl
                .index()
                .checked_add(relative)
                .filter(|i| *i < decl.end_index())?;
        }
    }
    Some((typed, function))
}

/// Proof recipes are replayed against the current admitted environment,
/// and their definitions are admitted by the kernel again.
pub(crate) struct ProofCache<'a> {
    store: &'a dyn SourceCache,
    current: Option<&'a Current<'a>>,
    admitted: Hasher,
    pub reuse: Reuse,
}

#[derive(Serialize, Deserialize)]
pub(crate) struct ProofSnapshot {
    pub definition: Definition,
    pub level: u32,
    pub arity: Option<usize>,
    pub predicate: Option<TypedPostcondition>,
    pub postcondition: Option<TypedPostcondition>,
    #[serde(default)]
    pub charter_body: Option<proverb_core::Stmt>,
}

impl<'a> ProofCache<'a> {
    pub fn new(store: &'a dyn SourceCache, current: Option<&'a Current<'a>>) -> Self {
        Self {
            store,
            current,
            admitted: Hasher::new(),
            reuse: Reuse::default(),
        }
    }

    pub fn observe(&mut self, definition: &Definition) {
        serde_json::to_writer(&mut self.admitted, definition)
            .expect("logical definitions are serializable");
    }

    /// A function's text with the revisions of what its typed body read
    /// (RFC 0056): what its proofs start from, besides the definitions
    /// admitted before them.
    pub fn source(&self, checked: &Checked, function: FnId) -> Option<Revision> {
        let current = self.current?;

        let mut hash = Hasher::new();
        hash.update(&checked.content(function)?);
        hash.update(&current.list(checked.body_keys(function)?)?);
        Some(*hash.finalize().as_bytes())
    }

    pub fn key(&self, source: Revision, input: &impl Serialize) -> Revision {
        let mut hash = self.admitted.clone();
        hash.update(&source);
        serde_json::to_writer(&mut hash, input).expect("proof inputs are serializable");
        *hash.finalize().as_bytes()
    }

    pub fn read(
        &mut self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        revision: Revision,
    ) -> Option<ProofSnapshot> {
        let hit = self
            .store
            .read(stage, archive, slot, revision)
            .and_then(|bytes| serde_json::from_slice(&bytes).ok());
        self.reuse.reused += usize::from(hit.is_some());
        self.reuse.recomputed += usize::from(hit.is_none());
        hit
    }

    pub fn write(
        &self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        revision: Revision,
        snapshot: &ProofSnapshot,
    ) {
        if let Ok(bytes) = serde_json::to_vec(snapshot) {
            self.store.write(stage, archive, slot, revision, bytes);
        }
    }
}
