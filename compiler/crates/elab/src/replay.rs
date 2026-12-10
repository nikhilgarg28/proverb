use crate::{Names, lower::LoweredFunction};
use blake3::Hasher;
use proverb_core::{TypedPostcondition, proof_kernel::Definition};
use proverb_syntax::Node;
use proverb_types::{
    Body, Checked, FnId,
    identity::Identity,
    replay::{Reuse, Revision, SourceCache},
};
use serde::{Deserialize, Serialize};

pub(crate) fn local_names(checked: &Checked, names: &Names) -> Revision {
    // Lowering can also look up nested callees directly from the resolved
    // local binding. Their generated core names contain syntax positions.
    let mut ids: Vec<_> = checked.sigs.local_fns.values().copied().collect();
    ids.sort_unstable_by_key(|id| id.0);
    let mut hash = Hasher::new();
    for id in ids {
        serde_json::to_writer(&mut hash, &(id.0, names.fns.get(&id)))
            .expect("core names are serializable");
    }
    *hash.finalize().as_bytes()
}

pub(crate) fn lowered_key(
    revision: Revision,
    local_names: Revision,
    id: FnId,
    body: &Body,
    names: &Names,
) -> Revision {
    let mut hash = Hasher::new();
    hash.update(&revision);
    hash.update(&local_names);
    let mut callees: Vec<_> = body.calls.values().map(|call| call.function).collect();
    callees.sort_unstable_by_key(|id| id.0);
    callees.dedup();
    for id in std::iter::once(id).chain(callees) {
        serde_json::to_writer(&mut hash, &(id.0, names.fns.get(&id)))
            .expect("callee names are serializable");
    }
    *hash.finalize().as_bytes()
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
    serde_json::to_vec(&WriteLowered {
        node: decl.index(),
        start: decl.span().start,
        typed,
        function,
    })
    .ok()
}

pub(crate) fn decode_lowered(bytes: &[u8], decl: Node<'_>) -> Option<(bool, LoweredFunction)> {
    let ReadLowered {
        node,
        start,
        typed,
        mut function,
    } = serde_json::from_slice(bytes).ok()?;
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
    pub fn new(store: &'a dyn SourceCache) -> Self {
        Self {
            store,
            admitted: Hasher::new(),
            reuse: Reuse::default(),
        }
    }

    pub fn observe(&mut self, definition: &Definition) {
        serde_json::to_writer(&mut self.admitted, definition)
            .expect("logical definitions are serializable");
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
