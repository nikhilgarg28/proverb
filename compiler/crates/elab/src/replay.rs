use crate::{Names, lower::LoweredFunction};
use blake3::Hasher;
use proverb_core::{TypedPostcondition, proof_kernel::Definition};
use proverb_syntax::Node;
use proverb_types::{
    Body, Checked, FnId,
    replay::{Reuse, Revision, SourceCache, SourceKey},
};
use serde::{Deserialize, Serialize};

mod proof_nodes;

/// Runtime scalar lowering embeds core names, not the current declaration IDs.
/// Keep logical obligations and intrinsic selection on the full revision path.
pub(crate) fn scalar_lowered_key(
    revision: Revision,
    id: FnId,
    body: &Body,
    names: &Names,
) -> Option<Revision> {
    let mut hash = Hasher::new_derive_key("Proverb lowered scalar body v1");
    hash.update(&revision);
    let mut calls: Vec<_> = body.calls.iter().collect();
    calls.sort_unstable_by_key(|(node, _)| **node);
    for id in std::iter::once(id).chain(calls.into_iter().map(|(_, call)| call.function)) {
        if names.borrowed_lifetime_needs.contains_key(&id)
            || names.lifetime_gives.contains_key(&id)
            || names.lifetime_bindings.contains_key(&id)
        {
            return None;
        }
        let name = names.fns.get(&id)?;
        hash.update(&(name.len() as u64).to_le_bytes());
        hash.update(name.as_bytes());
    }
    Some(*hash.finalize().as_bytes())
}

pub(crate) fn lowered_key(
    revision: Revision,
    id: FnId,
    body: &Body,
    names: &Names,
    resolved: &proverb_resolve::Resolved,
    checked: &Checked,
    decl: Node<'_>,
) -> Revision {
    let mut hash = Hasher::new();
    hash.update(&revision);
    let mut callees: Vec<_> = body.calls.values().map(|call| call.function).collect();
    // fn_called can use a resolved block-local declaration directly when
    // the typed call table has no entry. Observe the same binding and name.
    if !checked.sigs.local_fns.is_empty() {
        let file = checked.sigs.fns[id.0 as usize].file;
        let uses = &resolved.files[file.0 as usize].uses;
        let start = uses.partition_point(|u| u.at < decl.index());
        let end = uses.partition_point(|u| u.at < decl.end_index());
        for name in &uses[start..end] {
            if let proverb_resolve::Def::Local(local) = name.def
                && let Some(callee) = checked.sigs.local_fns.get(&(file, local.decl))
            {
                callees.push(*callee);
            }
        }
    }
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
    node_count: u32,
    span_len: u32,
    typed: bool,
    function: &'a LoweredFunction,
}

#[derive(Deserialize)]
struct ReadLowered {
    node_count: u32,
    span_len: u32,
    typed: bool,
    function: LoweredFunction,
}

pub(crate) fn encode_lowered(
    typed: bool,
    function: &mut LoweredFunction,
    decl: Node<'_>,
) -> Option<Vec<u8>> {
    let node = decl.index();
    let end = decl.end_index();
    let node_count = end.checked_sub(node)?;
    let span = decl.span();
    if function
        .proofs
        .origins
        .iter()
        .any(|(_, at)| at.start < span.start || at.start > at.end || at.end > span.end)
    {
        return None;
    }
    let mut normalized_proofs = None;
    if !function.proofs.events.is_empty() {
        let mut plan = function.proofs.clone();
        proof_nodes::relocate(&mut plan, node, 0, node_count)?;
        normalized_proofs = Some(plan);
    }
    let mut markers = None;
    if let Some(original) = &function.source_scopes {
        let mut normalized = original.clone();
        normalized.relocate_locations(node, 0, node_count)?;
        markers = function.source_scopes.replace(normalized);
    }
    let saved_proofs = normalized_proofs.map(|plan| std::mem::replace(&mut function.proofs, plan));
    for (_, origin) in &mut function.proofs.origins {
        origin.start -= span.start;
        origin.end -= span.start;
    }
    let bytes = rmp_serde::to_vec_named(&WriteLowered {
        node_count,
        span_len: span.end - span.start,
        typed,
        function,
    });
    for (_, origin) in &mut function.proofs.origins {
        origin.start += span.start;
        origin.end += span.start;
    }
    if let Some(saved) = saved_proofs {
        function.proofs = saved;
    }
    if markers.is_some() {
        function.source_scopes = markers;
    }
    bytes.ok()
}

pub(crate) fn decode_lowered(bytes: &[u8], decl: Node<'_>) -> Option<(bool, LoweredFunction)> {
    read_at(bytes, decl.index(), decl.span(), decl.end_index())
}

fn read_at(
    bytes: &[u8],
    current_node: u32,
    span: proverb_syntax::Span,
    current_end: u32,
) -> Option<(bool, LoweredFunction)> {
    let ReadLowered {
        node_count,
        span_len,
        typed,
        mut function,
    } = rmp_serde::from_slice(bytes).ok()?;
    // Typed proof metadata contains both source nodes and byte spans.
    if span.end.checked_sub(span.start)? != span_len
        || current_end.checked_sub(current_node)? != node_count
    {
        return None;
    }
    if !function.proofs.events.is_empty() {
        proof_nodes::relocate(&mut function.proofs, 0, current_node, node_count)?;
    }
    for (_, origin) in &mut function.proofs.origins {
        if origin.start > origin.end || origin.end > span_len {
            return None;
        }
        origin.start += span.start;
        origin.end += span.start;
    }
    if let Some(markers) = &mut function.source_scopes {
        markers.relocate_locations(0, current_node, current_end)?;
    }
    Some((typed, function))
}

/// Compare the artifact that normal replay would return at the current source
/// position with a fresh lowering. An inapplicable old encoding is a cache miss.
pub fn lowered_replay_agrees(stored: &[u8], fresh: &[u8]) -> bool {
    let Ok(current) = rmp_serde::from_slice::<ReadLowered>(fresh) else {
        return false;
    };
    let Some((typed, function)) = read_at(
        stored,
        0,
        proverb_syntax::Span::new(0, current.span_len),
        current.node_count,
    ) else {
        return true;
    };
    typed == current.typed && function == current.function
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
        module: usize,
        slot: usize,
        revision: Revision,
    ) -> Option<ProofSnapshot> {
        let started = std::time::Instant::now();
        let hit = self
            .store
            .read(stage, module, slot, SourceKey::Graph(revision))
            .and_then(|bytes| serde_json::from_slice(&bytes).ok());
        self.reuse.record(hit.as_ref().map(|_| started.elapsed()));
        hit
    }

    pub fn write(
        &self,
        stage: &'static str,
        module: usize,
        slot: usize,
        revision: Revision,
        snapshot: &ProofSnapshot,
    ) {
        if let Ok(bytes) = serde_json::to_vec(snapshot) {
            self.store
                .write(stage, module, slot, SourceKey::Graph(revision), bytes);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::lower::{PatternNames, ProofSites};

    #[test]
    fn binary_proof_sites_preserve_structural_match_paths() {
        let mut sites = ProofSites::default();
        sites
            .match_names
            .insert(vec![2, 0, 3], PatternNames::ScalarEquality(vec![17, 22]));
        let bytes = rmp_serde::to_vec_named(&sites).unwrap();
        let decoded = rmp_serde::from_slice::<ProofSites>(&bytes).unwrap();
        assert!(sites == decoded);
    }
}
