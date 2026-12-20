//! A closed library's merged signatures, including the information
//! deliberately omitted by the per-file replay format. The prefix is
//! extended in place, never imported as a shard.
use super::{DeclStart, TypesPrefix, items};
use proverb_resolve::StdPrefix;
use std::sync::Arc;

impl TypesPrefix {
    pub fn encode_library(&self) -> Result<Vec<u8>, postcard::Error> {
        let s = self.merged.signatures();
        postcard::to_allocvec(&(
            s,
            &self.reports,
            &s.held_inline,
            &s.invalid_associated_traits,
            &*s.short_heads,
            &*s.identities,
            &s.foreign_aliases,
            s.model_trait,
            s.list_adt,
            s.drop_trait,
            s.unreachable,
            &s.coherence_parameters,
            &s.aliases,
            &s.defaults,
            &s.diags,
            s.interner.frozen_lists(),
        ))
    }

    pub fn decode_library(std: &StdPrefix, bytes: &[u8]) -> Option<Self> {
        let (
            mut sigs,
            reports,
            held,
            invalid,
            heads,
            ids,
            foreign,
            model,
            list,
            drop_trait,
            unreachable,
            coherence,
            aliases,
            defaults,
            diags,
            lists,
        ): (items::Sigs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) =
            postcard::from_bytes(bytes).ok()?;
        if sigs.target != std.target() {
            return None;
        }
        sigs.interner.resume(lists)?;
        sigs.held_inline = held;
        sigs.invalid_associated_traits = invalid;
        sigs.short_heads = Arc::new(heads);
        sigs.identities = Arc::new(ids);
        sigs.foreign_aliases = foreign;
        sigs.model_trait = model;
        sigs.list_adt = list;
        sigs.drop_trait = drop_trait;
        sigs.unreachable = unreachable;
        sigs.coherence_parameters = coherence;
        sigs.aliases = aliases;
        sigs.defaults = defaults;
        sigs.diags = diags;
        items::index_impls(&mut sigs);
        let resolved = std.resolved();
        Some(Self {
            end: DeclStart {
                items: resolved.world.items.len(),
                impls: sigs.impls.len(),
                fns: sigs.fns.len(),
            },
            identities: sigs.identities.clone(),
            merged: items::Merged::done(sigs, resolved),
            reports,
        })
    }
}
