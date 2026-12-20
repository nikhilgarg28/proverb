//! Per-file shards import their types into another interner. A shipped
//! prefix instead resumes its own numbering and has already run the
//! declaration passes. Keep those outputs together with its signatures.
use super::{
    DeclStart, Diagnostic, FastMap, FileId, GenericKind, ItemId, List, Sigs, Ty, TypesPrefix,
    associated, finite, identity, items, record, replay,
};
use proverb_resolve::StdPrefix;
use std::sync::Arc;

#[derive(serde::Serialize, serde::Deserialize)]
struct Tables {
    held_inline: finite::HeldInline,
    invalid_associated_traits: std::collections::HashSet<ItemId>,
    short_heads: associated::HeadIndex,
    identities: identity::Index,
    foreign_aliases: record::ItemTable<Ty>,
    model_trait: Option<ItemId>,
    list_adt: Option<ItemId>,
    drop_trait: Option<ItemId>,
    unreachable: Option<ItemId>,
    coherence_parameters: FastMap<ItemId, Vec<GenericKind>>,
    aliases: record::ItemTable<(FileId, u32)>,
    defaults: record::Map<record::AtKey, Ty>,
    diags: Vec<(FileId, Diagnostic)>,
    lists: Vec<List>,
}

impl TypesPrefix {
    /// Written once when building the toolchain image. The secondary
    /// method indices are cheap to derive from the stored impls.
    pub fn encode_library(&self) -> Result<Vec<u8>, postcard::Error> {
        let s = self.merged.signatures();
        let tables = Tables {
            held_inline: s.held_inline.clone(),
            invalid_associated_traits: s.invalid_associated_traits.clone(),
            short_heads: (*s.short_heads).clone(),
            identities: s.identities.library().clone(),
            foreign_aliases: s.foreign_aliases.clone(),
            model_trait: s.model_trait,
            list_adt: s.list_adt,
            drop_trait: s.drop_trait,
            unreachable: s.unreachable,
            coherence_parameters: s.coherence_parameters.clone(),
            aliases: s.aliases.clone(),
            defaults: s.defaults.clone(),
            diags: s.diags.clone(),
            lists: s.interner.frozen_lists(),
        };
        postcard::to_allocvec(&(s, &self.reports, tables))
    }
}

/// Signatures decoded in parallel with the corresponding resolution tables.
/// Only the loader of the same checked library can pair the two halves.
pub struct LibrarySignatures {
    sigs: Sigs,
    reports: Vec<(FileId, Diagnostic)>,
}

impl LibrarySignatures {
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let (mut sigs, reports, t): (Sigs, _, Tables) = postcard::from_bytes(bytes).ok()?;
        sigs.interner.resume(t.lists)?;
        sigs.held_inline = t.held_inline;
        sigs.invalid_associated_traits = t.invalid_associated_traits;
        sigs.short_heads = Arc::new(t.short_heads);
        sigs.identities = Arc::new(identity::Identities::from_library(t.identities));
        sigs.foreign_aliases = t.foreign_aliases;
        sigs.model_trait = t.model_trait;
        sigs.list_adt = t.list_adt;
        sigs.drop_trait = t.drop_trait;
        sigs.unreachable = t.unreachable;
        sigs.coherence_parameters = t.coherence_parameters;
        sigs.aliases = t.aliases;
        sigs.defaults = t.defaults;
        sigs.diags = t.diags;
        items::index_impls(&mut sigs);
        Some(Self { sigs, reports })
    }

    pub fn bind(self, std: &StdPrefix) -> Option<TypesPrefix> {
        let Self { sigs, reports } = self;
        if sigs.target != std.target() {
            return None;
        }
        let resolved = std.resolved();
        Some(TypesPrefix {
            end: DeclStart {
                items: resolved.world.items.len(),
                impls: sigs.impls.len(),
                fns: sigs.fns.len(),
            },
            identities: sigs.identities.clone(),
            sources: replay::LibrarySources::new(resolved),
            merged: items::Merged::done(sigs, resolved),
            reports,
        })
    }
}
