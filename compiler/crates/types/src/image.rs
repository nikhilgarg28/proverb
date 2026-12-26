//! The standard library's signatures as the toolchain stores them. Its
//! types and declarations keep their numbers, which are the same in every
//! program. A file's signatures stored between builds are another matter:
//! they are renumbered when they are read, and hold less (`replay`).

use super::*;
use std::collections::HashSet;
use std::sync::Arc;

/// What [`Sigs`] leaves out where it is written: all but the indices by
/// implementation, which are made again.
#[derive(serde::Serialize, serde::Deserialize)]
struct Rest {
    #[serde(serialize_with = "proverb_syntax::hash::sorted_map")]
    held_inline: finite::HeldInline,
    #[serde(serialize_with = "proverb_syntax::hash::sorted_set")]
    invalid_associated_traits: HashSet<ItemId>,
    short_heads: associated::HeadIndex,
    foreign_aliases: record::ItemTable<Ty>,
    model_trait: Option<ItemId>,
    list_adt: Option<ItemId>,
    drop_trait: Option<ItemId>,
    unreachable: Option<ItemId>,
    coherence_parameters: FastMap<ItemId, Vec<GenericKind>>,
    aliases: record::ItemTable<(FileId, u32)>,
    defaults: record::Map<record::AtKey, Ty>,
    diags: Vec<(FileId, Diagnostic)>,
    arena: ty::Resume,
}

impl Rest {
    fn of(sigs: &Sigs) -> Rest {
        // Every field is named, so that a new one has to say where it goes.
        let Sigs {
            held_inline,
            invalid_associated_traits,
            short_heads,
            foreign_aliases,
            interner,
            model_trait,
            list_adt,
            drop_trait,
            unreachable,
            coherence_parameters,
            aliases,
            defaults,
            diags,
            // written with `Sigs`
            self_requiring_traits: _,
            target: _,
            typed_trait: _,
            adts: _,
            fns: _,
            traits: _,
            fn_of_item: _,
            local_fns: _,
            impls: _,
            values: _,
            props: _,
            interface_fns: _,
            // written beside it
            identities: _,
            // set by `items::Merged::done`
            checked_programs: _,
            done_files: _,
            // made by `items::index_impls`
            impls_of: _,
            adt_methods: _,
            impls_of_trait: _,
            primitive_methods: _,
            derived_methods: _,
        } = sigs;
        Rest {
            held_inline: held_inline.clone(),
            invalid_associated_traits: invalid_associated_traits.clone(),
            short_heads: (**short_heads).clone(),
            foreign_aliases: foreign_aliases.clone(),
            model_trait: *model_trait,
            list_adt: *list_adt,
            drop_trait: *drop_trait,
            unreachable: *unreachable,
            coherence_parameters: coherence_parameters.clone(),
            aliases: aliases.clone(),
            defaults: defaults.clone(),
            diags: diags.clone(),
            arena: interner.to_resume(),
        }
    }
}

impl TypesPrefix {
    /// The bytes [`LibrarySignatures::read`] takes.
    pub fn write(&self) -> Option<Vec<u8>> {
        let sigs = self.merged.signatures();
        let tables = postcard::to_allocvec(&(sigs, &self.reports, Rest::of(sigs))).ok()?;
        let identities = postcard::to_allocvec(&*self.identities).ok()?;
        postcard::to_allocvec(&(tables, identities)).ok()
    }
}

/// The signatures of a stored library, read without its resolution so that
/// the two can be read at the same time.
pub struct LibrarySignatures {
    sigs: Sigs,
    reports: Vec<(FileId, Diagnostic)>,
}

impl LibrarySignatures {
    /// The signatures written as `bytes`, or `None` when they are damaged.
    pub fn read(bytes: &[u8]) -> Option<Self> {
        type Tables = (Sigs, Vec<(FileId, Diagnostic)>, Rest);
        let (tables, identities): (&[u8], &[u8]) = postcard::from_bytes(bytes).ok()?;
        let (tables, identities) = std::thread::scope(|s| {
            let identities = s.spawn(|| postcard::from_bytes::<identity::Identities>(identities));
            let tables = postcard::from_bytes::<Tables>(tables).ok();
            (tables, identities.join().ok().and_then(Result::ok))
        });
        let (mut sigs, reports, rest) = tables?;
        sigs.interner.resume(rest.arena)?;
        sigs.identities = Arc::new(identities?);
        sigs.held_inline = rest.held_inline;
        sigs.invalid_associated_traits = rest.invalid_associated_traits;
        sigs.short_heads = Arc::new(rest.short_heads);
        sigs.foreign_aliases = rest.foreign_aliases;
        sigs.model_trait = rest.model_trait;
        sigs.list_adt = rest.list_adt;
        sigs.drop_trait = rest.drop_trait;
        sigs.unreachable = rest.unreachable;
        sigs.coherence_parameters = rest.coherence_parameters;
        sigs.aliases = rest.aliases;
        sigs.defaults = rest.defaults;
        sigs.diags = rest.diags;
        items::index_impls(&mut sigs);
        Some(Self { sigs, reports })
    }

    /// The prefix of these signatures and `std`, which must be the library
    /// that they were collected from.
    pub fn beside(self, std: &proverb_resolve::StdPrefix) -> Option<TypesPrefix> {
        let Self { sigs, reports } = self;
        let resolved = std.resolved();
        if sigs.target != std.target() {
            return None;
        }
        Some(TypesPrefix {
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

#[cfg(test)]
mod tests {
    use super::*;

    /// Each table of std's own hash has an order of its own, in one process
    /// too.
    #[test]
    fn the_same_library_gives_the_same_bytes() {
        let std = proverb_resolve::StdPrefix::new(proverb_target::Target::host(), 0);
        let bytes = |threads| TypesPrefix::new(&std, threads).write();
        assert!(bytes(1) == bytes(0));
    }
}
