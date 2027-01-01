//! Per-file shards import their types into another interner. A shipped
//! prefix instead resumes its own numbering and has already run the
//! declaration passes. Keep those outputs together with its signatures.
use super::{
    DeclStart, Diagnostic, FastMap, FileId, GenericKind, ItemId, Sigs, Ty, TypesPrefix, associated,
    finite, identity, items, record, replay, send, ty,
};
use proverb_resolve::StdPrefix;
use std::sync::Arc;

/// What [`Sigs`] leaves out where it is written: all but the indices by
/// implementation, which are made again.
#[derive(serde::Serialize, serde::Deserialize)]
struct Rest {
    registered_derives: Vec<(ItemId, items::Registered)>,
    library_producers: Option<Vec<u8>>,
    library_templates: Arc<[usize]>,
    methods: items::generated::LibraryMethods,
    member_quotes: Vec<((FileId, u32), Vec<items::members::Member>)>,
    hidden: Vec<(crate::FnId, Vec<Ty>)>,
    held_inline: finite::HeldInline,
    reached: send::Table,
    #[serde(serialize_with = "record::sorted_set")]
    invalid_associated_traits: std::collections::HashSet<ItemId>,
    short_heads: associated::HeadIndex,
    identities: identity::Index,
    foreign_aliases: record::ItemTable<Ty>,
    model_trait: Option<ItemId>,
    list_adt: Option<ItemId>,
    foreign_adt: Option<ItemId>,
    box_adt: Option<ItemId>,
    drop_trait: Option<ItemId>,
    unreachable: Option<ItemId>,
    coherence_parameters: FastMap<ItemId, Vec<GenericKind>>,
    aliases: record::ItemTable<(FileId, u32)>,
    defaults: record::Map<record::AtKey, Ty>,
    diags: Vec<(FileId, Diagnostic)>,
    arena: ty::Resume,
}

impl Rest {
    fn of(sigs: &Sigs) -> Result<Rest, postcard::Error> {
        // Every field is named, so that a new one has to say where it goes.
        let Sigs {
            held_inline,
            reached,
            invalid_associated_traits,
            short_heads,
            identities,
            foreign_aliases,
            interner,
            model_trait,
            list_adt,
            foreign_adt,
            box_adt,
            drop_trait,
            unreachable,
            coherence_parameters,
            aliases,
            defaults,
            diags,
            // written with `Sigs`, the functions as rows of their own
            self_requiring_traits: _,
            target: _,
            typed_trait: _,
            one_thread: _,
            adts: _,
            foreign_adts: _,
            fns: _,
            traits: _,
            fn_of_item: _,
            local_fns: _,
            // Rebuilt from the client function index. Shipped templates
            // need their own typed bodies before they can enter a prefix.
            macro_fns: _,
            declaring_templates: _,
            registered_derives,
            library_producers,
            library_templates,
            declaring_methods: _,
            closed_functions: _,
            generated,
            macro_code: _,
            code_helpers: _,
            impls: _,
            values: _,
            props: _,
            interface_fns: _,
            // set by `items::Merged::done`
            solver: _,
            done_files: _,
            done_fns: _,
            done_impls: _,
            // of a session's program, never of a library
            pending: _,
            report_reads: _,
            // made by `items::index_impls`
            impls_of: _,
            adt_methods: _,
            impls_of_trait: _,
            primitive_methods: _,
            hidden,
            hidden_reads: _,
            universal_methods: _,
        } = sigs;
        let mut registrations: Vec<_> = registered_derives
            .iter()
            .map(|(&id, r)| (id, r.clone()))
            .collect();
        registrations.sort_unstable_by_key(|(id, _)| id.0);
        let mut member_quotes: Vec<_> = generated
            .iter()
            .flat_map(|g| &g.member_quotes)
            .map(|(&site, members)| (site, members.clone()))
            .collect();
        member_quotes.sort_unstable_by_key(|((file, node), _)| (file.0, *node));
        Ok(Rest {
            library_templates: library_templates.clone(),
            library_producers: library_producers
                .as_ref()
                .map(crate::templates::Library::encode)
                .transpose()?,
            methods: items::generated::LibraryMethods::of(generated.as_deref()),
            member_quotes,
            registered_derives: registrations,
            hidden: {
                let mut all: Vec<_> = hidden
                    .iter()
                    .map(|(&id, types)| (id, types.clone()))
                    .collect();
                all.sort_by_key(|(id, _)| id.0);
                all
            },
            held_inline: held_inline.clone(),
            reached: reached.clone(),
            invalid_associated_traits: invalid_associated_traits.clone(),
            short_heads: (**short_heads).clone(),
            identities: identities.library().clone(),
            foreign_aliases: foreign_aliases.clone(),
            model_trait: *model_trait,
            list_adt: *list_adt,
            foreign_adt: *foreign_adt,
            box_adt: *box_adt,
            drop_trait: *drop_trait,
            unreachable: *unreachable,
            coherence_parameters: coherence_parameters.clone(),
            aliases: aliases.clone(),
            defaults: defaults.clone(),
            diags: diags.clone(),
            arena: interner.to_resume(),
        })
    }
}

impl TypesPrefix {
    /// The closed input for building the toolchain's private evaluator.
    pub fn library_macro_runs(
        &self,
    ) -> Result<Option<Vec<proverb_typed::TypedDecl>>, postcard::Error> {
        self.merged
            .signatures()
            .library_producers
            .as_ref()
            .map(|library| library.load().map(|p| p.runs))
            .transpose()
            .map_err(|_| postcard::Error::SerdeSerCustom)
    }

    /// Called only by the trusted toolchain reader with the section
    /// authenticated alongside these exact signatures and producer.
    pub fn with_toolchain_guest(mut self, image: bytes::Bytes) -> Self {
        self.prepared.image = Some(image);
        self
    }

    /// Written once when building the toolchain image. The secondary
    /// method indices are cheap to derive from the stored impls.
    pub fn encode_library(&self) -> Result<Vec<u8>, postcard::Error> {
        let sigs = self.merged.signatures();
        if !sigs.macro_fns.is_empty() {
            return Err(postcard::Error::SerdeSerCustom);
        }
        let rest = Rest::of(sigs)?;
        let mut header = sigs.clone();
        let functions = std::mem::take(&mut header.fns);
        let mut bytes = postcard::to_allocvec(&(header, &self.reports, rest))?;
        functions.write_image(&mut bytes)?;
        Ok(bytes)
    }

    pub fn function_image_work(&self) -> (usize, usize) {
        self.merged.signatures().fns.image_work()
    }
}

/// Signatures decoded in parallel with the corresponding resolution tables.
/// Only the loader of the same checked library can pair the two halves.
pub struct LibrarySignatures {
    sigs: Sigs,
    reports: Vec<(FileId, Diagnostic)>,
}

impl LibrarySignatures {
    pub fn decode(bytes: bytes::Bytes) -> Option<Self> {
        let ((mut sigs, reports, t), tail): ((Sigs, _, Rest), _) =
            postcard::take_from_bytes(&bytes).ok()?;
        if !sigs.fns.is_empty() {
            return None;
        }
        sigs.fns = crate::function_table::Functions::open(bytes.slice_ref(tail))?;
        sigs.interner.resume(t.arena)?;
        sigs.registered_derives = t.registered_derives.into_iter().collect();
        sigs.library_templates = t.library_templates;
        sigs.library_producers = t
            .library_producers
            .map(|data| crate::templates::Library::Stored(data.into()));
        t.methods.restore(&mut sigs);
        for ((file, node), members) in t.member_quotes {
            sigs.record_members(file, node, members);
        }
        sigs.hidden = t.hidden.into_iter().collect();
        sigs.held_inline = t.held_inline;
        sigs.reached = t.reached;
        sigs.invalid_associated_traits = t.invalid_associated_traits;
        sigs.short_heads = Arc::new(t.short_heads);
        sigs.identities = Arc::new(identity::Identities::from_library(t.identities));
        sigs.foreign_aliases = t.foreign_aliases;
        sigs.model_trait = t.model_trait;
        sigs.list_adt = t.list_adt;
        sigs.foreign_adt = t.foreign_adt;
        sigs.box_adt = t.box_adt;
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
            prepared: Default::default(),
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

#[test]
fn typed_image_keeps_ids_and_reads_only_requested_functions() {
    use crate::{
        FnId,
        record::{Dep, scoped},
    };
    let std = StdPrefix::organized(proverb_target::Target::host(), 1);
    let clean = TypesPrefix::new(&std, 1);
    let bytes = bytes::Bytes::from(clean.encode_library().unwrap());
    assert!(LibrarySignatures::decode(bytes.slice(..bytes.len() - 1)).is_none());
    let decoded = LibrarySignatures::decode(bytes)
        .unwrap()
        .bind(&std)
        .unwrap();
    let original = &clean.merged.signatures().fns;
    let mut client = decoded.merged.signatures().fns.clone();
    let n = original.len();
    assert!(n > 1);
    assert!(client.locations().eq(original.locations()));
    assert_eq!(client.name(n - 1), original[n - 1].name);
    let row = original[0].clone();
    let (id, deps) = scoped(|| client.push(row));
    assert_eq!(id, FnId(n as u32));
    assert!(deps.is_empty());
    let mut suffix = client.indexed_from(n);
    assert_eq!(suffix.next().unwrap().0, n);
    assert!(suffix.next().is_none());
    drop(suffix);
    assert_eq!(decoded.function_image_work(), (n, 0));
    for i in [n, n - 1] {
        let (_, deps) = scoped(|| &client[i]);
        assert_eq!(deps, vec![Dep::Fn(FnId(i as u32))]);
    }
    assert_eq!(decoded.function_image_work(), (n, 1));
    client[n].name.push('!');
    assert_eq!(client[n - 1].name, original[n - 1].name);
    assert_eq!(decoded.function_image_work(), (n, 1));
    let flat = postcard::to_allocvec(&client).unwrap();
    let copy: crate::function_table::Functions = postcard::from_bytes(&flat).unwrap();
    assert_eq!(copy.len(), n + 1);
    assert_eq!(copy[n].name, client[n].name);
    assert_eq!(decoded.function_image_work(), (n, n));
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A table with a random hash has an order of its own, in one process
    /// too, and what is stored may not differ from run to run.
    #[test]
    fn the_same_library_gives_the_same_bytes() {
        let std = StdPrefix::organized(proverb_target::Target::host(), 0);
        let bytes = |threads| TypesPrefix::new(&std, threads).encode_library().unwrap();
        assert!(bytes(1) == bytes(0));
    }
}

#[test]
fn registered_producer_survives_a_checked_library_prefix() {
    use crate::items::Merged;
    use proverb_resolve::{PackageSource, resolve};
    // Exercise both real package boundaries without shipping a test trait.
    // The client can see the re-export but cannot name the producer.
    let mut foundation = proverb_resolve::foundation();
    let (_, text) = foundation
        .files
        .iter_mut()
        .find(|(path, _)| path.ends_with("cmp/mod.prvb"))
        .unwrap();
    let producer = r#"
use foundation::macros::{Struct, Impl};
pub trait Gate {}
pub trait Label: Gate {
    fn label(&self) -> (r: u32) gives(@(r == 43u32));
    fn again(&self) -> (r: u32) gives(@(r == 43u32)) { self.label() }
}
fn value() -> (r: u32) gives(@(r == 43u32)) { 43u32 }
derive Label using attach;
macro fn attach<S>(s: Struct<S>) -> Impl<S: Label> {
    `impl Label for S { fn label(&self) -> (result: u32) gives(@(result == 43u32)) { let n # (h) = value(); return n # (h); } }`
}
"#;
    *text = format!("{}{producer}", text.as_str()).into();
    let mut standard = proverb_resolve::standard();
    let (_, text) = standard
        .files
        .iter_mut()
        .find(|(path, _)| path.ends_with("cmp.prvb"))
        .unwrap();
    *text = format!(
        "{}\npub use foundation::cmp::{{Gate, Label}};\n",
        text.as_str()
    )
    .into();
    let inputs = vec![foundation, standard];
    let lib = resolve(inputs.clone());
    assert_eq!(lib.errors(), 0, "{}", lib.render());
    let mut sigs = crate::items::collect(&lib, 1);
    sigs.target = proverb_target::Target::host();
    Arc::make_mut(&mut sigs.identities).freeze();
    crate::derive(&crate::Reader::new(&lib), &mut sigs);
    assert!(sigs.diags.is_empty(), "{:?}", sigs.diags);
    let make = |sigs: Sigs| TypesPrefix {
        prepared: Default::default(),
        sources: replay::LibrarySources::new(&lib),
        end: DeclStart {
            items: lib.world.items.len(),
            impls: sigs.impls.len(),
            fns: sigs.fns.len(),
        },
        identities: sigs.identities.clone(),
        merged: Merged::done(sigs, &lib),
        reports: vec![],
    };
    let bytes = make(sigs).encode_library().unwrap();
    let prefix = make(LibrarySignatures::decode(bytes.into()).unwrap().sigs);
    // The new impl has library syntax but was not present at freeze time.
    // It must overlap a competing written impl exactly as two written ones do.
    let client = r#"use std::cmp::{Gate, Label};
#[derive(Label)]
struct Example {}
impl Gate for Example {}
impl Label for Example { fn label(&self) -> (r: u32) gives(@(r == 43u32)) { 43u32 } }
"#;
    let mut src = inputs.clone();
    src.extend(PackageSource::from_example(client));
    let r = resolve(src);
    assert_eq!(r.errors(), 0, "{}", r.render());
    let (c, _) = crate::check_for_export(&prefix, &r, 1, proverb_target::Target::host(), None);
    let report = c.render(&r);
    assert!(
        report.contains("overlapping implementations of `Label`"),
        "{report}"
    );
    assert!(report.contains("example/main.prvb:2:"), "{report}");
    let mut src = inputs.clone();
    src.extend(PackageSource::from_example(
        "use std::cmp::Label;\n#[derive(Label)]\nstruct Example {}",
    ));
    let r = resolve(src);
    assert_eq!(r.errors(), 0, "{}", r.render());
    let (c, _) = crate::check_for_export(&prefix, &r, 1, proverb_target::Target::host(), None);
    let report = c.render(&r);
    assert_eq!(c.errors(), 1, "{report}");
    assert!(
        report.contains("Gate") && report.contains("example/main.prvb:2:"),
        "{report}"
    );
    for expected in [1, 0, 1] {
        let client = if expected == 1 {
            "use std::cmp::{Gate, Label}; #[derive(Label)] struct Example {} impl Gate for Example {} fn main() -> u32 { let x = Example {}; x.again() }"
        } else {
            "struct Example {} fn main() -> u32 { 0u32 }"
        };
        let mut src = inputs.clone();
        src.extend(PackageSource::from_example(client));
        let r = resolve(src);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let (c, _) = crate::check_for_export(&prefix, &r, 1, proverb_target::Target::host(), None);
        assert_eq!(c.errors(), 0, "{}", c.render(&r));
        let mut implementations = 0;
        let mut methods = 0;
        for (_, d) in crate::typed_out::into_trees(&r, c) {
            let d = d.unwrap();
            match &d.kind {
                proverb_typed::DeclKind::Impl(_) => implementations += 1,
                proverb_typed::DeclKind::Fn(f) if d.path_of(d.path).ends_with("::label") => {
                    assert!(f.body.is_some());
                    assert!(r.world.beside_std(proverb_resolve::FileId(d.file)));
                    methods += 1;
                }
                _ => {}
            }
        }
        assert_eq!((implementations, methods), (expected * 2, expected));
    }
}
