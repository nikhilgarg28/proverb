//! Elaboration: a checked surface program to the core of chapter 13.
//!
//! This covers the first slice of the compiler plan, plain programs: `u32`,
//! `bool` and `()`; structs and enums of them; functions whose parameters
//! are taken by value, `&` or `&mut`; methods; `let`, assignment to a local,
//! `if`, `match` on an enum by value, `loop`, `while`, `break`, `continue`,
//! `return`; arithmetic, comparisons and `assert`. Everything it does not
//! cover yet is reported where it is written, as P0300, and the function
//! that holds it is left out of the core program. What `ELABORATION.md`
//! says is the reference.
//!
//! The core program is then checked by the core checker. A program the
//! front end accepts and the core checker rejects is reported as P0301:
//! the front end does not yet check ownership, so the core is where a use
//! after a move is found.

mod cleanup;
pub mod codes;
pub mod from_source;
pub mod from_typed;
mod logic;
pub mod logical_access;
mod lower;
mod permissions;
mod replay;
mod source_std;
pub mod std_coverage;

use proverb_core::{EnumDecl, Linkage, Program, StructDecl};
use proverb_resolve::{FileId, ItemId, Resolved};
use proverb_syntax::{Diagnostic, Kind as SyntaxKind, Source};
use proverb_types::replay::{Reuse, SourceCache};
use proverb_types::ty::FastMap;
use proverb_types::{AdtKind, Checked, FnId, Kind};

/// Resolution records a use for a constant or nullary constructor in
/// pattern position. Only a new binding has no use at its name token.
fn pattern_binding<'a>(
    resolved: &Resolved,
    file: FileId,
    pattern: proverb_syntax::Node<'a>,
) -> Option<proverb_syntax::Node<'a>> {
    if pattern.kind() != SyntaxKind::IdentPat {
        return None;
    }
    let token = pattern.child(SyntaxKind::Ident)?;
    logic::resolved_at(resolved, file, token.index())
        .is_none()
        .then_some(token)
}

type HashMap<K, V> = FastMap<K, V>;

/// What elaboration made of the packages.
pub struct Elaborated {
    pub program: Program,
    /// the constructs not elaborated yet, with their files
    pub diags: Vec<(FileId, Diagnostic)>,
    sources: Vec<(String, FileId, u32)>,
    fact_scopes: Vec<proverb_core::source_fact_scope::ScopedFunction>,
}

impl Elaborated {
    pub fn source_declarations(&self) -> impl Iterator<Item = (&str, FileId, u32)> {
        self.sources
            .iter()
            .map(|(name, file, node)| (name.as_str(), *file, *node))
    }

    pub fn has_source_fact_scopes(&self) -> bool {
        !self.fact_scopes.is_empty()
    }
    pub fn render(&self, resolved: &Resolved) -> String {
        let mut out = String::new();
        for (file, d) in &self.diags {
            let f = resolved.world.file(*file);
            out.push_str(&proverb_syntax::render_text(
                &Source::new(&f.path, &f.text),
                d,
            ));
            out.push('\n');
        }
        out
    }
}

// Source identifiers cannot contain a dollar sign. No source declaration
// can introduce a constructor for this empty Core enum.
const NEVER_ENUM: &str = "$never";
// Internal storage for a guard-local Copy value that has no initial value
// until its constructor is inspected.
const GUARD_COPY_ENUM: &str = "$guard copy";

/// The names of the program's declarations in the core: a declaration of
/// the root module of the first package by its name, any other by its
/// module's path and its name, `a::b::name`. A method is its type's name
/// and its own, `Type::name`.
pub(crate) struct Names {
    never_type_used: std::sync::OnceLock<()>,
    items: HashMap<ItemId, String>,
    fns: HashMap<FnId, String>,
    logical_types: HashMap<ItemId, String>,
    abstract_logical_types: std::collections::HashSet<ItemId>,
    std_logical_props: std::collections::HashSet<ItemId>,
    std_implementations: std::collections::HashSet<proverb_types::ImplId>,
    lifetime_needs: HashMap<FnId, Vec<proverb_core::Param>>,
    lifetime_gives: HashMap<FnId, Vec<proverb_core::Param>>,
    ordinary_permissions: HashMap<FnId, OrdinaryPermissions>,
    deed_steps: std::collections::BTreeSet<u32>,
    deed_records: std::collections::HashSet<ItemId>,
    erased_permission_heads: std::collections::HashSet<ItemId>,
    permission_layouts: HashMap<ItemId, Vec<String>>,
    has_permission_fields: bool,
    lifetime_bindings: HashMap<FnId, proverb_core::Intrinsic>,
    shared_scope: Option<(FnId, FnId)>,
    mutable_scope: Option<(FnId, FnId)>,
}

#[derive(Clone, Copy, Default)]
struct OrdinaryPermissions {
    inputs: usize,
    output: bool,
}

/// The core name of a declaration; `modules` holds each module's path,
/// written once.
fn item_name(
    resolved: &Resolved,
    identities: &proverb_types::identity::Identities,
    modules: &[String],
    id: ItemId,
) -> String {
    let w = &resolved.world;
    let item = w.item(id);
    let first_root = w.packages.get(w.root_package().0 as usize).map(|p| p.root);
    let name = if Some(item.module) == first_root {
        item.name.clone()
    } else {
        format!("{}::{}", modules[item.module.0 as usize], item.name)
    };
    // File-private helpers can share a spelling. Keep the declaration's
    // identity after module and file scopes have been erased: its mark
    // stays when other declarations come and go (RFC 0056).
    let competing = w
        .module(item.module)
        .names
        .get(&item.name)
        .is_some_and(|ids| {
            ids.iter()
                .any(|other| *other != id && w.item(*other).kind == item.kind)
        });
    if competing {
        format!("{name}#{}", identities.mark(item.file, item.node))
    } else {
        name
    }
}

/// Functions whose names are spelled alike (members of two trait
/// implementations for one type) each take their declaration's mark, and
/// any two functions left with one name are a compiler fault: one Core
/// name is one declaration.
fn distinct_function_names(fns: &mut HashMap<FnId, String>, sigs: &proverb_types::Sigs) {
    let mut by_name: HashMap<&str, Vec<FnId>> = HashMap::default();
    for (id, name) in fns.iter() {
        by_name.entry(name.as_str()).or_default().push(*id);
    }
    let shared: Vec<FnId> = by_name
        .into_values()
        .filter(|ids| ids.len() > 1)
        .flatten()
        .collect();
    for id in shared {
        let f = &sigs.fns[id.0 as usize];
        let mark = sigs.identities.mark(f.file, f.node);
        if let Some(name) = fns.get_mut(&id) {
            name.push('#');
            name.push_str(&mark);
        }
    }
    let mut seen: HashMap<&str, FnId> = HashMap::default();
    for (id, name) in fns.iter() {
        if let Some(other) = seen.insert(name.as_str(), *id) {
            panic!(
                "functions {} and {} share the Core name `{name}`",
                other.0, id.0
            );
        }
    }
}

/// Source lookup visibility and foreign publication are distinct. Only
/// unrestricted pub extern declarations publish a foreign name.
pub(crate) fn linkage(
    decl: proverb_syntax::Node<'_>,
    vis: proverb_resolve::Vis,
    name: &str,
) -> Linkage {
    if decl.child(proverb_syntax::Kind::Extern).is_none() {
        Linkage::Internal
    } else if vis == proverb_resolve::Vis::Public {
        Linkage::Export(name.into())
    } else {
        Linkage::C
    }
}

/// Until trait metadata is emitted, never erase a non-class requirement.
pub(crate) fn pending_bounds(
    resolved: &Resolved,
    file: FileId,
    decl: proverb_syntax::Node<'_>,
    traits: bool,
    generics: &[proverb_types::Generic],
    ledger_generics: bool,
) -> Option<proverb_syntax::Span> {
    use proverb_resolve::Def;
    use proverb_syntax::Kind as K;
    if let Some(w) = decl.child(K::WhereClause) {
        return Some(w.span());
    }
    let parameters = if decl.kind() == K::TypeItem {
        vec![decl]
    } else {
        decl.child(K::Generics)?.children().collect::<Vec<_>>()
    };
    for p in parameters {
        if p.child(K::Ident).is_some_and(|name| {
            generics.iter().any(|g| {
                g.decl == name.index()
                    && (g.opaque_index.is_some()
                        || ledger_generics && logic::charter::ledger_generic(g))
            })
        }) {
            continue;
        }
        if let Some(bounds) = p.child(K::Bounds) {
            for b in bounds.children().filter(|b| b.kind() == K::Bound) {
                let last = b
                    .child(K::PathType)
                    .and_then(|p| p.children().filter(|c| c.kind() == K::PathSeg).last())
                    .and_then(|s| s.child(K::Ident));
                let uses = &resolved.files[file.0 as usize].uses;
                let def = last.and_then(|last| {
                    uses.binary_search_by_key(&last.index(), |u| u.at)
                        .ok()
                        .map(|i| uses[i].def)
                });
                let named = match def {
                    Some(Def::Builtin(i)) => Some(proverb_resolve::names::BUILTIN[i as usize].0),
                    Some(Def::Planned(i)) => Some(proverb_resolve::names::PLANNED[i as usize].0),
                    _ => None,
                };
                if matches!(named, Some("Copy" | "Discard"))
                    && b.child(K::PathType).is_some_and(|path| {
                        path.children()
                            .filter(|s| s.kind() == K::PathSeg)
                            .flat_map(|s| s.children())
                            .chain(path.child(K::ValueArgs))
                            .any(|a| {
                                matches!(a.kind(), K::GenericArgs | K::ValueArgs)
                                    && a.children().any(|c| !c.is_token())
                            })
                    })
                {
                    return Some(b.span());
                }
                let represented = traits
                    && matches!(def, Some(Def::Item(id)) if
                        resolved.world.item(id).kind == proverb_resolve::ItemKind::Interface
                        && !resolved.world.is_std_item(id, "perm", "Fungible"));
                if !matches!(named, Some("Copy" | "Discard")) && !represented {
                    return Some(b.span());
                }
            }
        }
    }
    None
}

fn generic_parameters(ps: &[proverb_types::Generic]) -> Vec<proverb_core::syntax::TypeParameter> {
    ps.iter()
        .filter(|p| p.kind == proverb_types::GenericKind::Type)
        .map(|p| proverb_core::syntax::TypeParameter {
            name: p.name.clone(),
            copy: p.copy,
            discard: !p.maybe_linear,
        })
        .collect()
}

fn logical_parameters(ps: &[proverb_types::Generic]) -> Vec<String> {
    ps.iter()
        .filter(|p| p.opaque_index.is_some())
        .map(|p| p.name.clone())
        .collect()
}

fn indexed_charter_trait(
    checked: &Checked,
    names: &Names,
    tr: &proverb_types::items::TraitSig,
) -> bool {
    tr.generics.iter().any(logic::charter::ledger_generic)
        && tr.associated.is_empty()
        && !tr.methods.is_empty()
        && tr.methods.iter().all(|id| {
            checked.sigs.fns[id.0 as usize].permission_step && names.deed_steps.contains(&id.0)
        })
}

/// Direct source calls supply these erased inputs through the typed call
/// requirement. Trait and implementation signatures still use their own ABI.
fn has_proof_inputs(f: &proverb_types::FnSig) -> bool {
    !f.logic
        && !f.permission_step
        && f.owner.is_none()
        && f.trait_owner.is_none()
        && f.params.iter().any(|p| p.proof_type.is_some())
}

/// Elaborate every function whose body was checked, against the types
/// `checked` kept, on `threads` threads (0: as many as the machine has).
/// `checked` must come from `check_with_locals`.
pub fn elaborate(resolved: &Resolved, checked: &Checked, threads: usize) -> Elaborated {
    run(resolved, checked, threads, None, false).0
}

/// Replay individual lowering results. Integration of declarations,
/// certificates and source scopes still runs against the current program.
pub fn elaborate_with_cache(
    resolved: &Resolved,
    checked: &Checked,
    threads: usize,
    cache: &dyn SourceCache,
    verify: bool,
) -> (Elaborated, SourceReuse) {
    run(resolved, checked, threads, Some(cache), verify)
}

pub struct SourceReuse {
    pub bodies: Reuse,
    pub proofs: Reuse,
    /// With verification (`--verify-incremental`, RFC 0056): each function
    /// whose reused lowered body differs from the one lowered afresh.
    pub differs: Vec<FnId>,
}

/// What became of a lowered body with source artifact reuse.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Lowered {
    Reused,
    Computed,
    Differs,
}

/// The driver inventories imported assumptions even when the selected source
/// never refers to the functions. Such declarations have no Core or runtime
/// binding. A use of one still reaches the ordinary unsupported-binding error.
fn unused_c_imports(resolved: &Resolved, checked: &Checked) -> std::collections::HashSet<FnId> {
    if resolved
        .files
        .iter()
        .all(|file| file.trusted_c_imports.is_empty())
    {
        return Default::default();
    }
    let mut unused: std::collections::HashSet<_> = checked
        .sigs
        .fn_of_item
        .keys()
        .copied()
        .filter(|id| {
            let item = resolved.world.item(*id);
            resolved.files[item.file.0 as usize]
                .trusted_c_imports
                .contains(&item.node)
        })
        .collect();
    for use_ in resolved.files.iter().flat_map(|file| &file.uses) {
        if let proverb_resolve::Def::Item(id) = use_.def {
            unused.remove(&id);
        }
    }
    unused
        .into_iter()
        .map(|id| checked.sigs.fn_of_item[&id])
        .collect()
}

fn run(
    resolved: &Resolved,
    checked: &Checked,
    threads: usize,
    cache: Option<&dyn SourceCache>,
    verify: bool,
) -> (Elaborated, SourceReuse) {
    let sigs = &checked.sigs;
    let mut diags = Vec::new();
    let mut source_std = source_std::select(resolved, checked);
    let mut names = Names {
        never_type_used: Default::default(),
        items: HashMap::default(),
        fns: HashMap::default(),
        logical_types: HashMap::default(),
        abstract_logical_types: Default::default(),
        std_logical_props: source_std.logical_props.clone(),
        std_implementations: source_std.implementations.clone(),
        lifetime_needs: HashMap::default(),
        lifetime_gives: HashMap::default(),
        ordinary_permissions: HashMap::default(),
        deed_steps: Default::default(),
        deed_records: Default::default(),
        erased_permission_heads: Default::default(),
        permission_layouts: Default::default(),
        has_permission_fields: false,
        lifetime_bindings: HashMap::default(),
        shared_scope: None,
        mutable_scope: None,
    };
    let modules: Vec<String> = resolved.world.modules.iter().map(|m| m.shown()).collect();
    // Keep the checked reporting module only in programs that name it.
    // Its Result methods use the enum declaration; other std bodies remain
    // outside this elaboration slice.
    let test_module = resolved.world.std_module("test").filter(|module| {
        resolved.files.iter().enumerate().any(|(i, file)| {
            !resolved.world.in_std(resolved.world.files[i].module)
                && file.uses.iter().any(|name| match name.def {
                    proverb_resolve::Def::Item(id) | proverb_resolve::Def::Variant(id, _) => {
                        resolved.world.item(id).module == *module
                    }
                    proverb_resolve::Def::Module(target) => target == *module,
                    _ => false,
                })
        })
    });
    let unlowered_std = |file: FileId| {
        let module = resolved.world.file(file).module;
        resolved.world.in_std(module) && Some(module) != test_module
    };
    let unused_imports = unused_c_imports(resolved, checked);
    let emit_function = |i: usize| {
        (!unlowered_std(sigs.fns[i].file) || source_std.functions[i])
            && !unused_imports.contains(&FnId(i as u32))
            // a spec's open declaration: the module's function is the
            // implementation's copy (RFC 0051)
            && sigs.fns[i].restated_by.is_none()
    };
    let mut adts: Vec<(&ItemId, &proverb_types::AdtSig)> = sigs.adts.iter().collect();
    adts.sort_by_key(|(id, _)| id.0);
    for (id, adt) in &adts {
        use proverb_types::Kind;
        if adt.kind == AdtKind::Struct
            && !adt.foreign
            && !adt.copy
            && adt.not_discard
            && adt
                .generics
                .iter()
                .all(|g| g.kind == proverb_types::items::GenericKind::Type)
            && (!unlowered_std(adt.file) || source_std.types.contains(id))
            && adt
                .fields
                .iter()
                .any(|f| logic::charter::deed(checked, f.ty))
            && adt.fields.iter().all(|f| {
                !f.logical
                    || logic::charter::deed(checked, f.ty)
                    || matches!(sigs.interner.global_kind(f.ty), Kind::Unknown)
                    || sigs.interner.global_kind(f.ty).logical()
                    || matches!(sigs.interner.global_kind(f.ty), Kind::Adt(item, _) if
                    sigs.adts.get(&item).is_some_and(|a| a.logical && a.copy && !a.not_discard))
            })
        {
            names.deed_records.insert(**id);
            if sigs.erased_permission_record(resolved, **id) {
                let file = resolved.world.file(adt.file);
                let decl = file.parsed.tree.node(resolved.world.item(**id).node);
                let params = decl.child(proverb_syntax::Kind::Params);
                if params.is_none() {
                    names.erased_permission_heads.insert(**id);
                }
                if sigs.charter_layout_models(resolved, adt) {
                    let indices = params
                        .into_iter()
                        .flat_map(|list| list.children())
                        .filter_map(|param| param.child(proverb_syntax::Kind::Ident))
                        .map(|name| name.text(&file.text).to_owned())
                        .collect();
                    names.permission_layouts.insert(**id, indices);
                }
            }
        }
    }
    names.deed_steps = sigs
        .fns
        .iter()
        .enumerate()
        .filter_map(|(i, f)| {
            (emit_function(i) && logic::charter::has_deed_signature(resolved, checked, &names, f))
                .then_some(i as u32)
        })
        .collect();
    if names.deed_steps.iter().any(|&id| {
        let f = &sigs.fns[id as usize];
        let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
        logic::charter::has_index_requirement(resolved, f, decl)
    }) && let Some(&charter) = sigs
        .traits
        .keys()
        .find(|&&id| resolved.world.is_std_item(id, "perm", "Charter"))
    {
        // These signatures use the checked logical telescope even when no
        // source operation needs a Charter implementation.
        source_std.traits.insert(charter);
        source_std.logical_traits.insert(charter);
    }
    let mut logical_definitions = Vec::new();
    let mut asset_representations = Vec::new();
    for (id, adt) in &adts {
        if unlowered_std(adt.file)
            && !source_std.types.contains(id)
            && !(test_module.is_some() && resolved.world.is_std_item(**id, "result", "Result"))
        {
            continue;
        }
        if let Some(opaque) = logic::opaque_type(resolved, &checked.sigs, adt) {
            match opaque {
                logic::OpaqueType::Ready(definition) => {
                    names.logical_types.insert(**id, definition.name.clone());
                    logical_definitions.extend(logic::opaque_definitions(definition));
                }
                logic::OpaqueType::Asset(asset) => {
                    names.logical_types.insert(**id, asset.name.clone());
                    if unlowered_std(adt.file) && !source_std.opaque_representations.contains(id) {
                        names.abstract_logical_types.insert(**id);
                        logical_definitions.push(asset.abstract_type());
                    } else {
                        asset_representations.push(asset);
                    }
                }
            }
            continue;
        }
        names
            .items
            .insert(**id, item_name(resolved, &sigs.identities, &modules, **id));
    }
    for (&id, tr) in &sigs.traits {
        if !unlowered_std(tr.file)
            || source_std.traits.contains(&id)
            || source_std.logical_traits.contains(&id)
        {
            names
                .items
                .insert(id, item_name(resolved, &sigs.identities, &modules, id));
        }
    }
    let item_of_fn: HashMap<FnId, ItemId> = sigs.fn_of_item.iter().map(|(i, f)| (*f, *i)).collect();
    for (i, f) in sigs.fns.iter().enumerate() {
        if !emit_function(i) {
            continue;
        }
        let id = FnId(i as u32);
        use proverb_core::Intrinsic;
        let intrinsic = item_of_fn
            .get(&id)
            .and_then(|item| {
                [
                    ("read", Intrinsic::ReadSharedRef),
                    ("begin_shared", Intrinsic::BeginSharedLifetime),
                    ("end_shared", Intrinsic::EndSharedLifetime),
                    ("begin_mutable", Intrinsic::BeginMutableLifetime),
                    ("end_mutable", Intrinsic::EndMutableLifetime),
                ]
                .into_iter()
                .find_map(|(name, binding)| {
                    resolved
                        .world
                        .is_std_item(*item, "lifetime", name)
                        .then_some(binding)
                })
            })
            .or_else(|| {
                let owner = sigs.impls.get(f.owner?.0 as usize)?;
                let Kind::Adt(reference, _) = sigs.interner.global_kind(owner.self_ty) else {
                    return None;
                };
                if owner.interface.is_some() {
                    return None;
                }
                match f.name.as_str() {
                    "deref" if resolved.world.is_std_item(reference, "lifetime", "Ref") => {
                        Some(Intrinsic::BorrowSharedRef)
                    }
                    "deref_mut" if resolved.world.is_std_item(reference, "lifetime", "RefMut") => {
                        Some(Intrinsic::BorrowMutableRef)
                    }
                    "freeze" if resolved.world.is_std_item(reference, "lifetime", "RefMut") => {
                        Some(Intrinsic::FreezeMutableRef)
                    }
                    _ => None,
                }
            });
        if let Some(binding) = intrinsic {
            names.lifetime_bindings.insert(id, binding);
        }
        for (clause, entries) in [
            (SyntaxKind::Needs, &mut names.lifetime_needs),
            (SyntaxKind::Gives, &mut names.lifetime_gives),
        ] {
            match permissions::contract(resolved, f, clause, intrinsic) {
                Ok(values) if !values.is_empty() => {
                    entries.insert(id, values);
                }
                Ok(_) => {}
                Err(diagnostic) => diags.push((f.file, *diagnostic)),
            }
        }
        let lifetime_types = lower::Types {
            sigs,
            names: &names,
            local: None,
            parameters: &f.generics,
            never_type_used: &names.never_type_used,
        };
        let inputs: Vec<_> = f
            .params
            .iter()
            .filter_map(|p| {
                if !matches!(
                    sigs.interner.global_kind(p.ty),
                    Kind::Std(proverb_types::Std::Alive, _)
                ) {
                    return None;
                }
                let mode = match p.mode {
                    proverb_types::Mode::Val => proverb_core::Mode::Val,
                    proverb_types::Mode::Shr => proverb_core::Mode::Shr,
                    proverb_types::Mode::Mut => proverb_core::Mode::Mut,
                };
                Some(proverb_core::Param {
                    name: p.name.clone(),
                    ty: lifetime_types.core_ty(p.ty)?,
                    mode,
                })
            })
            .collect();
        let output = matches!(
            sigs.interner.global_kind(f.ret),
            Kind::Std(proverb_types::Std::Alive, _)
        )
        .then(|| lifetime_types.core_ty(f.ret))
        .flatten();
        if !inputs.is_empty() || output.is_some() {
            names.ordinary_permissions.insert(
                id,
                OrdinaryPermissions {
                    inputs: inputs.len(),
                    output: output.is_some(),
                },
            );
            if !inputs.is_empty() {
                names
                    .lifetime_needs
                    .entry(id)
                    .or_default()
                    .splice(..0, inputs);
            }
            if let Some(ty) = output {
                names.lifetime_gives.entry(id).or_default().insert(
                    0,
                    proverb_core::Param {
                        name: "$returned permission".into(),
                        ty,
                        mode: proverb_core::Mode::Val,
                    },
                );
            }
        }
        let name = if let Some(tr) = f.trait_owner {
            format!(
                "{}::{}",
                item_name(resolved, &sigs.identities, &modules, tr),
                f.name
            )
        } else {
            match f.owner {
                Some(o) => match sigs.interner.global_kind(sigs.impls[o.0 as usize].self_ty) {
                    Kind::Adt(id, _) => {
                        format!(
                            "{}::{}",
                            item_name(resolved, &sigs.identities, &modules, id),
                            f.name
                        )
                    }
                    Kind::Int(t) => format!("{}::{}", t.name(), f.name),
                    Kind::Bool => format!("bool::{}", f.name),
                    _ => format!("?::{}", f.name),
                },
                None => item_of_fn.get(&FnId(i as u32)).map_or_else(
                    || {
                        format!(
                            "{}::{}#{}",
                            resolved.world.file(f.file).path,
                            f.name,
                            sigs.identities.mark(f.file, f.node)
                        )
                    },
                    |item| item_name(resolved, &sigs.identities, &modules, *item),
                ),
            }
        };
        let name = if f.owner.is_some() && f.permission_step && names.deed_steps.contains(&id.0) {
            // An erased associated function lowers to a checked Core
            // function. Its declaration remains distinct across impls.
            format!("{name}#{}", sigs.identities.mark(f.file, f.node))
        } else {
            name
        };
        names.fns.insert(id, name);
    }
    distinct_function_names(&mut names.fns, sigs);
    let mut seen: HashMap<&str, ItemId> = HashMap::default();
    for (id, name) in &names.items {
        if let Some(other) = seen.insert(name.as_str(), *id) {
            panic!(
                "items {} and {} share the Core name `{name}`",
                other.0, id.0
            );
        }
    }

    let binding = |wanted| {
        names
            .lifetime_bindings
            .iter()
            .find_map(|(id, role)| (*role == wanted).then_some(*id))
    };
    names.shared_scope = binding(proverb_core::Intrinsic::BeginSharedLifetime)
        .zip(binding(proverb_core::Intrinsic::EndSharedLifetime));
    names.mutable_scope = binding(proverb_core::Intrinsic::BeginMutableLifetime)
        .zip(binding(proverb_core::Intrinsic::EndMutableLifetime));
    names.has_permission_fields = adts.iter().any(|(_, adt)| {
        adt.fields.iter().any(|field| {
            matches!(
                sigs.interner.global_kind(field.ty),
                Kind::Std(proverb_types::Std::Alive, _)
            )
        })
    });

    let mut program = Program {
        logical_definitions,
        generics: Default::default(),
        target: Some(checked.sigs.target),
        scopes: names
            .shared_scope
            .into_iter()
            .chain(names.mutable_scope)
            .map(|(enter, exit)| (names.fns[&enter].clone(), names.fns[&exit].clone()))
            .collect(),
        statics: Vec::new(),
        type_exports: Vec::new(),
        structs: Vec::new(),
        enums: Vec::new(),
        perms: if names.lifetime_needs.is_empty()
            && names.lifetime_gives.is_empty()
            && !names.has_permission_fields
        {
            Vec::new()
        } else {
            vec![(permissions::DEED.into(), true)]
        },
        fns: Vec::new(),
    };
    for (id, adt) in adts {
        let lw = lower::Types {
            never_type_used: &names.never_type_used,
            sigs,
            names: &names,
            local: None,
            parameters: &adt.generics,
        };
        let permission_indices = names.permission_layouts.get(id);
        if names.erased_permission_heads.contains(id) || permission_indices.is_some() {
            let Some(bounds) = adt
                .bounds
                .iter()
                .map(|b| lw.application(b))
                .collect::<Option<Vec<_>>>()
            else {
                diags.push((
                    adt.file,
                    codes::not_yet(
                        resolved.world.item(*id).name_span,
                        "this erased declaration",
                        "an erased permission's generic requirement",
                    ),
                ));
                continue;
            };
            program
                .generics
                .permissions
                .push(proverb_core::GenericPermissionDecl {
                    name: names.items[id].clone(),
                    parameters: generic_parameters(&adt.generics),
                    indices: permission_indices.cloned().unwrap_or_default(),
                    discard: false,
                    bounds,
                    layout: None,
                });
            continue;
        }
        if !names.items.contains_key(id)
            || (adt.logical && names.deed_records.contains(id))
            || logic::pure_record(checked, adt)
        {
            continue;
        }
        let at = resolved.world.item(*id).name_span;
        if adt
            .generics
            .iter()
            .any(|p| p.kind != proverb_types::GenericKind::Type && p.opaque_index.is_none())
        {
            diags.push((
                adt.file,
                codes::not_yet(
                    at,
                    "a generic type",
                    "a struct or enum with unsupported value parameters",
                ),
            ));
            continue;
        }
        let name = names.items[id].clone();
        let item = resolved.world.item(*id);
        let decl = resolved.world.file(item.file).parsed.tree.node(item.node);
        let linkage = linkage(decl, item.vis, &item.name);
        let charter_bounds = names.deed_records.contains(id)
            && !adt.bounds.is_empty()
            && adt.bounds.iter().all(|bound| {
                bound.arguments.is_empty()
                    && matches!(sigs.interner.global_kind(bound.receiver), Kind::Param(_))
                    && resolved
                        .world
                        .is_std_item(bound.interface, "perm", "Charter")
            });
        if let Some(span) = pending_bounds(
            resolved,
            adt.file,
            decl,
            charter_bounds,
            &adt.generics,
            false,
        ) {
            diags.push((
                adt.file,
                codes::not_yet(
                    span,
                    "this bound",
                    "a generic declaration with trait or associated-type requirements",
                ),
            ));
            continue;
        }
        let mut shape_bounds = Vec::new();
        if charter_bounds {
            let Some(bounds) = adt
                .bounds
                .iter()
                .map(|bound| lw.application(bound))
                .collect::<Option<Vec<_>>>()
            else {
                diags.push((
                    adt.file,
                    codes::not_yet(at, "this deed record", "the record's charter bounds"),
                ));
                continue;
            };
            shape_bounds = bounds;
        }
        // a type is plain when it needs nothing done at the end of its
        // life: not linear, no `Drop`, and every part plain
        let drops =
            sigs.impls_of.get(id).into_iter().flatten().any(
                |i| matches!(&sigs.impls[i.0 as usize].interface, Some((_, n)) if n == "Drop"),
            );
        match adt.kind {
            AdtKind::Struct => {
                use proverb_core::syntax::StructRepresentation;
                let representation = if resolved.world.is_std_item(*id, "lifetime", "Ref") {
                    StructRepresentation::SharedReference
                } else if resolved.world.is_std_item(*id, "lifetime", "RefMut") {
                    StructRepresentation::MutableReference
                } else {
                    StructRepresentation::Ordinary
                };
                let sealed_reference = representation != StructRepresentation::Ordinary;
                let mut fields = Vec::new();
                let mut ok = true;
                for f in &adt.fields {
                    // a reference's captured model (`life.shared-model`) is
                    // the old core's own: its reference representation
                    if f.logical && (names.deed_records.contains(id) || sealed_reference) {
                        continue;
                    }
                    let ty = if sealed_reference {
                        lw.sealed_ref_field(f.ty)
                    } else {
                        lw.core_ty(f.ty)
                    };
                    if f.logical {
                        let unsupported = match ty {
                            Some(proverb_core::Ty::Perm(..))
                                if adt.not_discard && !adt.logical && !adt.foreign =>
                            {
                                None
                            }
                            Some(proverb_core::Ty::Perm(..)) => {
                                Some("an Alive field outside a runtime struct declared `!Discard`")
                            }
                            _ => Some("proof or permission fields in a source struct"),
                        };
                        if let Some(unsupported) = unsupported {
                            diags.push((
                                adt.file,
                                codes::not_yet(f.span, "this logical field", unsupported),
                            ));
                            ok = false;
                            continue;
                        }
                    }
                    match ty {
                        // Every named field type in an extern layout must itself
                        // opt in. Check the float at its declaring field once,
                        // regardless of how many outer interfaces use the struct.
                        Some(proverb_core::Ty::Float(_)) if adt.foreign => {
                            diags.push((
                                adt.file,
                                codes::not_yet(
                                    f.span,
                                    "this field uses a float in an extern layout",
                                    "the floating-point C ABI",
                                ),
                            ));
                            ok = false;
                        }
                        Some(t) => fields.push((f.name.clone(), t)),
                        None => {
                            diags.push((
                                adt.file,
                                codes::not_yet(f.span, "this field's type", "this field type"),
                            ));
                            ok = false;
                        }
                    }
                }
                if ok {
                    let plain = !adt.not_discard
                        && !drops
                        && (sealed_reference
                            || adt.fields.iter().all(|f| f.logical || lw.plain(f.ty)));
                    let mut definition = StructDecl {
                        representation,
                        model_origin: None,
                        linear: adt.not_discard,
                        invariants: Vec::new(),
                        linkage,
                        name,
                        fields,
                        copy: adt.copy,
                        plain,
                    };
                    if adt.generics.is_empty() {
                        program.structs.push(definition);
                    } else {
                        definition.plain = !adt.not_discard && !drops;
                        program
                            .generics
                            .structs
                            .push(proverb_core::syntax::GenericStructDecl {
                                parameters: generic_parameters(&adt.generics),
                                indices: logical_parameters(&adt.generics),
                                bounds: shape_bounds,
                                definition,
                            });
                    }
                }
            }
            AdtKind::Enum => {
                let mut variants = Vec::new();
                let mut ok = true;
                for v in &adt.variants {
                    let mut payload = Vec::new();
                    for t in &v.payload {
                        match lw.core_ty(*t) {
                            Some(c) => payload.push(c),
                            None => {
                                diags.push((
                                    adt.file,
                                    codes::not_yet(
                                        v.span,
                                        "this variant's payload",
                                        "this variant payload type",
                                    ),
                                ));
                                ok = false;
                            }
                        }
                    }
                    variants.push((v.name.clone(), payload));
                }
                if ok {
                    let plain = !adt.not_discard
                        && !drops
                        && adt
                            .variants
                            .iter()
                            .all(|v| v.payload.iter().all(|t| lw.plain(*t)));
                    let mut definition = EnumDecl {
                        model_origin: None,
                        linkage,
                        name,
                        variants,
                        copy: adt.copy,
                        plain,
                    };
                    if adt.generics.is_empty() {
                        program.enums.push(definition);
                    } else {
                        definition.plain = !adt.not_discard && !drops;
                        program
                            .generics
                            .enums
                            .push(proverb_core::syntax::GenericEnumDecl {
                                parameters: generic_parameters(&adt.generics),
                                indices: logical_parameters(&adt.generics),
                                bounds: vec![],
                                linear: adt.not_discard,
                                definition,
                            });
                    }
                }
            }
            AdtKind::Union => {
                diags.push((adt.file, codes::not_yet(at, "a union", "a union")));
            }
        }
    }

    for asset in &asset_representations {
        match asset.definitions(resolved, checked, &names, &program) {
            Ok(definitions) => program.logical_definitions.extend(definitions),
            Err(error) => diags.push((sigs.adts[&asset.declaration].file, *error)),
        }
    }

    // what has no core form yet is reported, so that a program is never
    // taken to be checked in the core with a part of it left out unsaid
    for (i, item) in resolved
        .world
        .items
        .iter()
        .enumerate()
        .filter(|(_, it)| !unlowered_std(it.file))
    {
        if let Some(ty) = sigs.foreign_aliases.get(&ItemId(i as u32)) {
            let lw = lower::Types {
                never_type_used: &names.never_type_used,
                sigs,
                names: &names,
                local: None,
                parameters: &[],
            };
            match lw.core_ty(*ty) {
                Some(proverb_core::Ty::Float(_)) => {
                    diags.push((
                        item.file,
                        codes::not_yet(
                            item.name_span,
                            "this extern alias names a float",
                            "the floating-point C ABI",
                        ),
                    ));
                    continue;
                }
                Some(target) => {
                    if item.vis == proverb_resolve::Vis::Public {
                        program.type_exports.push((item.name.clone(), target));
                    }
                    continue;
                }
                None => {
                    diags.push((
                        item.file,
                        codes::not_yet(item.name_span, "alias target", "this extern alias target"),
                    ));
                    continue;
                }
            }
        }
        let what = match item.kind {
            proverb_resolve::ItemKind::Const => "a constant",
            proverb_resolve::ItemKind::Static => "a static",
            proverb_resolve::ItemKind::Interface => continue,
            proverb_resolve::ItemKind::Prop => continue,
            proverb_resolve::ItemKind::Perm => "a permission",
            proverb_resolve::ItemKind::Type
                if resolved
                    .world
                    .is_std_item(ItemId(i as u32), "test", "TestResult") =>
            {
                // Signatures already contain the expanded alias.
                continue;
            }
            proverb_resolve::ItemKind::Type => "a type alias",
            _ => continue,
        };
        diags.push((
            item.file,
            codes::not_yet(item.name_span, "declared here", what),
        ));
    }
    // each function on its own, on whichever thread takes it
    let mut typed_contracts = proverb_resolve::in_parallel(sigs.fns.len(), threads, |i| {
        emit_function(i)
            .then(|| logic::typed_postcondition(resolved, checked, &names, FnId(i as u32)))
    });
    // Every call must satisfy a typed requirement. A caller proving its own
    // guarantee can also need the typed guarantee of a callee. Propagation is
    // transitive because a newly promoted caller can expose either at its calls.
    let has_clause = |i: usize, clause| {
        let f = &sigs.fns[i];
        resolved
            .world
            .file(f.file)
            .parsed
            .tree
            .node(f.node)
            .child(clause)
            .is_some_and(logic::has_proof_item)
    };
    let obligation = |i: usize| {
        if has_proof_inputs(&sigs.fns[i]) || has_clause(i, SyntaxKind::Needs) {
            Some((i, true))
        } else if has_clause(i, SyntaxKind::Gives) {
            Some((i, false))
        } else {
            None
        }
    };
    let mut pending: Vec<_> = typed_contracts
        .iter()
        .enumerate()
        .filter(|(_, typed)| **typed == Some(true))
        .filter_map(|(i, _)| obligation(i))
        .collect();
    if !pending.is_empty() {
        let mut callers = vec![Vec::new(); typed_contracts.len()];
        for (i, body) in checked.bodies.iter().enumerate() {
            if typed_contracts[i] == Some(false)
                && let Some(body) = body
            {
                for call in body.calls.values() {
                    callers[call.function.0 as usize].push(i);
                }
            }
        }
        let mut consumes_guarantee = vec![None; typed_contracts.len()];
        while let Some((callee, requires_proof)) = pending.pop() {
            for &caller in &callers[callee] {
                if typed_contracts[caller] == Some(false)
                    && (requires_proof
                        || *consumes_guarantee[caller].get_or_insert_with(|| {
                            let f = &sigs.fns[caller];
                            let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
                            logic::consumes_guarantee(decl)
                        }))
                {
                    typed_contracts[caller] = Some(true);
                    if let Some(next) = obligation(caller) {
                        pending.push(next);
                    }
                }
            }
        }
    }
    // RFC 0056: a lowered body is filed by its text and the keys its
    // typed body and its lowering read, as of this build
    let current = cache.and_then(|_| checked.current(resolved));
    let tables = current
        .as_ref()
        .map(|_| replay::names_revision(resolved, checked, &names));
    // the functions declared in blocks, by file, in node order
    let mut local_fns: HashMap<FileId, Vec<(u32, FnId)>> = HashMap::default();
    if current.is_some() {
        for &g in sigs.local_fns.unrecorded().values() {
            let d = &sigs.fns.unrecorded()[g.0 as usize];
            local_fns.entry(d.file).or_default().push((d.node, g));
        }
        for list in local_fns.values_mut() {
            list.sort_unstable_by_key(|(node, g)| (*node, g.0));
        }
    }
    let lowered = proverb_resolve::in_parallel(sigs.fns.len(), threads, |i| {
        let f = &sigs.fns[i];
        let Some(typed) = typed_contracts[i] else {
            return (None, None);
        };
        let id = FnId(i as u32);
        if f.logic && !f.permission_step || f.permission_step && names.deed_steps.contains(&id.0) {
            return (None, None);
        }
        let empty = proverb_types::Body::default();
        let body = checked.bodies.get(i).and_then(|b| b.as_ref()).or_else(|| {
            let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
            (f.trait_owner.is_some() || decl.child(proverb_syntax::Kind::TrustedNote).is_some())
                .then_some(&empty)
        });
        let Some(body) = body else {
            return (
                Some(Err(Box::new(codes::not_yet(
                    f.name_span,
                    "declared here",
                    "a function whose body is not checked",
                )))),
                None,
            );
        };
        let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
        let cached = (|| {
            let cache = cache?;
            let current = current.as_ref()?;
            let tables = tables?;
            let typed_keys = checked.body_keys(id)?;
            let identities = &sigs.identities;
            let content = checked.content(id)?;
            // functions declared inside the body, which lowering names
            let in_file = local_fns
                .get(&f.file)
                .map_or(&[][..], |list| list.as_slice());
            let start = in_file.partition_point(|(node, _)| *node < decl.index());
            let end = in_file.partition_point(|(node, _)| *node < decl.end_index());
            let mut nested: Vec<String> = in_file[start..end]
                .iter()
                .filter_map(|(_, g)| names.fns.get(g).cloned())
                .collect();
            nested.sort_unstable();
            Some((
                cache,
                current,
                tables,
                typed_keys,
                content,
                nested,
                identities.file(f.file),
                identities.of(f.file, f.node)?,
            ))
        })();
        let mut lists: Vec<Vec<proverb_types::keys::Key>> = Vec::new();
        if let Some((cache, current, tables, _, content, nested, archive, slot)) = &cached {
            lists = cache
                .read("lowered-body", *archive, *slot, replay::lists_at(*content))
                .and_then(|wire| proverb_types::keys::decode_lists(&wire))
                .unwrap_or_default();
            for list in &lists {
                let Some(revision) =
                    replay::lowered_revision(current, list, &names, nested, *tables)
                else {
                    continue;
                };
                let Some(wire) = cache.read(
                    "lowered-body",
                    *archive,
                    *slot,
                    replay::entry_at(*content, revision),
                ) else {
                    continue;
                };
                let decoded = match replay::decode_lowered(&wire, decl) {
                    Ok(decoded) => decoded,
                    // a stored body that cannot be read back is a bug to
                    // report, not a quiet miss
                    Err(_) if verify => {
                        let fresh = lower::function(resolved, checked, &names, id, f, body, typed);
                        return (Some(fresh), Some(Lowered::Differs));
                    }
                    Err(_) => None,
                };
                if let Some((previous_typed, lowered)) = decoded
                    && previous_typed == typed
                {
                    if verify {
                        // the same bytes as a fresh lowering, or a reported
                        // difference
                        let fresh = lower::function(resolved, checked, &names, id, f, body, typed);
                        let same = fresh
                            .as_ref()
                            .ok()
                            .and_then(|fresh| replay::encode_lowered(typed, fresh, decl))
                            == replay::encode_lowered(typed, &lowered, decl);
                        if !same {
                            return (Some(fresh), Some(Lowered::Differs));
                        }
                    }
                    return (Some(Ok(lowered)), Some(Lowered::Reused));
                }
            }
        }
        let (lowered, deps) = proverb_types::record::scoped(|| {
            lower::function(resolved, checked, &names, id, f, body, typed)
        });
        if let Some((cache, current, tables, typed_keys, content, nested, archive, slot)) = &cached
            && let Ok(lowered) = &lowered
            && let Some(mut keys) = current.keys(&deps, f.file, decl)
            && let Some(wire) = replay::encode_lowered(typed, lowered, decl)
        {
            keys.extend_from_slice(typed_keys);
            keys.sort_unstable();
            keys.dedup();
            if let Some(revision) =
                replay::lowered_revision(current, &keys, &names, nested, *tables)
            {
                if !lists.contains(&keys) {
                    lists.push(keys);
                    if let Some(bytes) = proverb_types::keys::encode_lists(&lists) {
                        cache.write(
                            "lowered-body",
                            *archive,
                            *slot,
                            replay::lists_at(*content),
                            bytes,
                        );
                    }
                }
                cache.write(
                    "lowered-body",
                    *archive,
                    *slot,
                    replay::entry_at(*content, revision),
                    wire,
                );
            }
        }
        (Some(lowered), cached.as_ref().map(|_| Lowered::Computed))
    });
    let mut trait_members: HashMap<ItemId, Vec<proverb_core::GenericFnDecl>> = HashMap::default();
    let mut impl_members: HashMap<proverb_types::ImplId, Vec<proverb_core::GenericFnDecl>> =
        HashMap::default();
    let mut proof_sites = HashMap::default();
    let mut source_scopes = Vec::new();
    let mut charter_sites = Vec::new();
    let mut reuse = Reuse::default();
    let mut differs = Vec::new();
    let mut uses_guard_storage = false;
    for (i, (f, (r, status))) in sigs.fns.iter().zip(lowered).enumerate() {
        if let Some(status) = status {
            reuse.reused += usize::from(status != Lowered::Computed);
            reuse.recomputed += usize::from(status == Lowered::Computed);
            if status == Lowered::Differs {
                differs.push(FnId(i as u32));
            }
        }
        match r {
            Some(Ok(lowered)) => {
                uses_guard_storage |= lowered.uses_guard_storage;
                if lowered.uses_never {
                    names.never_type_used.get_or_init(|| ());
                }
                let decl = lowered.definition;
                program.statics.extend(lowered.literals);
                if let Some(markers) = lowered.source_scopes {
                    source_scopes.push((FnId(i as u32), markers));
                }
                if !lowered.charter_sites.is_empty()
                    || !f.permission_step && names.deed_steps.contains(&(i as u32))
                {
                    charter_sites.push((FnId(i as u32), lowered.charter_sites));
                }
                if !lowered.proofs.events.is_empty() {
                    proof_sites.insert(FnId(i as u32), lowered.proofs);
                }
                let lw = lower::Types {
                    never_type_used: &names.never_type_used,
                    sigs,
                    names: &names,
                    local: None,
                    parameters: &f.generics,
                };
                let Some(bounds) = f
                    .bounds
                    .iter()
                    .map(|b| lw.application(b))
                    .collect::<Option<Vec<_>>>()
                else {
                    diags.push((
                        f.file,
                        codes::not_yet(
                            f.name_span,
                            "declared here",
                            "a trait requirement with unsupported arguments",
                        ),
                    ));
                    continue;
                };
                let mut generic = proverb_core::GenericFnDecl {
                    parameters: generic_parameters(&f.generics),
                    bounds,
                    equalities: vec![],
                    definition: decl,
                    logical: f.logic && !f.permission_step,
                };
                if let Some((outer, is_trait, id)) =
                    logic::charter::member_owner(resolved, checked, f)
                {
                    generic.parameters = generic_parameters(&f.generics[outer..]);
                    generic.bounds=f.bounds.iter().zip(generic.bounds).filter_map(|(b,c)|matches!(sigs.interner.global_kind(b.receiver),Kind::Param(i) if i as usize>=outer).then_some(c)).collect();
                    generic.definition.name = f.name.clone();
                    if is_trait {
                        trait_members.entry(ItemId(id)).or_default().push(generic);
                    } else {
                        impl_members
                            .entry(proverb_types::ImplId(id))
                            .or_default()
                            .push(generic);
                    }
                } else if (f.generics.is_empty()
                    || names.deed_steps.contains(&(i as u32))
                        && generic.parameters.is_empty()
                        && generic.definition.lparams.is_empty()
                    || (f.permission_step && f.generics.iter().all(|g| g.opaque_index.is_some())))
                    && generic.bounds.is_empty()
                {
                    program.fns.push(generic.definition);
                } else {
                    program.generics.functions.push(generic);
                }
            }
            Some(Err(d)) => diags.push((f.file, *d)),
            None if f.permission_step && names.deed_steps.contains(&(i as u32)) => {
                if let Some((outer, is_trait, owner)) =
                    logic::charter::member_owner(resolved, checked, f)
                {
                    let types = lower::Types {
                        never_type_used: &names.never_type_used,
                        sigs,
                        names: &names,
                        local: None,
                        parameters: &f.generics,
                    };
                    let bounds = f
                        .bounds
                        .iter()
                        .filter(|bound| {
                            matches!(
                                sigs.interner.global_kind(bound.receiver),
                                Kind::Param(parameter) if parameter as usize >= outer
                            )
                        })
                        .map(|bound| types.application(bound))
                        .collect::<Option<Vec<_>>>();
                    let Some(bounds) = bounds else {
                        diags.push((
                            f.file,
                            codes::not_yet(
                                f.name_span,
                                "declared here",
                                "this charter member's bound",
                            ),
                        ));
                        continue;
                    };
                    let declaration = proverb_core::GenericFnDecl {
                        parameters: generic_parameters(&f.generics[outer..]),
                        bounds,
                        equalities: vec![],
                        logical: true,
                        definition: logic::charter::erased_declaration(f.name.clone()),
                    };
                    if is_trait {
                        trait_members
                            .entry(ItemId(owner))
                            .or_default()
                            .push(declaration);
                    } else {
                        impl_members
                            .entry(proverb_types::ImplId(owner))
                            .or_default()
                            .push(declaration);
                    }
                }
            }
            None => {}
        }
    }
    let mut traits: Vec<_> = sigs.traits.iter().collect();
    traits.sort_by_key(|(id, _)| id.0);
    'traits: for (&id, tr) in traits {
        if unlowered_std(tr.file) && !source_std.traits.contains(&id) {
            continue;
        }
        let decl = resolved.world.file(tr.file).parsed.tree.node(tr.node);
        let indexed_charters = indexed_charter_trait(checked, &names, tr);
        if let Some(span) = pending_bounds(
            resolved,
            tr.file,
            decl,
            true,
            if indexed_charters { &tr.generics } else { &[] },
            indexed_charters,
        ) {
            diags.push((
                tr.file,
                Diagnostic::new(
                    codes::NOT_YET,
                    "this trait bound is not supported in executable code yet",
                    span,
                    "required by this declaration",
                ),
            ));
            continue;
        }

        if let Some(span) = proverb_types::unsupported_supertrait(
            resolved,
            tr,
            source_std.logical_traits.contains(&id),
        ) {
            diags.push((
                tr.file,
                codes::not_yet(
                    span,
                    "bound declared here",
                    "a supertrait prerequisite outside named trait applications",
                ),
            ));
            continue;
        }
        if decl.child(proverb_syntax::Kind::ItemList).is_some_and(|l| {
            l.children().any(|n| {
                !n.is_token()
                    && !matches!(
                        n.kind(),
                        proverb_syntax::Kind::FnItem | proverb_syntax::Kind::TypeItem
                    )
            })
        }) {
            diags.push((
                tr.file,
                codes::not_yet(
                    decl.span(),
                    "declared here",
                    "trait members other than functions or associated types",
                ),
            ));
            continue;
        }
        if tr.generics.iter().any(|p| {
            p.kind != proverb_types::GenericKind::Type
                && !(indexed_charters && logic::charter::ledger_generic(p))
        }) {
            diags.push((
                tr.file,
                codes::not_yet(decl.span(), "declared here", "logical trait parameters"),
            ));
            continue;
        }
        let mut outer = vec![proverb_types::Generic {
            decl: u32::MAX,
            name: "Self".into(),
            kind: proverb_types::GenericKind::Type,
            opaque_index: None,
            maybe_linear: true,
            copy: false,
            logical: false,
            bound_nodes: vec![],
            default: None,
            in_contract: false,
            closed: false,
        }];
        outer.extend(tr.generics.clone());
        let lw = lower::Types {
            never_type_used: &names.never_type_used,
            sigs,
            names: &names,
            local: None,
            parameters: &outer,
        };
        let bounds = tr
            .bounds
            .iter()
            .map(|b| lw.application(b))
            .collect::<Option<Vec<_>>>();
        let Some(bounds) = bounds else {
            diags.push((
                tr.file,
                codes::not_yet(decl.span(), "declared here", "unsupported trait bounds"),
            ));
            continue;
        };
        let mut associated = vec![];
        for a in tr.associated.iter().filter(|a| !a.logical) {
            let source = resolved.world.file(tr.file).parsed.tree.node(a.node);
            if a.indexed
                || (a.value.is_some() && !tr.ordinary_parameters())
                || pending_bounds(resolved, tr.file, source, true, &[], false).is_some()
            {
                diags.push((
                    tr.file,
                    codes::not_yet(
                        source.span(),
                        "declared here",
                        "an indexed/default associated type or unsupported associated requirement",
                    ),
                ));
                continue 'traits;
            }
            let Some(bounds) = a
                .bounds
                .iter()
                .map(|b| lw.application(b))
                .collect::<Option<Vec<_>>>()
            else {
                diags.push((
                    tr.file,
                    codes::not_yet(
                        source.span(),
                        "declared here",
                        "unsupported associated-type bound arguments",
                    ),
                ));
                continue 'traits;
            };
            associated.push(proverb_core::AssociatedDecl {
                name: a.name.clone(),
                indices: vec![],
                copy: a.copy,
                discard: a.discard,
                bounds,
            });
        }
        let charter = resolved.world.is_std_item(id, "perm", "Charter");
        let charter_asset = if charter {
            names.logical_types.iter().find_map(|(id, name)| {
                resolved
                    .world
                    .is_std_item(*id, "perm", "Asset")
                    .then(|| name.clone())
            })
        } else {
            None
        };
        program.generics.traits.push(proverb_core::TraitDecl {
            charter,
            charter_asset,
            logical_interface: None,
            logical_models: vec![],
            logical_self_snapshot: false,
            name: names.items[&id].clone(),
            parameters: generic_parameters(&tr.generics),
            indices: tr
                .generics
                .iter()
                .filter(|p| logic::charter::ledger_generic(p))
                .map(|p| p.name.clone())
                .collect(),
            bounds,
            associated,
            members: trait_members.remove(&id).unwrap_or_default(),
        });
    }
    'implementations: for (i, d) in sigs.impls.iter().enumerate() {
        if unlowered_std(d.file)
            && !source_std
                .implementations
                .contains(&proverb_types::ImplId(i as u32))
        {
            continue;
        }
        let Some((interface, _)) = &d.interface else {
            continue;
        };
        if d.methods.iter().any(|id| {
            logic::charter::concrete_fungible_law(resolved, checked, &sigs.fns[id.0 as usize])
        }) {
            continue;
        }
        let decl = resolved.world.file(d.file).parsed.tree.node(d.node);
        if decl.children().any(|c| {
            c.kind() == proverb_syntax::Kind::Ident
                && c.text(&resolved.world.file(d.file).text) == "derive"
        }) {
            diags.push((
                d.file,
                codes::not_yet(
                    decl.span(),
                    "declared here",
                    "derived-trait implementation generation",
                ),
            ));
            continue;
        }
        let declared_trait = match interface {
            proverb_resolve::Def::Item(id) => sigs.traits.get(id),
            _ => None,
        };
        let indexed_charters =
            declared_trait.is_some_and(|tr| indexed_charter_trait(checked, &names, tr));
        if let Some(span) = pending_bounds(
            resolved,
            d.file,
            decl,
            true,
            if indexed_charters { &d.generics } else { &[] },
            indexed_charters,
        ) {
            diags.push((
                d.file,
                codes::not_yet(
                    span,
                    "declared here",
                    "an unsupported implementation requirement",
                ),
            ));
            continue;
        }

        let proverb_resolve::Def::Item(tr) = interface else {
            diags.push((
                d.file,
                codes::not_yet(
                    decl.span(),
                    "declared here",
                    "an implementation whose trait declaration is not represented",
                ),
            ));
            continue;
        };
        // Pure logical calls can use a witness from the logical environment.
        // Permission-step bounds additionally need the implementation in Core.
        if source_std.logical_traits.contains(tr) && !source_std.traits.contains(tr) {
            continue;
        }
        let Some(name) = names.items.get(tr) else {
            diags.push((
                d.file,
                codes::not_yet(
                    decl.span(),
                    "declared here",
                    "an implementation of this standard trait",
                ),
            ));
            continue;
        };
        if decl.child(proverb_syntax::Kind::ItemList).is_some_and(|l| {
            l.children().any(|n| {
                !n.is_token()
                    && !matches!(
                        n.kind(),
                        proverb_syntax::Kind::FnItem | proverb_syntax::Kind::TypeItem
                    )
            })
        }) {
            diags.push((
                d.file,
                codes::not_yet(
                    decl.span(),
                    "declared here",
                    "implementation members other than functions or associated types",
                ),
            ));
            continue;
        }
        let lw = lower::Types {
            never_type_used: &names.never_type_used,
            sigs,
            names: &names,
            local: None,
            parameters: &d.generics,
        };
        let indices: Vec<_> = d
            .generics
            .iter()
            .filter(|p| indexed_charters && logic::charter::ledger_generic(p))
            .map(|p| p.name.clone())
            .collect();
        let index_arguments = if indexed_charters {
            let path = decl
                .child(proverb_syntax::Kind::PathType)
                .expect("the written trait application");
            let tr = &sigs.traits[tr];
            logic::charter::trait_arguments(path)
                .into_iter()
                .zip(&tr.generics)
                .filter(|(_, p)| logic::charter::ledger_generic(p))
                .map(|(node, _)| {
                    let name = node
                        .children()
                        .filter(|c| c.kind() == proverb_syntax::Kind::PathSeg)
                        .last()?
                        .child(proverb_syntax::Kind::Ident)?;
                    let proverb_resolve::Def::Local(local) =
                        logic::resolved_at(resolved, d.file, name.index())?
                    else {
                        return None;
                    };
                    let parameter = d
                        .generics
                        .iter()
                        .find(|p| p.decl == local.decl && logic::charter::ledger_generic(p))?;
                    Some(parameter.name.clone())
                })
                .collect::<Option<Vec<_>>>()
                .filter(|args| args == &indices)
                .map(|args| args.into_iter().map(proverb_core::Term::Var).collect())
        } else {
            Some(vec![])
        };
        let application =
            d.interface_args
                .as_ref()
                .zip(index_arguments)
                .and_then(|(ts, indices)| {
                    Some(proverb_core::TraitApplication {
                        name: name.clone(),
                        receiver: lw.evidence_ty(d.self_ty)?,
                        types: ts.iter().map(|t| lw.core_ty(*t)).collect::<Option<_>>()?,
                        indices,
                    })
                });
        let bounds = d
            .bounds
            .iter()
            .map(|b| lw.application(b))
            .collect::<Option<Vec<_>>>();
        let (Some(application), Some(bounds)) = (application, bounds) else {
            diags.push((
                d.file,
                codes::not_yet(
                    resolved.world.file(d.file).parsed.tree.node(d.node).span(),
                    "declared here",
                    "unsupported implementation arguments",
                ),
            ));
            continue;
        };
        let mut associated = vec![];
        for a in &d.associated {
            if sigs.traits.get(tr).is_some_and(|declaration| {
                declaration
                    .associated
                    .iter()
                    .any(|member| member.logical && member.name == a.name)
            }) {
                continue;
            }
            let source = resolved.world.file(d.file).parsed.tree.node(a.node);
            let value = a.value.and_then(|t| lw.core_ty(t));
            if a.indexed
                || source.child(proverb_syntax::Kind::Bounds).is_some()
                || source.child(proverb_syntax::Kind::WhereClause).is_some()
                || value.is_none()
            {
                diags.push((d.file,codes::not_yet(source.span(),"defined here","an associated definition with unsupported indices, requirements or value type")));
                continue 'implementations;
            }
            associated.push(proverb_core::AssociatedDefinition {
                name: a.name.clone(),
                indices: vec![],
                value: value.unwrap(),
            });
        }
        for (name, ty) in &d.inherited {
            let Some(value) = lw.core_ty(*ty) else {
                diags.push((
                    d.file,
                    codes::not_yet(
                        decl.span(),
                        "declared here",
                        "an unsupported associated type default",
                    ),
                ));
                continue 'implementations;
            };
            associated.push(proverb_core::AssociatedDefinition {
                name: name.clone(),
                indices: vec![],
                value,
            });
        }
        program.generics.impls.push(proverb_core::ImplDecl {
            logical_witness: None,
            name: format!("impl {}:{}", d.file.0, d.node),
            parameters: generic_parameters(&d.generics),
            indices,
            application,
            bounds,
            equalities: vec![],
            associated,
            members: impl_members
                .remove(&proverb_types::ImplId(i as u32))
                .unwrap_or_default(),
        });
    }
    if names.never_type_used.get().is_some() {
        program.enums.push(EnumDecl {
            name: NEVER_ENUM.into(),
            linkage: proverb_core::syntax::Linkage::Internal,
            model_origin: None,
            variants: vec![],
            copy: true,
            plain: true,
        });
    }
    if uses_guard_storage {
        program
            .generics
            .enums
            .push(proverb_core::syntax::GenericEnumDecl {
                parameters: vec![proverb_core::TypeParameter {
                    name: "T".into(),
                    copy: true,
                    discard: true,
                }],
                bounds: vec![],
                indices: vec![],
                linear: false,
                definition: EnumDecl {
                    name: GUARD_COPY_ENUM.into(),
                    linkage: proverb_core::syntax::Linkage::Internal,
                    model_origin: None,
                    variants: vec![
                        ("Empty".into(), vec![]),
                        ("Full".into(), vec![proverb_core::Ty::Param("T".into())]),
                    ],
                    copy: true,
                    plain: true,
                },
            });
    }
    let mut proof_cache = cache.map(|cache| replay::ProofCache::new(cache, current.as_ref()));
    logic::elaborate(
        resolved,
        checked,
        &names,
        logic::BodyInputs {
            proofs: &proof_sites,
            typed_contracts: &typed_contracts,
            charter_sites: &charter_sites,
            asset_representations: &asset_representations,
        },
        &mut program,
        &mut diags,
        proof_cache.as_mut(),
    );
    let bodies: Vec<_> = program
        .generics
        .functions
        .iter()
        .map(|f| cleanup::function(&program, f))
        .collect();
    for (f, body) in program.generics.functions.iter_mut().zip(bodies) {
        f.definition = body;
    }
    let traits: Vec<_> = program
        .generics
        .traits
        .iter()
        .map(|tr| {
            let parent = proverb_core::generics::declarations::trait_scope(tr);
            tr.members
                .iter()
                .map(|m| {
                    cleanup::in_scope(
                        &program,
                        m,
                        proverb_core::generics::calls::member_scope(&parent, m),
                    )
                })
                .collect::<Vec<_>>()
        })
        .collect();
    let impls: Vec<_> = program
        .generics
        .impls
        .iter()
        .map(|d| {
            let parent = proverb_core::generics::declarations::impl_scope(d);
            d.members
                .iter()
                .map(|m| {
                    cleanup::in_scope(
                        &program,
                        m,
                        proverb_core::generics::calls::member_scope(&parent, m),
                    )
                })
                .collect::<Vec<_>>()
        })
        .collect();
    for (t, bodies) in program.generics.traits.iter_mut().zip(traits) {
        for (m, b) in t.members.iter_mut().zip(bodies) {
            m.definition = b;
        }
    }
    for (d, bodies) in program.generics.impls.iter_mut().zip(impls) {
        for (m, b) in d.members.iter_mut().zip(bodies) {
            m.definition = b;
        }
    }
    // Ordinary source declarations use an index once, rather than scanning
    // every function for each scope overlay in a large package.
    let ordinary_targets = program
        .fns
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.clone(), logic::runtime::Target::Function(i)))
        .chain(program.generics.functions.iter().enumerate().map(|(i, f)| {
            (
                f.definition.name.clone(),
                logic::runtime::Target::Generic(i),
            )
        }))
        .collect::<HashMap<_, _>>();
    let mut fact_scopes = vec![];
    let mut scoped_sources = vec![];
    for (id, markers) in source_scopes {
        let f = &checked.sigs.fns[id.0 as usize];
        let target = if f.trait_owner.is_none()
            && !f
                .owner
                .is_some_and(|o| sigs.impls[o.0 as usize].interface.is_some())
        {
            names
                .fns
                .get(&id)
                .and_then(|name| ordinary_targets.get(name))
                .copied()
        } else {
            logic::runtime::Target::find(checked, &names, &program, id)
        };
        let Some(target) = target else {
            if diags.is_empty() {
                diags.push((
                    f.file,
                    codes::core_rejected(
                        f.name_span,
                        "source fact scope lost its function declaration",
                    ),
                ));
            }
            continue;
        };
        let definition = target.definition_mut(&mut program);
        let Some(body) = definition.body.take() else {
            if diags.is_empty() {
                diags.push((
                    f.file,
                    codes::core_rejected(f.name_span, "source fact scope lost its function body"),
                ));
            }
            continue;
        };
        match markers.strip_scoped(body) {
            // code with no scope to check is not kept: its statements
            // move to the body rather than being copied
            Ok(code) if !code.has_scopes() || code.root_scope_is_redundant() => {
                definition.body = Some(code.into_erased());
            }
            Ok(code) => {
                definition.body = Some(code.erase());
                {
                    let key = format!("$source declaration {}", id.0);
                    scoped_sources.push((key.clone(), f.file, f.node));
                    fact_scopes.push(proverb_core::source_fact_scope::ScopedFunction {
                        declaration: target.source_declaration(),
                        diagnostic_name: key,
                        code,
                    });
                }
            }
            Err(message) => {
                let f = &checked.sigs.fns[id.0 as usize];
                diags.push((f.file, codes::core_rejected(f.name_span, &message)));
            }
        }
    }
    diags.sort_by_key(|(f, d)| (f.0, d.primary.span.start));
    let sources = names
        .fns
        .into_iter()
        .map(|(id, name)| {
            let f = &checked.sigs.fns[id.0 as usize];
            (name, f.file, f.node)
        })
        .chain(scoped_sources)
        .collect();
    (
        Elaborated {
            program,
            diags,
            sources,
            fact_scopes,
        },
        SourceReuse {
            bodies: reuse,
            proofs: proof_cache.map(|cache| cache.reuse).unwrap_or_default(),
            differs,
        },
    )
}

/// Function named in a Core bounds-check failure. Raw Core input does not
/// use this source diagnostic.
pub fn index_obligation_function(error: &str) -> Option<&str> {
    let error = error
        .strip_prefix("core rejected the program: ")
        .unwrap_or(error);
    let (name, detail) = error.split_once(": cannot prove the ")?;
    (detail.starts_with("index ") || detail.starts_with("range ")).then_some(name)
}

/// Highlight an access only when it is the sole candidate in the function.
pub fn index_obligation(
    decl: proverb_syntax::Node<'_>,
    text: &str,
) -> Option<proverb_syntax::Diagnostic> {
    use proverb_syntax::{Diagnostic, Kind};
    fn collect<'a>(n: proverb_syntax::Node<'a>, sites: &mut Vec<proverb_syntax::Node<'a>>) {
        if n.kind() == Kind::IndexExpr {
            sites.push(n);
        }
        for child in n
            .children()
            .filter(|c| !c.is_token() && c.kind() != Kind::FnItem)
        {
            collect(child, sites);
        }
    }

    let mut sites = Vec::new();
    collect(decl.child(Kind::Block)?, &mut sites);
    let diagnostic = match sites.as_slice() {
        [] => return None,
        [site] => Diagnostic::new(
            codes::PROOF_NOT_FOUND,
            format!("cannot prove that `{}` is in bounds", site.text(text)),
            site.span(),
            "a bounds proof is needed here",
        ),
        _ => Diagnostic::new(
            codes::PROOF_NOT_FOUND,
            "cannot prove an index or range is in bounds",
            decl.span(),
            "a bounds proof is missing in this function",
        ),
    };
    Some(diagnostic.help("establish the bounds with a branch, `needs` contract or `assert`"))
}

/// Find the function whose character conversion lacks a scalar proof.
pub fn unproved_character_function(error: &str) -> Option<&str> {
    error
        .strip_prefix("core rejected the program: ")
        .unwrap_or(error)
        .strip_suffix(": cannot prove the character code is a Unicode scalar value")
}

pub fn character_proof_diagnostic(
    decl: proverb_syntax::Node<'_>,
    text: &str,
) -> Option<Diagnostic> {
    use proverb_syntax::{Kind, Node};
    fn find_calls<'a>(node: Node<'a>, text: &str, calls: &mut Vec<Node<'a>>) {
        if node.kind() == Kind::CallExpr
            && let Some(path) = node.child(Kind::PathExpr)
        {
            let parts: Vec<_> = path
                .children()
                .filter(|n| n.kind() == Kind::PathSeg)
                .filter_map(|n| n.child(Kind::Ident))
                .map(|n| n.text(text))
                .collect();
            if parts.as_slice() == ["char", "from"] {
                calls.push(node);
            }
        }
        for child in node
            .children()
            .filter(|n| !n.is_token() && n.kind() != Kind::FnItem)
        {
            find_calls(child, text, calls);
        }
    }
    let mut calls = Vec::new();
    find_calls(decl.child(Kind::Block)?, text, &mut calls);
    let span = match calls.as_slice() {
        [] => return None,
        [call] => call.span(),
        _ => decl.span(),
    };
    let diagnostic = Diagnostic::new(
        codes::PROOF_NOT_FOUND,
        "cannot prove the character code is a Unicode scalar value",
        span,
        "a scalar proof is needed",
    )
    .help("prove the code is at most 0x10FFFF and outside 0xD800..0xE000");
    Some(diagnostic)
}

/// Whether the core checker accepts the program, as a diagnostic if not:
/// where in the source it is cannot be said yet, so it is reported at the
/// function the checker names, or at the start of the first file.
pub fn check_core(resolved: &Resolved, elaborated: &Elaborated) -> Option<(FileId, Diagnostic)> {
    check_core_with_memo(resolved, elaborated, 0, None)
}

pub fn check_core_with_memo(
    resolved: &Resolved,
    elaborated: &Elaborated,
    threads: usize,
    memo: Option<&mut proverb_core::check_memo::CheckMemo>,
) -> Option<(FileId, Diagnostic)> {
    let err = if let Some(memo) = memo {
        proverb_core::source_fact_scope::check_program_with_memo(
            &elaborated.program,
            &elaborated.fact_scopes,
            threads,
            memo,
        )
    } else if elaborated.fact_scopes.is_empty() {
        proverb_core::check_program(&elaborated.program)
    } else {
        proverb_core::source_fact_scope::check_program(&elaborated.program, &elaborated.fact_scopes)
    }
    .err()?;
    if let Some(name) = index_obligation_function(&err)
        && let Some((_, file, node)) = elaborated.sources.iter().find(|(n, _, _)| n == name)
    {
        let source = resolved.world.file(*file);
        if let Some(d) = index_obligation(source.parsed.tree.node(*node), &source.text) {
            return Some((*file, d));
        }
    }
    if let Some(name) = unproved_character_function(&err)
        && let Some((_, file, node)) = elaborated.sources.iter().find(|(n, _, _)| n == name)
    {
        let f = resolved.world.file(*file);
        if let Some(d) = character_proof_diagnostic(f.parsed.tree.node(*node), &f.text) {
            return Some((*file, d));
        }
    }
    for (name, file, _) in &elaborated.sources {
        if let Some(rest) = err.strip_prefix(&format!("{name}: source site "))
            && let Some((site, why)) = rest.split_once(": ")
            && why.starts_with("cannot prove ")
            && let Ok(site) = site.parse::<u32>()
        {
            let source = resolved.world.file(*file);
            let node = source.parsed.tree.node(site);
            if let Some(goal) = node.child(proverb_syntax::Kind::ParenExpr) {
                return Some((
                    *file,
                    codes::runtime_proof(goal.span(), goal.text(&source.text)),
                ));
            }
        }
    }
    if let Some((_, file, node)) = elaborated
        .sources
        .iter()
        .find(|(name, _, _)| err.starts_with(&format!("{name}: at return, cannot prove ")))
    {
        let source = resolved.world.file(*file);
        let decl = source.parsed.tree.node(*node);
        if let (Some(gives), Some(body)) = (
            decl.child(proverb_syntax::Kind::Gives),
            decl.child(proverb_syntax::Kind::Block),
        ) {
            use proverb_syntax::Kind;
            fn has_control(n: proverb_syntax::Node<'_>) -> bool {
                matches!(
                    n.kind(),
                    Kind::ReturnExpr
                        | Kind::IfExpr
                        | Kind::MatchExpr
                        | Kind::LoopExpr
                        | Kind::WhileExpr
                        | Kind::ForExpr
                ) || n.children().filter(|c| !c.is_token()).any(has_control)
            }
            // Until return provenance is retained, identify a returned value
            // only when the source has one unambiguous straight-line tail.
            let tail = body
                .children()
                .filter(|n| !n.is_token())
                .last()
                .filter(|n| n.kind() == Kind::ExprStmt && n.child(Kind::Semi).is_none());
            if let Some(tail) = tail.filter(|_| !has_control(body)) {
                return Some((
                    *file,
                    codes::returned_postcondition(
                        tail.span(),
                        gives.span(),
                        gives.text(&source.text),
                    ),
                ));
            }
            return Some((
                *file,
                codes::postcondition_proof(gives.span(), gives.text(&source.text), body.span()),
            ));
        }
    }
    let signed_remainder =
        err.strip_suffix(": remainder: cannot exclude signed minimum with divisor minus one");
    let obligation = err
        .strip_suffix(": division: the divisor is not known to be non-zero")
        .map(|name| (name, None))
        .or_else(|| {
            err.rsplit_once(": shift: the count is not known to be less than ")
                .and_then(|(name, bits)| bits.parse::<u32>().ok().map(|bits| (name, Some(bits))))
        })
        .or_else(|| signed_remainder.map(|name| (name, None)));
    if let Some((name, width)) = obligation
        && let Some((_, file, node)) = elaborated.sources.iter().find(|(n, _, _)| n == name)
    {
        let source = resolved.world.file(*file);
        let decl = source.parsed.tree.node(*node);
        let shift = width.is_some();
        let mut operands = vec![];
        fn collect<'a>(
            n: proverb_syntax::Node<'a>,
            text: &'a str,
            shift: bool,
            out: &mut Vec<(proverb_syntax::Node<'a>, bool)>,
        ) {
            use proverb_syntax::Kind;
            if matches!(n.kind(), Kind::BinExpr | Kind::AssignExpr) {
                let op: String = n
                    .children()
                    .filter(|c| c.is_token())
                    .map(|c| c.text(text))
                    .collect();
                let op = op.trim_end_matches('=');
                let relevant = if shift {
                    matches!(op, "<<" | ">>")
                } else {
                    matches!(op, "/" | "%")
                };
                if relevant && let Some(rhs) = n.children().filter(|c| !c.is_token()).nth(1) {
                    out.push((rhs, op == "%"));
                }
            }
            for child in n
                .children()
                .filter(|c| !c.is_token() && c.kind() != Kind::FnItem)
            {
                collect(child, text, shift, out);
            }
        }
        if let Some(body) = decl.child(proverb_syntax::Kind::Block) {
            collect(body, &source.text, shift, &mut operands);
        }
        if let [(operand, remainder)] = operands.as_slice() {
            return Some((
                *file,
                if signed_remainder.is_some() {
                    codes::signed_remainder_proof(operand.span())
                } else if let Some(bits) = width {
                    codes::shift_proof(operand.span(), operand.text(&source.text), bits)
                } else if *remainder {
                    codes::remainder_proof(operand.span(), operand.text(&source.text))
                } else {
                    codes::nonzero_proof(operand.span(), operand.text(&source.text))
                },
            ));
        }
        // Until statement provenance is retained, identify the function and
        // every candidate rather than falsely blaming its first operation.
        if !operands.is_empty() {
            let (message, help) = if signed_remainder.is_some() {
                (
                    "cannot exclude signed remainder overflow",
                    "exclude the signed minimum / -1 pair before each remainder",
                )
            } else if shift {
                (
                    "cannot prove every shift count is below its operand's bit width",
                    "establish `count < bit_width` before each shift, with a contract, branch or assert",
                )
            } else {
                (
                    "cannot prove every divisor is nonzero",
                    "establish `divisor != 0` before each division or remainder, with a contract, branch or assert",
                )
            };
            let mut diagnostic = proverb_syntax::Diagnostic::new(
                codes::PROOF_NOT_FOUND,
                message,
                decl.span(),
                "a required proof is missing in this function",
            )
            .help(help);
            for (operand, _) in operands {
                diagnostic =
                    diagnostic.also(operand.span(), "this operand requires a proof at its use");
            }
            return Some((*file, diagnostic));
        }
    }
    if let Some((_, file, node)) = elaborated
        .sources
        .iter()
        .find(|(name, _, _)| err.starts_with(&format!("{name}: cannot prove ")))
    {
        let source = resolved.world.file(*file);
        let decl = source.parsed.tree.node(*node);
        let mut proofs = vec![];
        fn collect_proofs<'a>(
            n: proverb_syntax::Node<'a>,
            out: &mut Vec<proverb_syntax::Node<'a>>,
        ) {
            if n.kind() == proverb_syntax::Kind::ProveExpr
                && let Some(goal) = n.child(proverb_syntax::Kind::ParenExpr)
            {
                out.push(goal);
            }
            for child in n
                .children()
                .filter(|c| !c.is_token() && c.kind() != proverb_syntax::Kind::FnItem)
            {
                collect_proofs(child, out);
            }
        }
        if let Some(body) = decl.child(proverb_syntax::Kind::Block) {
            collect_proofs(body, &mut proofs);
        }
        if let [goal] = proofs.as_slice() {
            return Some((
                *file,
                codes::runtime_proof(goal.span(), goal.text(&source.text)),
            ));
        }
    }
    // Scope overlays use a private declaration key to distinguish identically
    // spelled methods, including implementations of two traits for one type.
    // Never show that key in a user diagnostic.
    for (key, file, node) in &elaborated.sources {
        if let Some(why) = err.strip_prefix(&format!("{key}: ")) {
            let source = resolved.world.file(*file);
            let decl = source.parsed.tree.node(*node);
            let name = decl.child(proverb_syntax::Kind::Ident).unwrap_or(decl);
            return Some((
                *file,
                codes::core_rejected(name.span(), &format!("{}: {why}", name.text(&source.text))),
            ));
        }
    }
    // the checker's messages start with the function's name
    // the program's own declarations before the standard library's
    let w = &resolved.world;
    let named = |it: &&proverb_resolve::Item| {
        err.starts_with(&format!("{}:", it.name)) || err.contains(&format!("`{}`", it.name))
    };
    let at = w
        .items
        .iter()
        .filter(|it| !w.in_std(it.module))
        .find(named)
        .or_else(|| w.items.iter().find(named));
    let (file, span) = match at {
        Some(it) => (it.file, it.name_span),
        None => (w.root_file(), proverb_syntax::Span::at(0)),
    };
    Some((file, codes::core_rejected(span, &err)))
}
