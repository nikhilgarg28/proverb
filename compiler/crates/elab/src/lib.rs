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
mod inline;
mod logic;
pub mod logical_access;
mod lower;
mod permissions;
mod replay;
mod source_std;

use proverb_core::{EnumDecl, Linkage, Program, StructDecl};
use proverb_resolve::{FileId, ItemId, Resolved};
use proverb_syntax::{Diagnostic, Kind as SyntaxKind};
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
            out.push_str(&proverb_syntax::render_text(&f.source(), d));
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
    std_logical_props: std::collections::HashSet<ItemId>,
    borrowed_lifetime_needs: HashMap<FnId, Vec<proverb_core::Param>>,
    lifetime_gives: HashMap<FnId, Vec<proverb_core::Param>>,
    lifetime_bindings: HashMap<FnId, proverb_core::Intrinsic>,
    shared_scope: Option<(FnId, FnId)>,
    mutable_scope: Option<(FnId, FnId)>,
    /// in macro code: the core names of the struct that holds a `str`, and
    /// of the functions that make one from a literal, join two and compare
    /// two, which the compile-time evaluator supplies
    pub(crate) macro_str: Option<MacroStr>,
}

#[derive(Clone)]
pub(crate) struct MacroStr {
    pub(crate) ty: String,
    pub(crate) literal: String,
    pub(crate) concat: String,
    pub(crate) equal: String,
}

/// Elaborate the code of macros (`macro.fn.code`): as `elaborate`, with a
/// `str` a value the compile-time evaluator holds. The program declares a
/// struct `ꞏStr`, which is the core's type of `str`, and functions
/// `ꞏstrlit`, `ꞏconcat` and `ꞏstreq`, which are a literal, `+` and `==`.
pub fn elaborate_macro_code(resolved: &Resolved, checked: &Checked, threads: usize) -> Elaborated {
    run(resolved, checked, threads, None, true).0
}

/// The core name of a declaration; `modules` holds each module's path,
/// written once.
fn item_name(resolved: &Resolved, modules: &[String], id: ItemId) -> String {
    let w = &resolved.world;
    let item = w.item(id);
    let first_root = w.packages.first().map(|p| p.root);
    let name = if Some(item.module) == first_root {
        item.name.clone()
    } else {
        format!("{}::{}", modules[item.module.0 as usize], item.name)
    };
    // File-private helpers can share a spelling. Keep the resolved
    // declaration identity after module and file scopes have been erased.
    let competing = w
        .module(item.module)
        .names
        .get(&item.name)
        .is_some_and(|ids| {
            ids.iter()
                .any(|other| *other != id && w.item(*other).kind == item.kind)
        });
    if competing {
        format!("{name}#{}", id.0)
    } else {
        name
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
            generics
                .iter()
                .any(|g| g.decl == name.index() && g.opaque_index.is_some())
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
                    && matches!(def,Some(Def::Item(id)) if resolved.world.item(id).kind==proverb_resolve::ItemKind::Interface);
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

/// Direct source calls supply these erased inputs through the typed call
/// requirement. Trait and implementation signatures still use their own ABI.
fn has_proof_inputs(f: &proverb_types::FnSig) -> bool {
    !f.logic
        && !f.resource_step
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
) -> (Elaborated, SourceReuse) {
    run(resolved, checked, threads, Some(cache), false)
}

pub struct SourceReuse {
    pub bodies: Reuse,
    pub proofs: Reuse,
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
    macro_code: bool,
) -> (Elaborated, SourceReuse) {
    let sigs = &checked.sigs;
    let mut diags = Vec::new();
    let source_std = source_std::select(resolved, checked);
    let mut names = Names {
        never_type_used: Default::default(),
        items: HashMap::default(),
        fns: HashMap::default(),
        logical_types: HashMap::default(),
        std_logical_props: source_std.logical_props.clone(),
        borrowed_lifetime_needs: HashMap::default(),
        lifetime_gives: HashMap::default(),
        lifetime_bindings: HashMap::default(),
        shared_scope: None,
        mutable_scope: None,
        macro_str: None,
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
    };
    let mut adts: Vec<(&ItemId, &proverb_types::AdtSig)> = sigs.adts.iter().collect();
    adts.sort_by_key(|(id, _)| id.0);
    let mut logical_definitions = Vec::new();
    for (id, adt) in &adts {
        if unlowered_std(adt.file)
            && !source_std.types.contains(id)
            && !(test_module.is_some() && resolved.world.is_std_item(**id, "result", "Result"))
        {
            continue;
        }
        if let Some(definition) = logic::opaque_type(resolved, &checked.sigs, adt) {
            names.logical_types.insert(**id, definition.name.clone());
            logical_definitions.push(definition);
            continue;
        }
        names
            .items
            .insert(**id, item_name(resolved, &modules, **id));
    }
    for (&id, tr) in &sigs.traits {
        if !unlowered_std(tr.file)
            || source_std.traits.contains(&id)
            || source_std.logical_traits.contains(&id)
        {
            names.items.insert(id, item_name(resolved, &modules, id));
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
            (SyntaxKind::Needs, &mut names.borrowed_lifetime_needs),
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
        let name = if let Some(tr) = f.trait_owner {
            format!("{}::{}", item_name(resolved, &modules, tr), f.name)
        } else {
            match f.owner {
                Some(o) => match sigs.interner.global_kind(sigs.impls[o.0 as usize].self_ty) {
                    Kind::Adt(id, _) => {
                        format!("{}::{}", item_name(resolved, &modules, id), f.name)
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
                            f.node
                        )
                    },
                    |item| item_name(resolved, &modules, *item),
                ),
            }
        };
        names.fns.insert(id, name);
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

    if macro_code {
        let item = |n: &str| {
            names
                .items
                .iter()
                .find(|(id, _)| resolved.world.item(**id).name == n)
                .map(|(_, core)| core.clone())
        };
        let function = |n: &str| {
            names
                .fns
                .iter()
                .find(|(id, _)| sigs.fns[id.0 as usize].name == n)
                .map(|(_, core)| core.clone())
        };
        let g = proverb_syntax::shown::GENERATED;
        if let (Some(ty), Some(literal), Some(concat), Some(equal)) = (
            item(&format!("{g}Str")),
            function(&format!("{g}strlit")),
            function(&format!("{g}concat")),
            function(&format!("{g}streq")),
        ) {
            names.macro_str = Some(MacroStr {
                ty,
                literal,
                concat,
                equal,
            });
        }
    }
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
        perms: if names.borrowed_lifetime_needs.is_empty() {
            Vec::new()
        } else {
            vec![(permissions::TOKEN.into(), true)]
        },
        fns: Vec::new(),
    };
    for (id, adt) in adts {
        if !names.items.contains_key(id) {
            continue;
        }
        let lw = lower::Types {
            never_type_used: &names.never_type_used,
            sigs,
            names: &names,
            local: None,
            parameters: &adt.generics,
            instance: None,
        };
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
        if let Some(span) = pending_bounds(resolved, adt.file, decl, false, &adt.generics) {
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
                for f in adt.fields.iter().filter(|f| f.logical) {
                    diags.push((
                        adt.file,
                        codes::not_yet(
                            f.span,
                            "this logical field",
                            "proof or permission fields in a source struct",
                        ),
                    ));
                    ok = false;
                }
                for f in adt.fields.iter().filter(|f| !f.logical) {
                    let ty = if sealed_reference {
                        lw.sealed_ref_field(f.ty)
                    } else {
                        lw.core_ty(f.ty)
                    };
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
                                codes::not_yet(
                                    f.span,
                                    "this field's type",
                                    "a field of a type the core cannot hold yet",
                                ),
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
                                bounds: vec![],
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
                                        "a payload of a type the core cannot hold yet",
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
                instance: None,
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
                        codes::not_yet(
                            item.name_span,
                            "alias target",
                            "an extern alias target outside the core fragment",
                        ),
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
        emit_function(i).then(|| logic::typed_postcondition(resolved, checked, FnId(i as u32)))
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
    let local_names = cache.map(|_| replay::local_names(checked, &names));
    let lowered = proverb_resolve::in_parallel(sigs.fns.len(), threads, |i| {
        let f = &sigs.fns[i];
        let Some(typed) = typed_contracts[i] else {
            return (None, None);
        };
        let id = FnId(i as u32);
        if f.logic && !f.resource_step {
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
        let cached = cache.zip(local_names).and_then(|(cache, local_names)| {
            let revision = checked.revisions.get(i).copied().flatten()?;
            Some((
                cache,
                replay::lowered_key(revision, local_names, id, body, &names),
            ))
        });
        let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
        if let Some((cache, key)) = cached
            && !proverb_macros::is_definition(&f.name)
            && let Some(wire) = cache.read("lowered-body", f.file.0 as usize, i, key)
            && let Some((previous_typed, lowered)) = replay::decode_lowered(&wire, decl)
            && previous_typed == typed
        {
            return (Some(Ok(lowered)), Some(true));
        }
        let lowered = lower::function(resolved, checked, &names, id, f, body, typed, None);
        if let Some((cache, key)) = cached
            && let Ok(lowered) = &lowered
            && lowered.uses.is_empty()
            && !proverb_macros::is_definition(&f.name)
            && let Some(wire) = replay::encode_lowered(typed, lowered, decl)
        {
            cache.write("lowered-body", f.file.0 as usize, i, key, wire);
        }
        (Some(lowered), cached.map(|_| false))
    });
    let mut trait_members: HashMap<ItemId, Vec<proverb_core::GenericFnDecl>> = HashMap::default();
    let mut impl_members: HashMap<proverb_types::ImplId, Vec<proverb_core::GenericFnDecl>> =
        HashMap::default();
    let mut proof_sites = HashMap::default();
    let mut source_scopes = Vec::new();
    // the definition checks of macros, as core, and each function's uses
    // (RFC 0016): placed by `inline` below
    let mut defs: HashMap<String, (proverb_core::FnDecl, Vec<inline::Use>)> = HashMap::default();
    let mut def_at: HashMap<String, (FileId, proverb_syntax::Span)> = HashMap::default();
    let mut def_failed: HashMap<String, (FileId, proverb_syntax::Diagnostic)> = HashMap::default();
    let mut fn_uses: HashMap<String, (FileId, proverb_syntax::Span, Vec<inline::Use>)> =
        HashMap::default();
    let mut reuse = Reuse::default();
    let mut uses_guard_storage = false;
    for (i, (f, (r, status))) in sigs.fns.iter().zip(lowered).enumerate() {
        if let Some(hit) = status {
            reuse.reused += usize::from(hit);
            reuse.recomputed += usize::from(!hit);
        }
        if proverb_macros::is_definition(&f.name) {
            let core = names.fns[&FnId(i as u32)].clone();
            def_at.insert(core.clone(), (f.file, f.name_span));
            match r {
                Some(Ok(lowered)) => {
                    program.statics.extend(lowered.literals);
                    let mut decl = lowered.definition;
                    // a definition check holds no source fact scope: its
                    // lexical markers go before its uses are placed
                    if let (Some(markers), Some(body)) = (lowered.source_scopes, decl.body.take()) {
                        match markers.strip_scoped(body) {
                            Ok(code) => decl.body = Some(code.erase()),
                            Err(message) => {
                                def_failed.insert(
                                    core,
                                    (f.file, codes::core_rejected(f.name_span, &message)),
                                );
                                continue;
                            }
                        }
                    }
                    defs.insert(core, (decl, lowered.uses));
                }
                Some(Err(d)) => {
                    def_failed.insert(core, (f.file, *d));
                }
                None => {}
            }
            continue;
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
                if !lowered.proofs.events.is_empty() {
                    proof_sites.insert(FnId(i as u32), lowered.proofs);
                }
                if !lowered.uses.is_empty() {
                    fn_uses.insert(decl.name.clone(), (f.file, f.name_span, lowered.uses));
                }
                let lw = lower::Types {
                    never_type_used: &names.never_type_used,
                    sigs,
                    names: &names,
                    local: None,
                    parameters: &f.generics,
                    instance: None,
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
                    logical: f.logic && !f.resource_step,
                };
                let owner = if let Some(tr) = f.trait_owner {
                    Some((1 + sigs.traits[&tr].generics.len(), true, tr.0))
                } else {
                    f.owner
                        .filter(|o| sigs.impls[o.0 as usize].interface.is_some())
                        .map(|o| (sigs.impls[o.0 as usize].generics.len(), false, o.0))
                };
                if let Some((outer, is_trait, id)) = owner {
                    generic.parameters = generic.parameters[outer..].to_vec();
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
                } else if (f.generics.is_empty() || f.resource_step) && generic.bounds.is_empty() {
                    program.fns.push(generic.definition);
                } else {
                    program.generics.functions.push(generic);
                }
            }
            Some(Err(d)) => diags.push((f.file, *d)),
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
        if let Some(span) = pending_bounds(resolved, tr.file, decl, true, &[]) {
            diags.push((
                tr.file,
                codes::not_yet(
                    span,
                    "declared here",
                    "an unsupported trait declaration requirement",
                ),
            ));
            continue;
        }

        if let Some(span) = proverb_types::unsupported_supertrait(resolved, tr) {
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
        if tr
            .generics
            .iter()
            .any(|p| p.kind != proverb_types::GenericKind::Type)
        {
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
            bound_nodes: vec![],
        }];
        outer.extend(tr.generics.clone());
        let lw = lower::Types {
            never_type_used: &names.never_type_used,
            sigs,
            names: &names,
            local: None,
            parameters: &outer,
            instance: None,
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
                || a.value.is_some()
                || pending_bounds(resolved, tr.file, source, true, &[]).is_some()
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
        program.generics.traits.push(proverb_core::TraitDecl {
            logical_interface: None,
            logical_models: vec![],
            logical_self_snapshot: false,
            name: names.items[&id].clone(),
            parameters: generic_parameters(&tr.generics),
            indices: vec![],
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
        if let Some(span) = pending_bounds(resolved, d.file, decl, true, &[]) {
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
        // The pure resource interface and its law witnesses are checked in
        // the logical environment. It has no runtime dispatch table.
        if source_std.logical_traits.contains(tr) {
            continue;
        }
        let Some(name) = names.items.get(tr) else {
            diags.push((
                d.file,
                codes::not_yet(
                    decl.span(),
                    "declared here",
                    "an implementation of a standard trait not elaborated yet",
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
            instance: None,
        };
        let application = d.interface_args.as_ref().and_then(|ts| {
            Some(proverb_core::TraitApplication {
                name: name.clone(),
                receiver: lw.core_ty(d.self_ty)?,
                types: ts.iter().map(|t| lw.core_ty(*t)).collect::<Option<_>>()?,
                indices: vec![],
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
        program.generics.impls.push(proverb_core::ImplDecl {
            logical_witness: None,
            name: format!("impl {}:{}", d.file.0, d.node),
            parameters: generic_parameters(&d.generics),
            indices: vec![],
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
    let mut proof_cache = cache.map(replay::ProofCache::new);
    logic::elaborate(
        resolved,
        checked,
        &names,
        (&proof_sites, &typed_contracts),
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
            Ok(code) => {
                definition.body = Some(code.erase());
                if code.has_scopes() && !code.root_scope_is_redundant() {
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
    // the uses of macros, placed in the functions as their source fact
    // scopes left them (RFC 0016)
    place_macro_uses(&mut program, defs, def_at, def_failed, fn_uses, &mut diags);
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
    let at = resolved.world.items.iter().find(|it| {
        err.starts_with(&format!("{}:", it.name)) || err.contains(&format!("`{}`", it.name))
    });
    let (file, span) = match at {
        Some(it) => (it.file, it.name_span),
        None => (FileId(0), proverb_syntax::Span::at(0)),
    };
    Some((file, codes::core_rejected(span, &err)))
}

/// Place the code of each macro use the front end checked as a call
/// (`inline`): first in the definitions, whose templates may use macros,
/// then in the program's functions.
fn place_macro_uses(
    program: &mut proverb_core::Program,
    mut defs: HashMap<String, (proverb_core::FnDecl, Vec<inline::Use>)>,
    def_at: HashMap<String, (FileId, proverb_syntax::Span)>,
    mut def_failed: HashMap<String, (FileId, proverb_syntax::Diagnostic)>,
    mut fn_uses: HashMap<String, (FileId, proverb_syntax::Span, Vec<inline::Use>)>,
    diags: &mut Vec<(FileId, proverb_syntax::Diagnostic)>,
) {
    if defs.is_empty() && fn_uses.is_empty() {
        return;
    }
    let mut done: HashMap<String, proverb_core::FnDecl> = HashMap::default();
    let mut next = 0usize;
    // a definition whose template uses macros is placed after theirs
    for _ in 0..=proverb_macros::ROUNDS {
        let names: Vec<String> = defs.keys().cloned().collect();
        for name in names {
            let (decl, uses) = &defs[&name];
            let mut d = decl.clone();
            let ok = match d.body.as_mut() {
                Some(b) => inline::uses(b, uses, &done, &mut next).is_ok(),
                None => true,
            };
            if ok {
                defs.remove(&name);
                done.insert(name, d);
            }
        }
        if defs.is_empty() {
            break;
        }
    }
    // what is left uses itself, through its own template or another's
    for name in defs.keys() {
        let Some(&(file, span)) = def_at.get(name) else {
            continue;
        };
        let shown = name.split('\u{A78F}').next().unwrap_or(name).to_string();
        def_failed.insert(
            name.clone(),
            (
                file,
                proverb_syntax::Diagnostic::new(
                    proverb_syntax::Code(408),
                    format!("`{shown}!` is used in its own template, so its code never ends"),
                    span,
                    "this template uses its own macro",
                )
                .note("a macro's template may use other macros, but not, directly or through them, itself"),
            ),
        );
    }
    let mut reported: std::collections::HashSet<String> = Default::default();
    for f in program.fns.iter_mut().chain(
        program
            .generics
            .functions
            .iter_mut()
            .map(|g| &mut g.definition),
    ) {
        let Some((file, span, uses)) = fn_uses.remove(&f.name) else {
            continue;
        };
        let Some(body) = f.body.as_mut() else {
            continue;
        };
        if let Err(why) = inline::uses(body, &uses, &done, &mut next) {
            // a template that could not be made core is reported once, at
            // the macro
            let failed = def_failed
                .iter()
                .find(|(n, _)| why.contains(n.as_str()))
                .filter(|(n, _)| reported.insert((*n).clone()));
            match failed {
                Some((_, (file, d))) => diags.push((*file, d.clone())),
                None if failed.is_none()
                    && !def_failed.keys().any(|n| why.contains(n.as_str())) =>
                {
                    diags.push((
                        file,
                        codes::not_yet(
                            span,
                            "in this function",
                            &format!("a macro use whose code cannot be placed: {why}"),
                        ),
                    ))
                }
                None => {}
            }
        }
    }
}
