//! The typed tree of a checked declaration (`proverb-typed`), for
//! elaboration and for the Lean elaboration model.
//!
//! A tree is made from what checking found: the signatures, the body's
//! types and calls, and the syntax tree. Nothing here decides a type; it
//! writes down, as nodes, what checking decided, and every step the source
//! leaves implicit: each read of a place is a move or a copy, a primitive
//! operator is a call of its trait member, `&&` and `||` are `if`s.
//!
//! A declaration that uses a form this stage does not cover yet gets no
//! tree: [`emit_fn`] answers [`Unsupported`] with the node and what it is,
//! and the caller reports it. So a type this stage does not know never
//! reaches elaboration.
//!
//! The tables of a tree are filled in the order of a fixed walk of the
//! declaration, so its bytes depend on the declaration and the signatures
//! alone, never on the number of threads.

use crate::check::{Body, CallImpl, exprs};
use crate::constants::ConstValue;
use crate::items::{Decidable, FnId, FnSig, GenericKind, Mode, Sigs};
use crate::ty::{HIDDEN_COPY, HIDDEN_LINEAR, HIDDEN_LOCAL, HIDDEN_LOGICAL, Kind, Std, Ty, View};
use proverb_intern::Name;
use proverb_resolve::{Def, FileId, ItemId, ItemKind, Resolved};
use proverb_syntax::hash::FastMap;
use proverb_syntax::{Kind as K, Node};
use proverb_typed as t;
use std::collections::{BTreeMap, HashSet};

mod admission;
mod logic;
pub mod macro_code;
mod passed_on;
mod pointers;
mod props;
pub use admission::{DeclarationSession, declaration_errors};
use logic::Evidence;
use passed_on::Passing;

/// The output vector is already a lookup table for small declarations.
/// Build the reverse index only when the fifth distinct entry arrives.
/// Its order never determines the IDs used in the signature or body.
fn intern_entry<T: Eq + std::hash::Hash + Clone>(
    values: &mut Vec<T>,
    index: &mut FastMap<T, u32>,
    value: T,
) -> u32 {
    const SMALL: usize = 4;
    let next = values.len();
    if next <= SMALL {
        if let Some(id) = values.iter().position(|v| *v == value) {
            return id as u32;
        }
        if next == SMALL {
            index.reserve(next + 1);
            index.extend(
                values
                    .iter()
                    .cloned()
                    .enumerate()
                    .map(|(i, v)| (v, i as u32)),
            );
        }
    } else if let Some(&id) = index.get(&value) {
        return id;
    }
    if next >= SMALL {
        index.insert(value.clone(), next as u32);
    }
    values.push(value);
    next as u32
}

#[test]
fn typed_table_preserves_first_use_order_across_index_creation() {
    let mut values = Vec::new();
    let mut index = FastMap::default();
    for count in 1..=32 {
        for i in (0..count).rev() {
            assert_eq!(intern_entry(&mut values, &mut index, format!("path{i}")), i);
        }
        assert_eq!(values.len(), count as usize);
        assert_eq!(index.is_empty(), count <= 4);
    }
}

/// A form this stage does not put in a tree yet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported {
    /// the syntax node, in the declaration's file
    pub node: u32,
    /// what it is, in source terms
    pub what: String,
    /// Invalid source has a specific diagnostic, unlike an uncovered form.
    pub problem: Option<SourceProblem>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SourceProblem {
    /// A runtime function called from logical code (`logic.fn`).
    RuntimeCallInLogic,
    UnrestrictedLogicalCarrier,
    /// A call whose `needs` entry names an opaque key (a lifetime, a
    /// location) the call does not fix (`fn.contract.determined`): the
    /// callee's parameter.
    UndeterminedNeed(String),
    MissingRecordIndices,
    MissingDerive,
    MacroExpansion,
    MacroMove,
}

impl Unsupported {
    pub(crate) fn new(node: u32, what: impl Into<String>) -> Self {
        Self {
            node,
            what: what.into(),
            problem: None,
        }
    }
}

type R<T> = Result<T, Unsupported>;

/// An operand of a comparison: written, or bound to a local before.
#[derive(Clone, Copy)]
enum Operand<'a> {
    Node(Node<'a>),
    Temp {
        local: t::LocalId,
        ty: Ty,
        ty_id: t::TyId,
        at: Node<'a>,
    },
}

fn unsupported<T>(node: Node<'_>, what: impl Into<String>) -> R<T> {
    Err(Unsupported::new(node.index(), what))
}

/// Module and name identify visible items. Private declarations in
/// sibling files may share a spelling. Mark each colliding private item
/// by its source identity so declarations and references agree regardless
/// of the order in which the files were read. So is each constant and static
/// of a block, whose name another block may use again.
pub fn item_path(resolved: &Resolved, sigs: &Sigs, id: ItemId) -> String {
    let world = &resolved.world;
    let item = world.item(id);
    let module = world.module(item.module);
    let mut path = module.path.join("::");
    path.push_str("::");
    path.push_str(&item.name);
    let names = || module.names.get(&item.name);
    let clashes = || names().is_some_and(|ids| ids.iter().any(|&other| other != id));
    if item.local || item.vis == proverb_resolve::Vis::File && clashes() {
        path.push('#');
        path.push_str(&sigs.identities.mark(item.file, item.node));
    }
    path
}

/// The canonical path of a function: a free function by its item, a
/// method by its owner's path, a trait member by its trait's, a member of
/// a trait implementation by the implementation's.
pub fn fn_path(resolved: &Resolved, sigs: &Sigs, id: FnId) -> String {
    let f = &sigs.fns[id.0 as usize];
    // Use the revision's node index. Iterating fn_of_item for each
    // function and call also records a dependency on the entire program.
    if f.owner.is_none()
        && f.trait_owner.is_none()
        && let Some(item) = sigs.identities.item_at(f.file, f.node)
        && sigs.fn_of_item.get(&item) == Some(&id)
        && matches!(
            resolved.world.item(item).kind,
            ItemKind::Fn | ItemKind::Const | ItemKind::Macro
        )
    {
        return item_path(resolved, sigs, item);
    }
    if let Some(trait_id) = f.trait_owner
        && f.owner.is_none()
    {
        return format!("{}::{}", item_path(resolved, sigs, trait_id), f.name);
    }
    if let Some(owner) = f.owner {
        // A reserved ABI symbol carries the trusted accessor's identity
        // through Core. No source identifier can spell this symbol.
        let file = resolved.world.file(f.file);
        if resolved.world.in_std(file.module)
            && let Some(item) =
                proverb_resolve::lang_attr(file.parsed.tree.node(f.node), &file.text)
            && matches!(
                item.as_str(),
                "ref.deref"
                    | "ref_mut.deref"
                    | "ref_mut.deref_mut"
                    | "ref_mut.freeze"
                    | "foreign.get"
                    | "foreign.get_mut"
                    | "c.str.from_bytes"
                    | "c.str.first_bytes"
            )
        {
            return format!("${item}");
        }
        return format!("{}::{}", impl_path(resolved, sigs, owner), f.name);
    }
    // A function declared in a block: its identity tells it apart.
    let file = &resolved.world.file(f.file);
    let module = resolved.world.module(file.module).path.join("::");
    format!(
        "{module}::{}#{}",
        f.name,
        sigs.identities.mark(f.file, f.node)
    )
}

/// An implementation block: inherent ones are named by their type, trait
/// implementations by their module and their identity's mark.
pub(crate) fn generated_trait_path(
    resolved: &Resolved,
    subject: ItemId,
    key: crate::identity::Identity,
) -> String {
    let world = &resolved.world;
    let module = world
        .module(world.file(world.item(subject).file).module)
        .path
        .join("::");
    format!("{module}::impl#{}", blake3::Hash::from_bytes(key).to_hex())
}

pub fn impl_path(resolved: &Resolved, sigs: &Sigs, id: crate::items::ImplId) -> String {
    let imp = &sigs.impls[id.0 as usize];
    let file = resolved.world.file(imp.file);
    let module = resolved.world.module(file.module).path.join("::");
    if imp.interface.is_none()
        && let Kind::Adt(adt, _) = sigs.interner.global_kind(imp.self_ty)
    {
        return item_path(resolved, sigs, adt);
    }
    if let Some(key) = sigs.generated_impl(id)
        && let Some(origin) = sigs.generated_source(&key)
    {
        return generated_trait_path(resolved, origin.subject, key);
    }
    format!(
        "{module}::impl#{}",
        sigs.identities.module_mark(imp.file, imp.node)
    )
}

/// The typed tree of a runtime function with a checked body, or of one
/// with no body (a required trait member) when `body` is empty.
pub fn emit_fn(resolved: &Resolved, sigs: &Sigs, body: &Body, id: FnId) -> R<t::TypedDecl> {
    emit_function(resolved, sigs, body, id, None).map(|(tree, _)| tree)
}

/// A shared function keeps its full runtime export. In the guest, a
/// bracket must first certify the resolved accessor before lowering to
/// an element place. A replayed runtime export has no body tables, so
/// recover them from the same source when that certification is needed.
pub(crate) fn shared_tree(
    resolved: &Resolved,
    sigs: &Sigs,
    id: FnId,
    body: Option<&Body>,
    runtime: impl FnOnce() -> R<t::TypedDecl>,
) -> R<t::TypedDecl> {
    let f = &sigs.fns[id.0 as usize];
    let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
    if !decl.subtree().any(|n| n.kind() == K::IndexExpr) {
        return runtime();
    }
    let recovered;
    let body = if let Some(body) = body {
        body
    } else {
        let foreign = crate::foreign::Values::new(crate::Reader::new(resolved), sigs);
        let cx = crate::body_context(crate::items::Reader::new(resolved), sigs, &foreign, true);
        recovered = crate::check::check_body(&cx, f);
        if recovered.diags.iter().any(|(_, d)| !d.is_warning()) {
            return unsupported(decl, "invalid shared function");
        }
        recovered
            .body
            .as_ref()
            .ok_or_else(|| Unsupported::new(f.node, "missing shared body"))?
    };
    emit_with_form(
        resolved,
        sigs,
        body,
        id,
        f,
        Some(macro_code::Form::Shared),
        None,
    )
    .map(|(tree, _)| tree)
}

/// Lengths of the declaration-local tables when signature emission
/// finishes. Worker metadata only. Body emission can append references
/// without changing earlier indices.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SignatureEnd {
    pub paths: usize,
    pub tys: usize,
    pub terms: usize,
    pub locals: usize,
    pub type_impls: usize,
    pub strategies: usize,
}

/// Whether a bound of a required member is on something that its own type
/// parameters don't decide, as `Self::Part: Boxed`. One on an associated type
/// of its own parameter is a bound that each caller meets.
fn constrains_receiver(sigs: &Sigs, f: &FnSig) -> bool {
    fn own(sigs: &Sigs, t: crate::ty::Ty, from: usize) -> bool {
        match sigs.interner.global_kind(t) {
            Kind::Param(i) => i as usize >= from,
            Kind::Associated(_, _, l, _) => {
                (sigs.interner.global_list(l).first()).is_some_and(|&t| own(sigs, t, from))
            }
            _ => false,
        }
    }
    constrained(sigs, f)
        && (!f.projected_copy.is_empty()
            || (f.bounds.iter().skip(1)).any(|b| !own(sigs, b.receiver, f.inherited_generics)))
}

/// [`crate::queries::needs_unrecorded_class`] for the types in the signature
/// of `f` and those of its body's locals and values.
fn needs_unrecorded_class(
    resolved: &Resolved,
    sigs: &Sigs,
    f: &FnSig,
    body: Option<&Body>,
) -> bool {
    let reader = crate::items::Reader::new(resolved);
    if reader.node(f.file, f.node).child(K::WhereClause).is_none() {
        return false;
    }
    let mut types: Vec<_> = f.params.iter().map(|p| p.ty).chain([f.ret]).collect();
    // the declarations' types and the body's own, in one store
    let mut store = crate::ty::Types::new(&sigs.interner);
    if let Some(body) = body {
        let own = body.locals.values().map(|l| l.ty);
        let mut memo = FastMap::default();
        let from = View {
            global: &sigs.interner,
            local: &body.local,
        };
        types.extend(
            own.chain(body.exprs.values().copied())
                .map(|t| crate::ty::import_type(&mut store, from, t, &mut memo)),
        );
    }
    crate::queries::needs_unrecorded_class(&reader, sigs, &store, f, types)
}

fn constrained(sigs: &Sigs, f: &FnSig) -> bool {
    !f.logic
        && f.trait_owner.is_some()
        && (!f.projected_copy.is_empty()
            || f.bounds.iter().skip(1).any(|b| {
                matches!(
                    sigs.interner.global_kind(b.receiver),
                    Kind::Associated(..) | Kind::Param(0)
                )
            }))
}

// The shared member-table ABI currently only returns owned values.
fn static_accessor(sigs: &Sigs, f: &FnSig) -> bool {
    (f.ret_mode != Mode::Val || !f.ret_places.is_empty()) && constrained(sigs, f)
}

fn emit_function(
    resolved: &Resolved,
    sigs: &Sigs,
    body: &Body,
    id: FnId,
    placement: Option<Placement<'_>>,
) -> R<(t::TypedDecl, SignatureEnd)> {
    let f = &sigs.fns[id.0 as usize];
    let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
    if sigs.computation(f, decl).is_some() {
        return unsupported(decl, "computed code needs the macro evaluator");
    }
    emit_with_form(resolved, sigs, body, id, f, None, placement)
}

type Placement<'a> = (
    &'a crate::templates::Templates,
    &'a crate::templates::Counts,
);

fn emit_with_form<'a>(
    resolved: &'a Resolved,
    sigs: &'a Sigs,
    body: &'a Body,
    id: FnId,
    f: &'a FnSig,
    form: Option<macro_code::Form<'a>>,
    placement: Option<Placement<'a>>,
) -> R<(t::TypedDecl, SignatureEnd)> {
    let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
    let extra = Extra::default();
    let mut e = Emit::new(resolved, sigs, body, &f.generics, f.file);
    e.form = form;
    e.placement = placement;
    e.extra = Some(&extra);
    e.owner = f.owner;
    e.projected_field = sigs.projected_field(f);
    e.equalities = &f.equalities;
    e.assumed = &f.bounds;
    e.projected_copy = &f.projected_copy;
    e.value_params = f.params.iter().map(|p| p.decl).collect();
    let path = e.path(fn_path(resolved, sigs, id));
    if !f.logic {
        e.returning = Some(decl);
        if let Some(body) = decl.child(K::Block) {
            e.note_returns(body);
        }
    }
    if !f.logic && needs_unrecorded_class(resolved, sigs, f, Some(body)) {
        return unsupported(
            decl,
            "a type that needs a `where` condition on another type than a parameter",
        );
    }
    let (mut kind, end) = e.fn_decl(decl, f)?;
    // the types evidence names may be indexed by the declaration's locals
    e.locals = std::mem::take(&mut kind.locals);
    let selected = if let Some(block) = decl.child(K::Block)
        && let Some((method, producer)) = sigs.method_body(f.file, block.index(), f.owner)
        && method.expression().is_some()
    {
        let Some(subject) = sigs.generated_subject(f.owner) else {
            return unsupported(block, "a method expression without its subject");
        };
        let (site, output) = e.selected_implementation(block, producer, subject)?;
        let receiver = kind
            .params
            .first()
            .filter(|_| f.receiver.is_some())
            .map(|p| p.ty);
        let fields = e.method_fields(block, subject, receiver, &output.requirements)?;
        let producer_sig = &sigs.fns[producer.0 as usize];
        let bounds = &producer_sig.bounds;
        let adt = &sigs.adts[&subject];
        let enumeration = adt.kind == crate::items::AdtKind::Enum;
        let interface = f
            .owner
            .and_then(|id| sigs.impls[id.0 as usize].application());
        let constructs = !enumeration
            && e.node(site)
                .subtree()
                .any(|n| crate::templates::initializers::sequence(n).is_some());
        if constructs {
            // As for a consuming initializer, the selected implementation
            // constructs the subject in its declaring module. Keep the file
            // of the quotation for name resolution and source locations.
            e.initializer_site = Some(adt.file);
        }
        let input = if bounds.is_empty() && !enumeration && interface.is_none() && !constructs {
            None
        } else {
            let Some(owner) = f.owner else {
                return unsupported(block, "missing the subject implementation");
            };
            let ty = sigs.impls[owner.0 as usize].self_ty;
            let mut store = crate::ty::Types::resume(&sigs.interner, e.view.local.clone());
            let mut proofs = Vec::new();
            for bound in bounds {
                let Some(proof) = crate::founded::projection_evidence(
                    sigs,
                    &mut store,
                    e.owner,
                    e.assumed,
                    bound.interface,
                    &[ty],
                ) else {
                    return unsupported(block, "missing a subject dictionary");
                };
                proofs.push(proof);
            }
            let mut projected = Vec::new();
            if let Some(goal) = interface {
                e.collect_projections(&mut store, ty, goal.interface, &mut projected);
            }
            e.read_more(block, store.into_local())?;
            let mut openable = Vec::new();
            for (_, _, _, interface, proof) in &projected {
                let CallImpl::Impl { id, .. } = proof else {
                    continue;
                };
                if !resolved.world.is_lang(*interface, "logic.partial_equiv") {
                    continue;
                }
                let t::ImplRef::Impl { path, .. } = e.impl_ref(block, proof)? else {
                    continue;
                };
                for &method in &sigs.impls[id.0 as usize].methods {
                    let selected = &sigs.fns[method.0 as usize];
                    if !structural_comparison(resolved, selected) {
                        continue;
                    }
                    if let Some(&member) = sigs.traits[interface]
                        .methods
                        .iter()
                        .find(|m| sigs.fns[m.0 as usize].name == selected.name)
                    {
                        openable.push((
                            e.path(fn_path(resolved, sigs, member)),
                            path,
                            e.path(fn_path(resolved, sigs, method)),
                        ));
                    }
                }
            }
            let projections = e.emit_projections(block, projected)?;
            let mut evidence = Vec::new();
            for (bound, proof) in bounds.iter().zip(&proofs) {
                evidence.push((e.trait_ref(block, bound)?, e.impl_ref(block, proof)?));
            }
            let variants = if enumeration {
                let mut entries = Vec::new();
                // The implementation header already checked the order and
                // identity of the subject parameters. Instantiate payloads
                // from the receiver, keeping types out of the guest.
                let Kind::Adt(item, args) = e.view.kind(ty) else {
                    return unsupported(block, "missing enum receiver");
                };
                if item != subject || e.view.list(args).len() != adt.generics.len() {
                    return unsupported(block, "invalid enum receiver");
                }
                let args = e.view.list(args).to_vec();
                let arguments = args
                    .into_iter()
                    .map(|t| e.ty(block, t))
                    .collect::<R<Vec<_>>>()?;
                for v in &adt.variants {
                    if v.unlisted {
                        return unsupported(block, "an unlisted variant");
                    }
                    let payload = v
                        .payload
                        .iter()
                        .map(|&ty| e.ty_in(block, ty, Some(&arguments)))
                        .collect::<R<Vec<_>>>()?;
                    entries.push((v.name.clone(), payload));
                }
                Some(entries)
            } else {
                None
            };
            Some(t::place::SubjectInput {
                derived_model: sigs
                    .model_trait
                    .filter(|_| {
                        (enumeration || constructs)
                            && producer_sig.generics.first().is_some_and(|g| {
                                g.requires_derived_model(
                                    &crate::items::Reader::new(resolved),
                                    producer_sig.file,
                                )
                            })
                    })
                    .map(|id| e.path(item_path(resolved, sigs, id))),
                openable,
                projections,
                variants,
                fields: if constructs {
                    Some(
                        adt.fields
                            .iter()
                            .map(|field| {
                                if field.logical
                                    || resolved.listed_in_spec(subject, &field.name) == Some(false)
                                {
                                    return unsupported(block, "a hidden initializer field");
                                }
                                Ok((field.name.clone(), e.ty(block, field.ty)?))
                            })
                            .collect::<R<Vec<_>>>()?,
                    )
                } else {
                    None
                },
                ty: e.ty(block, ty)?,
                evidence,
            })
        };
        Some((site, output, fields, input))
    } else {
        None
    };
    if !f.logic {
        e.drops(decl, f)?;
    }
    e.type_impls(decl)?;
    kind.locals = std::mem::take(&mut e.locals);
    let kind = if f.logic {
        t::DeclKind::LogicFn(kind)
    } else {
        t::DeclKind::Fn(kind)
    };
    let signature = e.finish(path, f.file, f.node, kind);
    if let Some((site, output, fields, input)) = selected {
        let macro_code::EvaluatedBody::Expression(place) = &output.body else {
            return unsupported(decl, "expected a method expression");
        };
        let placed = place(
            signature,
            f.receiver.is_some(),
            input.as_ref(),
            &fields,
            t::NodeId(site),
        )
        .map_err(|why| Unsupported {
            node: why.node.0,
            what: why.what,
            problem: Some(SourceProblem::MacroExpansion),
        })?;
        return Ok((placed, end));
    }
    Ok((signature, end))
}

fn structural_comparison(resolved: &Resolved, f: &FnSig) -> bool {
    let file = resolved.world.file(f.file);
    f.logic
        && file
            .expansion
            .as_ref()
            .is_some_and(|e| file.parsed.tree.node(f.node).span().start >= e.written)
}

/// The name of the type parameter `generics[i]` in the typed tree, which
/// knows a parameter by its name alone: a method's may shadow its
/// implementation's or its trait's, and is then numbered after it.
fn param_name(generics: &[crate::items::Generic], i: usize) -> String {
    let name = &generics[i].name;
    let shadowed = (generics[..i].iter())
        .filter(|g| g.kind != GenericKind::Logical && g.name == *name)
        .count();
    match shadowed {
        0 => name.clone(),
        n => format!("{name}'{n}"),
    }
}

/// The typed tree of a trait declaration. Its type parameters are the
/// trait's own, without `Self`; a bound on `Self` is a supertrait.
pub fn emit_trait(resolved: &Resolved, sigs: &Sigs, id: ItemId) -> R<t::TypedDecl> {
    let tr = &sigs.traits[&id];
    let decl = resolved.world.file(tr.file).parsed.tree.node(tr.node);
    let empty = Body::default();
    let mut scope = vec![crate::items::Generic {
        decl: u32::MAX,
        name: "Self".into(),
        kind: GenericKind::Type,
        opaque_index: None,
        maybe_linear: true,
        maybe_local: tr.local,
        copy: false,
        logical: false,
        literal: false,
        bound_nodes: Vec::new(),
        default: None,
        in_contract: false,
        closed: false,
        counts: false,
    }];
    scope.extend(tr.generics.iter().cloned());
    let mut e = Emit::new(resolved, sigs, &empty, &scope, tr.file);
    e.equalities = &tr.equalities;
    let path = e.path(item_path(resolved, sigs, id));
    // its opaque indices: locals, which its bounds name
    let indices = e.opaque_indices(decl, &tr.generics)?;
    let mut supertraits = Vec::new();
    let mut own = Vec::new();
    for b in &tr.bounds {
        match e.view.kind(b.receiver) {
            Kind::Param(0) => supertraits.push(e.trait_ref(decl, b)?),
            _ => own.push(b.clone()),
        }
    }
    let (mut type_params, wheres) = e.type_params(decl, &scope, &own, None, false)?;
    type_params.remove(0);
    let mut assoc_decls = Vec::new();
    for a in &tr.associated {
        if a.logical && a.indexed {
            return unsupported(decl, "a logical associated type");
        }
        // a plain one is its name alone
        if a.indices.is_empty()
            && !a.copy
            && a.discard
            && a.send
            && !a.logical
            && a.bounds.is_empty()
        {
            continue;
        }
        let member = e.node(a.node);
        let mut indices = Vec::new();
        for index in &a.indices {
            indices.push((index.name.clone(), e.ty(member, index.ty)?));
        }
        let mut bounds = Vec::new();
        for b in &a.bounds {
            bounds.push(e.trait_ref(member, b)?);
        }
        assoc_decls.push(t::AssocDecl {
            name: a.name.clone(),
            indices,
            copy: a.copy,
            maybe_linear: !a.discard,
            maybe_local: !a.send,
            logical: a.logical,
            bounds,
        });
    }
    let assocs = tr.associated.iter().map(|a| a.name.clone()).collect();
    let mut members = Vec::new();
    for &m in &tr.methods {
        let method = &sigs.fns[m.0 as usize];
        if constrains_receiver(sigs, method)
            && resolved
                .world
                .file(method.file)
                .parsed
                .tree
                .node(method.node)
                .child(K::Block)
                .is_none()
        {
            return unsupported(decl, "a required member with method-only receiver bounds");
        }
        if needs_unrecorded_class(resolved, sigs, method, None) {
            let node = resolved
                .world
                .file(method.file)
                .parsed
                .tree
                .node(method.node);
            return unsupported(
                node,
                "a type that needs a `where` condition of a trait's member without a default",
            );
        }
        if static_accessor(sigs, method) {
            continue;
        }
        let name = sigs.fns[m.0 as usize].name.clone();
        members.push((name, e.path(fn_path(resolved, sigs, m))));
    }
    let locals = std::mem::take(&mut e.locals);
    let kind = t::DeclKind::Trait(t::TraitDecl {
        logical: crate::items::trait_logical(
            &crate::items::Reader::new(resolved),
            id,
            &mut Vec::new(),
        ),
        type_params,
        maybe_local: tr.local,
        indices,
        locals,
        wheres,
        supertraits,
        assocs,
        members,
        assoc_decls,
    });
    Ok(e.finish(path, tr.file, tr.node, kind))
}

/// The typed tree of an `impl` block: inherent or of a trait.
///
/// `header` holds what checking found in the logical code of its header,
/// and `associated`, for each associated type of the implementation, what
/// it found in the logical code of its value.
pub fn emit_impl(
    resolved: &Resolved,
    sigs: &Sigs,
    header: Option<&Body>,
    associated: &[Option<Body>],
    id: crate::items::ImplId,
) -> R<t::TypedDecl> {
    let imp = &sigs.impls[id.0 as usize];
    let decl = resolved.world.file(imp.file).parsed.tree.node(imp.node);
    // what meets each `where` bound of the implemented trait, its types
    // read through the view
    let mut header = header.cloned().unwrap_or_default();
    let mut store = crate::ty::Types::with_local(&sigs.interner, std::mem::take(&mut header.local));
    let evidence = crate::founded::where_evidence(sigs, &mut store, id);
    let supers = crate::founded::super_evidence(sigs, &mut store, id);
    let arguments = crate::founded::argument_evidence(sigs, &mut store, id);
    let mut assoc_met = crate::founded::assoc_evidence(sigs, &mut store, id);
    let mut member_met = Vec::new();
    if let Some((Def::Item(interface), _)) = &imp.interface
        && let Some(tr) = sigs.traits.get(interface)
    {
        for m in &tr.methods {
            let member = &sigs.fns[m.0 as usize];
            if imp
                .methods
                .iter()
                .any(|g| sigs.fns[g.0 as usize].name == member.name)
            {
                let met = crate::founded::member_evidence(sigs, &mut store, id, member);
                if !met.is_empty() {
                    member_met.push((member.name.clone(), met));
                }
            }
        }
    }
    let empty = Body {
        local: store.into_local(),
        ..header
    };
    let extra = Extra::default();
    let mut e = Emit::new(resolved, sigs, &empty, &imp.generics, imp.file);
    e.extra = Some(&extra);
    e.guest_header = crate::templates::guest_header(resolved, imp.file, imp.node);
    e.owner = Some(id);
    e.equalities = &imp.equalities;
    e.assumed = &imp.bounds;
    let path = e.path(impl_path(resolved, sigs, id));
    // its logical parameters: locals, which its types name
    let indices = e.logical_indices(decl, &imp.generics, &imp.logical_tys)?;
    let (mut type_params, mut wheres) =
        e.type_params(decl, &imp.generics, &imp.bounds, Some(imp.self_ty), true)?;
    let projections = crate::items::impl_projected(sigs, imp);
    let aliases = e.hide_projections(decl, &projections, &[], &mut type_params, &mut wheres)?;
    // A direct method call can bypass a dictionary. Bounds and supertraits
    // still need the implementation itself, including for a derived trait.
    let r#trait = match &imp.interface {
        None => None,
        Some((Def::Item(interface), _)) => {
            let Some(arguments) = imp.interface_args.clone() else {
                return unsupported(decl, "an implementation of a trait with logical arguments");
            };
            if let Some(lang) = resolved.world.model_relation(*interface) {
                e.lang_path(lang);
            }
            Some(e.trait_ref_at(
                decl,
                &crate::items::TraitApplication {
                    interface: *interface,
                    receiver: imp.self_ty,
                    arguments,
                },
                &imp.interface_indices,
            )?)
        }
        Some(_) => {
            return unsupported(
                decl,
                "an implementation of a trait the compiler does not know",
            );
        }
    };
    let self_ty = match e.impl_self_ty(decl, imp.self_ty)? {
        Some(indexed) => indexed,
        // as written, so that a logical argument written as a term is read
        // from the header (`for Grant<T, a, {full()}>`)
        None => match decl.children().filter(|c| c.kind().is_type_node()).last() {
            Some(written) => e.written_ty(written, imp.self_ty)?,
            None => e.ty(decl, imp.self_ty)?,
        },
    };
    // Byte witnesses supply the receiver’s size and count predicate.
    // Mirror the specialization of a direct query in unsized_measure.
    let byte_tail = if let Some((Def::Item(interface), _)) = &imp.interface
        && (resolved.world.is_lang(*interface, "bytes.from")
            || resolved.world.is_lang(*interface, "bytes.into"))
        && let Kind::Adt(id, _) = sigs.interner.global_kind(imp.self_ty)
        && crate::unsized_kind(sigs, sigs.interner.global_kind(imp.self_ty))
        && let t::Ty::Adt { args, .. } = e.tys[self_ty.0 as usize].clone()
    {
        let field = sigs.adts[&id].fields.last().expect("unsized tail");
        Some(e.ty_with(decl, field.ty, &args)?)
    } else {
        None
    };
    let mut assoc_tys = Vec::new();
    for (name, value) in &imp.inherited {
        assoc_tys.push((name.clone(), e.ty(decl, *value)?));
    }
    let mut assoc_values = Vec::new();
    for (k, a) in imp.associated.iter().enumerate() {
        let Some(value) = a.value else {
            return unsupported(decl, "an associated type with no definition");
        };
        if a.logical && a.indexed {
            return unsupported(decl, "a logical associated type");
        }
        let member = e.node(a.node);
        if !a.indexed && !e.has_proof_part(value) {
            assoc_tys.push((a.name.clone(), e.ty(decl, value)?));
            continue;
        }
        // its indices are the locals of its value, which may name them, as
        // are the named components of a tuple type with proofs
        let Some(written) = member
            .children()
            .find(|c| crate::items::is_type_node(c.kind()))
        else {
            return unsupported(member, "an associated type with no definition");
        };
        let body = associated.get(k).and_then(|b| b.as_ref()).unwrap_or(&empty);
        let outer = std::mem::replace(&mut e.body, body);
        // the value may name the implementation's own indices beside its own
        let outer_locals = e.locals.clone();
        let outer_index = e.local_index.clone();
        let mut indices = Vec::new();
        let mut emitted = Ok(());
        for index in &a.indices {
            match e.ty(member, index.ty) {
                Ok(ty) => {
                    let token = e.node(index.decl);
                    indices.push(e.declare(token, &index.name, ty, false));
                }
                Err(err) => {
                    emitted = Err(err);
                    break;
                }
            }
        }
        let found = assoc_met.iter().position(|(name, _)| *name == a.name);
        let found = found.map(|i| assoc_met.remove(i).1).unwrap_or_default();
        let value = emitted.and_then(|()| {
            let value = e.written_ty(written, value)?;
            Ok((value, e.trait_mets(member, &found)?))
        });
        e.body = outer;
        let locals = std::mem::replace(&mut e.locals, outer_locals);
        e.local_index = outer_index;
        let (value, met) = value?;
        assoc_values.push(t::AssocValue {
            name: a.name.clone(),
            indices,
            locals,
            value,
            met,
        });
    }
    let mut members = Vec::new();
    for &m in &imp.methods {
        let name = sigs.fns[m.0 as usize].name.clone();
        if let Some((Def::Item(id), _)) = &imp.interface
            && let Some(tr) = sigs.traits.get(id)
            && tr.methods.iter().any(|id| {
                let f = &sigs.fns[id.0 as usize];
                f.name == name && static_accessor(sigs, f)
            })
        {
            return unsupported(decl, "an override of a constrained default accessor");
        }
        members.push((name, e.path(fn_path(resolved, sigs, m))));
    }
    let mut where_impls = Vec::new();
    for found in &evidence {
        let Some(found) = found else {
            return unsupported(
                decl,
                "an implementation whose trait's `where` bounds are not met",
            );
        };
        where_impls.push(e.impl_ref(decl, found)?);
    }
    let mut super_impls = Vec::new();
    let mut super_types = Vec::new();
    for s in &supers {
        let Some(found) = &s.evidence else {
            return unsupported(
                decl,
                "an implementation whose trait's supertraits are not met",
            );
        };
        let at = e.path(item_path(resolved, sigs, s.interface));
        super_impls.push((at, e.impl_ref(decl, found)?));
        for (n, t) in &s.types {
            super_types.push((at, n.clone(), e.ty(decl, *t)?));
        }
    }
    let argument_impls = arguments
        .iter()
        .map(|met| e.trait_mets(decl, met))
        .collect::<R<Vec<_>>>()?;
    let mut assoc_impls = Vec::new();
    for (name, met) in &assoc_met {
        assoc_impls.push((name.clone(), e.trait_mets(decl, met)?));
    }
    let mut member_impls = Vec::new();
    for (name, met) in &member_met {
        let refs = met
            .iter()
            .map(|(n, found)| Ok((*n, e.impl_ref(decl, found)?)))
            .collect::<R<Vec<_>>>()?;
        member_impls.push((name.clone(), refs));
    }
    e.type_impls(decl)?;
    let locals = std::mem::take(&mut e.locals);
    let kind = t::DeclKind::Impl(t::ImplDecl {
        byte_tail,
        type_params,
        indices,
        locals,
        wheres,
        where_impls,
        super_impls,
        super_types,
        argument_impls,
        assoc_impls,
        member_impls,
        r#trait,
        self_ty,
        assoc_tys,
        members,
        assoc_values,
    });
    for (id, name) in aliases {
        e.tys[id.0 as usize] = t::Ty::Param(name);
    }
    Ok(e.finish(path, imp.file, imp.node, kind))
}

/// The types found while a declaration is emitted, each addition holding
/// those before it: what the view read stays readable.
#[derive(Default)]
struct Extra(std::cell::OnceCell<Box<(crate::ty::Interner, Extra)>>);

type OpaquePaths = Vec<Vec<String>>;

struct Emit<'a> {
    /// Callback records and trait witnesses have no executable body here.
    /// Their types still use the same representation as the guest method.
    guest_header: bool,
    opaque_moves: std::collections::BTreeSet<(u32, u32)>,
    form: Option<macro_code::Form<'a>>,
    /// During proof type emission, do not unfold an existential witness.
    public: Option<Vec<(Ty, String)>>,
    witness_names: FastMap<Ty, String>,
    public_proofs: BTreeMap<t::NodeId, t::TermId>,
    owner: Option<crate::items::ImplId>,
    projected_field: Option<crate::items::generated::FieldPlan<'a>>,
    placement: Option<Placement<'a>>,
    projecting: Vec<Ty>,
    /// Where the types found while emitting are kept.
    extra: Option<&'a Extra>,
    /// [`Emit::closed_projection`] of each projection asked for.
    closed: FastMap<Ty, Option<Ty>>,
    resolved: &'a Resolved,
    sigs: &'a Sigs,
    body: &'a Body,
    /// the generic parameters in scope
    generics: &'a [crate::items::Generic],
    /// the declarations of the function's parameters, for the
    /// `ValueParam` indices of its signature (`types.param.index`)
    value_params: Vec<u32>,
    /// the declarations of a struct's fields, for the `FieldParam`
    /// indices of its field types
    field_params: Vec<u32>,
    /// The tuple types being lowered, innermost last, each with the
    /// declarations of its components (`u32::MAX` for one without a name,
    /// or one whose name is not known here), for the `Component` indices
    /// of later components; a function's named results are one
    /// (`types.tuple.dependent`)
    components: Vec<Vec<u32>>,
    /// Where an expression's type is being lowered whose proof parts
    /// take their proposition from where the value stands
    /// ([`Self::expected_parts_ty`]).
    proofs_at: Option<Node<'a>>,
    /// The name of each type parameter a trait value pattern opens, the
    /// parameters after `generics`, in order (`gen.any.destructure`): its
    /// name in the pattern, with `$k` added when an earlier parameter has
    /// that name.
    opened: Vec<String>,
    file: FileId,
    text: &'a proverb_syntax::SourceText,
    view: View<'a>,
    paths: Vec<Name>,
    path_index: FastMap<Name, u32>,
    /// The language items among `paths` (`TypedDecl.langs`).
    langs: Vec<(t::PathId, String)>,
    opened_bodies: Vec<t::PathId>,
    sized: Vec<t::PathId>,
    /// What finds the proof at each node, where it is not `check`
    /// (`TypedDecl.strategies`).
    strategies: BTreeMap<t::NodeId, t::Strategy>,
    tys: Vec<t::Ty>,
    ty_index: FastMap<t::Ty, u32>,
    terms: Vec<t::Expr>,
    locals: Vec<t::LocalDecl>,
    /// What each block or form with branches that no other one has passed
    /// on hands on, by the form's node (`fn.contract.tail`).
    passing: BTreeMap<u32, Vec<Passing>>,
    /// Those whose locals are declared.
    passed_on: Vec<t::PassedOn>,
    /// The bindings of each run-time `matches!` whose guard is being stated,
    /// with the logical ones that its proposition has in their place.
    stated_bindings: Vec<(t::LocalId, t::LocalId)>,
    /// by the token that declares the local
    local_index: FastMap<u32, t::LocalId>,
    /// The checked field loop is placed beside its subject. Its source
    /// locations and name resolution stay in the template's file.
    initializer_site: Option<FileId>,
    /// The key local of each `using` scope, by the node the typer names
    /// the scope by (`Kind::ScopedIndex`): the block's, or a head's in a
    /// tuple of heads.
    scope_keys: FastMap<u32, t::LocalId>,
    /// whether a pattern emitted since this was last cleared binds a part
    /// that is not `Copy` by value: one that moves out of what it matches
    moves: bool,
    /// inside logical code: expressions are terms and propositions
    logic: bool,
    /// Set by a checked final-place read during the current contract entry.
    mentions_final: bool,
    /// The call of `f(..) # (..)` being emitted, with what is written for
    /// each entry of its `needs`.
    givens: Option<(u32, Vec<Option<Node<'a>>>)>,
    /// The step of a chain that is being written, by the chain's node and
    /// the step's place in it, where that is not its last.
    earlier_step: Option<(u32, usize)>,
    /// The `# (..)` names of a `let` around a loop, by the loop's node
    /// (`ops.loop.gives`).
    loop_binds: Option<(u32, Node<'a>)>,
    /// The names that a `let` gives what a call through a pointer gives,
    /// and the call's node.
    pointer_binds: Option<(u32, Node<'a>)>,
    /// Only written contracts can carry facts out of a loop (RFC 0040).
    loop_gives_nodes: Vec<Option<Node<'a>>>,
    /// The labels of the try blocks around, innermost last: where a `?`
    /// that fails goes (`ops.try.control`).
    try_labels: Vec<String>,
    /// The proofs the `let` being built names of a `?` (`ops.try.fact`),
    /// bound after it.
    continued: Vec<t::Stmt>,
    /// the tail `v # (p)` of the `else` block being emitted, with the
    /// loop's `gives`, and the entries it passes once emitted
    exit_tail: Option<(u32, Option<Node<'a>>)>,
    /// In an accessor's body, the expressions whose place it yields: each
    /// is emitted as the place, not read (`fn.accessor`).
    yields: HashSet<u32>,
    exit_entries: Vec<t::Entry>,
    /// A run-time function's declaration, whose results `v # (p)` pass
    /// its `gives` (`fn.contract.return`).
    returning: Option<Node<'a>>,
    /// the type of each entry of its `gives`
    given_tys: Vec<t::TyId>,
    /// Each `v # (p)` of the body that returns from the function.
    return_tails: Vec<u32>,
    /// Each last expression of a branch that returns by itself.
    returns: Vec<u32>,
    /// the bindings `Tr<N = U>` of the declaration's bounds
    equalities: &'a [crate::items::Equality],
    /// the declaration's bounds, under which what meets a bounded type
    /// instance's bounds is found
    assumed: &'a [crate::items::TraitApplication],
    /// The instances of bounded structs and enums emitted since the last
    /// [`Self::type_impls`], each with its declaration and its arguments:
    /// that finds what meets their bounds.
    bounded: Vec<(t::TyId, ItemId, Vec<Ty>)>,
    /// The projections emitted since then whose receiver is not a type
    /// parameter, each with its trait and its receiver and arguments: it
    /// finds what meets the trait, by which Core normalizes them.
    projected: Vec<(t::TyId, ItemId, Vec<Ty>)>,
    type_impls: Vec<(t::TyId, Vec<t::ImplRef>)>,
    /// The types emitted whose values may end by a `drop` that borrows or
    /// gives something ([`Self::drops`]).
    droppable: Vec<(t::TyId, Ty)>,
    drops: Vec<t::DropOf>,
    /// Those whose `drop` does not hold of them.
    undropped: Vec<t::TyId>,
    projected_copy: &'a [Ty],
    /// The projections a function's hidden type parameters `$whereN` stand
    /// for, each with its parameter's name: [`Self::finish`] writes the
    /// parameter in the projection's place.
    hidden: Vec<(t::TyId, String)>,
}

fn mode(m: Mode) -> t::Mode {
    match m {
        Mode::Val => t::Mode::Val,
        Mode::Shr => t::Mode::Shr,
        Mode::Mut => t::Mode::Mut,
    }
}

fn int_ty(i: crate::ty::IntTy) -> t::IntTy {
    use crate::ty::IntTy as I;
    match i {
        I::I8 => t::IntTy::I8,
        I::I16 => t::IntTy::I16,
        I::I32 => t::IntTy::I32,
        I::I64 => t::IntTy::I64,
        I::I128 => t::IntTy::I128,
        I::Isize => t::IntTy::Isize,
        I::U8 => t::IntTy::U8,
        I::U16 => t::IntTy::U16,
        I::U32 => t::IntTy::U32,
        I::U64 => t::IntTy::U64,
        I::U128 => t::IntTy::U128,
        I::Usize => t::IntTy::Usize,
    }
}

/// The primitive operation a binary operator on primitive operands is
/// (`ops.split`).
fn prim_op(op: &str) -> Option<t::PrimOp> {
    use t::PrimOp as P;
    Some(match op {
        "+" => P::Add,
        "-" => P::Sub,
        "*" => P::Mul,
        "/" => P::Div,
        "%" => P::Rem,
        "&" => P::BitAnd,
        "|" => P::BitOr,
        "^" => P::BitXor,
        "<<" => P::Shl,
        ">>" => P::Shr,
        "==" => P::Eq,
        "!=" => P::Ne,
        "<" => P::Lt,
        "<=" => P::Le,
        ">" => P::Gt,
        ">=" => P::Ge,
        _ => return None,
    })
}

fn compound_operator(op: &str) -> Option<&'static str> {
    Some(match op {
        "+=" => "+",
        "-=" => "-",
        "*=" => "*",
        "/=" => "/",
        "%=" => "%",
        "&=" => "&",
        "|=" => "|",
        "^=" => "^",
        "<<=" => "<<",
        ">>=" => ">>",
        _ => return None,
    })
}

impl<'a> Emit<'a> {
    fn new(
        resolved: &'a Resolved,
        sigs: &'a Sigs,
        body: &'a Body,
        generics: &'a [crate::items::Generic],
        file: FileId,
    ) -> Self {
        let mut opened: Vec<String> = Vec::with_capacity(body.opened.len());
        // Match compilation opens the scrutinee once. Alpha-rename
        // binders of the same column before emitting locals and evidence.
        // Source checking still uses distinct parameters for each arm.
        let mut columns = FastMap::<_, String>::default();
        for o in &body.opened {
            let column = resolved
                .world
                .file(file)
                .parsed
                .tree
                .node(o.pattern)
                .parent()
                .filter(|arm| arm.kind() == K::MatchArm)
                .and_then(|arm| arm.parent())
                .map(|m| (m.index(), o.binder));
            if let Some(name) = column.and_then(|key| columns.get(&key)) {
                opened.push(name.clone());
                continue;
            }
            let taken =
                |n: &str| generics.iter().any(|g| g.name == n) || opened.iter().any(|m| m == n);
            let mut name = o.name.clone();
            let mut k = 0;
            while taken(&name) {
                k += 1;
                name = format!("{}${k}", o.name);
            }
            if let Some(key) = column {
                columns.insert(key, name.clone());
            }
            opened.push(name);
        }
        Emit {
            owner: None,
            projected_field: None,
            placement: None,
            projecting: Vec::new(),
            extra: None,
            guest_header: false,
            form: None,
            opaque_moves: Default::default(),
            closed: FastMap::default(),
            resolved,
            sigs,
            body,
            public: None,
            witness_names: FastMap::default(),
            public_proofs: BTreeMap::new(),
            generics,
            value_params: Vec::new(),
            field_params: Vec::new(),
            components: Vec::new(),
            proofs_at: None,
            opened,
            file,
            text: &resolved.world.file(file).text,
            view: View {
                global: &sigs.interner,
                local: &body.local,
            },
            paths: Vec::new(),
            path_index: FastMap::default(),
            langs: Vec::new(),
            opened_bodies: Vec::new(),
            sized: Vec::new(),
            bounded: Vec::new(),
            strategies: BTreeMap::new(),
            tys: Vec::new(),
            ty_index: FastMap::default(),
            terms: Vec::new(),
            locals: Vec::new(),
            passing: BTreeMap::new(),
            passed_on: Vec::new(),
            stated_bindings: Vec::new(),
            local_index: FastMap::default(),
            initializer_site: None,
            scope_keys: FastMap::default(),
            moves: false,
            logic: false,
            mentions_final: false,
            givens: None,
            earlier_step: None,
            loop_binds: None,
            pointer_binds: None,
            loop_gives_nodes: Vec::new(),
            try_labels: Vec::new(),
            continued: Vec::new(),
            exit_tail: None,
            yields: HashSet::default(),
            exit_entries: Vec::new(),
            given_tys: Vec::new(),
            returning: None,
            return_tails: Vec::new(),
            returns: Vec::new(),
            equalities: &[],
            assumed: &[],
            projected: Vec::new(),
            type_impls: Vec::new(),
            droppable: Vec::new(),
            drops: Vec::new(),
            undropped: Vec::new(),
            projected_copy: &[],
            hidden: Vec::new(),
        }
    }

    fn finish(
        mut self,
        path: t::PathId,
        file: FileId,
        node: u32,
        kind: t::DeclKind,
    ) -> t::TypedDecl {
        // Every type is interned by now, those evidence names among them,
        // so the signature, the body and the evidence use the same TyId.
        for (id, name) in std::mem::take(&mut self.hidden) {
            self.tys[id.0 as usize] = t::Ty::Param(name);
        }
        let decl = self.resolved.world.file(file).parsed.tree.node(node);
        let lang = self.lang_item(decl);
        t::TypedDecl {
            lang,
            langs: self.langs,
            opened_bodies: self.opened_bodies,
            sized: self.sized,
            strategies: self.strategies.into_iter().collect(),
            path,
            paths: self.paths,
            file: file.0,
            module: {
                let world = &self.resolved.world;
                let site = self.initializer_site.unwrap_or(file);
                world.module(world.file(site).module).path.join("::")
            },
            node: t::NodeId(node),
            tys: self.tys,
            terms: self.terms,
            kind,
            type_impls: self.type_impls,
            drops: self.drops,
            undropped: self.undropped,
        }
    }

    /// Read the types of `local`, which are the view's own and more.
    fn read_more(&mut self, at: Node<'_>, local: crate::ty::Interner) -> R<()> {
        let Some(extra) = self.extra else {
            return unsupported(at, "a type found outside a declaration");
        };
        let next = extra.0.get_or_init(|| Box::new((local, Extra::default())));
        self.view.local = &next.0;
        self.extra = Some(&next.1);
        Ok(())
    }

    /// Whether `ty` is a hidden type or a projection from one, at any depth.
    fn projects_hidden(&self, mut ty: Ty) -> bool {
        loop {
            match self.view.kind(ty) {
                Kind::Opaque(..) => return true,
                Kind::Param(i) => return self.body.let_hidden.iter().any(|p| p.0 == i),
                Kind::Associated(_, _, l, _) => match self.view.list(l).first() {
                    Some(&base) => ty = base,
                    None => return false,
                },
                _ => return false,
            }
        }
    }

    /// The type `ty` with the witness in place of the hidden type that it is,
    /// or that it projects from at any depth, as `<<S as Out>::X as Two>::Y`
    /// does. `None` for any other type.
    fn at_witness(&self, store: &mut crate::ty::Types<'_>, ty: Ty) -> Option<Ty> {
        use crate::ty::Store;
        match self.view.kind(ty) {
            Kind::Opaque(f, k, l) => {
                let hidden = self.sigs.hidden_type(f, k)?;
                Some(store.subst(hidden, self.view.list(l)))
            }
            Kind::Param(i) => {
                let found = self.body.let_hidden.iter().find(|p| p.0 == i)?;
                Some(found.1)
            }
            Kind::Associated(item, member, l, own) => {
                // Only normalize runtime storage. Logical types and
                // permission projections must retain their public
                // bounds even when the witness uses the unit type.
                let tr = self.sigs.traits.get(&item)?;
                let a = tr.associated.iter().find(|a| a.token == member)?;
                if a.logical
                    || crate::queries::fungible_projection(
                        &crate::items::Reader::new(self.resolved),
                        self.sigs,
                        item,
                        a,
                    )
                {
                    return None;
                }
                let mut parts = self.view.list(l).to_vec();
                let base = parts.first_mut()?;
                *base = self.at_witness(store, *base)?;
                let list = store.mk_list(&parts);
                Some(store.mk(Kind::Associated(item, member, list, own)))
            }
            _ => None,
        }
    }

    /// The type the projection `ty` is by the implementations it goes
    /// through, `u8` for `<Wrap<Bytes> as Source>::Item`, where that names
    /// no associated type: elaboration then sees the classes the type
    /// checker did. One that depends on a parameter is left to Core.
    fn closed_projection(&mut self, at: Node<'_>, ty: Ty) -> R<Option<Ty>> {
        if self.extra.is_none() {
            return Ok(None);
        }
        if let Some(known) = self.closed.get(&ty) {
            return Ok(*known);
        }
        let mut store = crate::ty::Types::resume(&self.sigs.interner, self.view.local.clone());
        let found = crate::founded::closed_projection(self.sigs, &mut store, self.owner, ty);
        if found.is_some() {
            self.read_more(at, store.into_local())?;
        }
        self.closed.insert(ty, found);
        Ok(found)
    }

    /// Select the byte writers of a fixed union in the scope of its
    /// declaration. A missing implementation is ordinary here. A payload
    /// can have just a few readable fields or a pointer word.
    fn byte_writers(
        &mut self,
        at: Node<'_>,
        payloads: &[Ty],
        fields: &mut Vec<(t::TyId, Vec<t::FieldDecl>)>,
    ) -> R<Vec<t::Callee>> {
        let Some(item) = self.resolved.world.lang_item("bytes.into") else {
            return Ok(vec![]);
        };
        let Some(fid) = self
            .sigs
            .traits
            .get(&item)
            .and_then(|tr| {
                tr.methods
                    .iter()
                    .find(|f| self.sigs.fns[f.0 as usize].name == "bytes")
            })
            .copied()
        else {
            return Ok(vec![]);
        };
        let mut store = crate::ty::Types::resume(&self.sigs.interner, self.view.local.clone());
        let mut writers = vec![];
        use crate::ty::Store;
        let mut records = vec![];
        let mut seen = HashSet::new();
        let mut pending = payloads.to_vec();
        while let Some(ty) = pending.pop() {
            if !seen.insert(ty) {
                continue;
            }
            if let Some(evidence) = crate::founded::projection_evidence(
                self.sigs,
                &mut store,
                self.owner,
                self.assumed,
                item,
                &[ty],
            ) {
                writers.push((ty, evidence));
                continue;
            }
            match store.kind(ty) {
                Kind::Array(elem, _) => pending.push(elem),
                Kind::Adt(item, args) => {
                    let Some(adt) = self.sigs.adts.get(&item) else {
                        continue;
                    };
                    if adt.fixed_repr.is_none() {
                        continue;
                    }
                    let args = store.list(args).to_vec();
                    let mut data = Vec::new();
                    match adt.kind {
                        crate::items::AdtKind::Enum => continue,
                        crate::items::AdtKind::Union => {
                            for variant in &adt.variants {
                                let [field] = variant.payload.as_slice() else {
                                    continue;
                                };
                                let member = store.subst(*field, &args);
                                pending.push(member);
                                data.push((&variant.name, member, true));
                            }
                        }
                        crate::items::AdtKind::Struct => {
                            if !adt.fields.iter().all(|f| {
                                self.resolved
                                    .world
                                    .visibility_permits(f.vis, adt.file, self.file)
                            }) {
                                continue;
                            }
                            for field in adt.fields.iter().filter(|f| !f.logical) {
                                let member = store.subst(field.ty, &args);
                                pending.push(member);
                                data.push((
                                    &field.name,
                                    member,
                                    matches!(field.vis, proverb_resolve::Vis::Public),
                                ));
                            }
                        }
                    }
                    records.push((ty, data));
                }
                _ => {}
            }
        }
        self.read_more(at, store.into_local())?;
        for (ty, data) in records {
            let mut members = Vec::new();
            for (name, member, public) in data {
                members.push(t::FieldDecl {
                    name: name.clone(),
                    ty: self.ty(at, member)?,
                    public,
                });
            }
            fields.push((self.ty(at, ty)?, members));
        }
        let mut out = vec![];
        for (ty, evidence) in writers {
            out.push(t::Callee {
                item: self.path(fn_path(self.resolved, self.sigs, fid)),
                types: vec![self.ty(at, ty)?],
                logical: vec![],
                impls: vec![self.impl_ref(at, &evidence)?],
                outputs: vec![],
                agree: vec![],
            });
        }
        Ok(out)
    }

    /// What meets the bounds of each bounded struct or enum instance
    /// written since the last call, and the trait of each such projection
    /// (`TypedDecl.type_impls`, `core.check.evidence`): found under the
    /// declaration's bounds, in its types and the more the search makes,
    /// which the view then reads ([`Extra`]). An instance first written by
    /// that evidence itself has none recorded.
    fn type_impls(&mut self, at: Node<'_>) -> R<()> {
        if self.bounded.is_empty() && self.projected.is_empty() {
            return Ok(());
        }
        if self.extra.is_none() {
            return Ok(());
        }
        let bounded = std::mem::take(&mut self.bounded);
        let projected = std::mem::take(&mut self.projected);
        let mut store = crate::ty::Types::resume(&self.sigs.interner, self.view.local.clone());
        let assumed = self.opened_bounds(&mut store);
        let projections: Vec<_> = projected
            .iter()
            .map(|(_, item, parts)| {
                crate::founded::projection_evidence(
                    self.sigs, &mut store, self.owner, &assumed, *item, parts,
                )
            })
            .collect();
        let found: Vec<_> = bounded
            .iter()
            .map(|(_, item, args)| {
                crate::founded::instance_evidence(
                    self.sigs, &mut store, self.owner, &assumed, *item, args,
                )
            })
            .collect();
        self.read_more(at, store.into_local())?;
        for ((id, _, _), met) in bounded.iter().zip(found) {
            let id = *id;
            let mut refs = vec![];
            for m in &met {
                let Some(m) = m else {
                    return unsupported(at, "a bounded type whose bounds are not met");
                };
                refs.push(self.impl_ref(at, m)?);
            }
            self.type_impls.push((id, refs));
        }
        // a projection none meets keeps no evidence: Core leaves it abstract
        for ((id, _, _), met) in projected.iter().zip(projections) {
            if let Some(m) = met {
                let r = self.impl_ref(at, &m)?;
                self.type_impls.push((*id, vec![r]));
            }
        }
        self.bounded.clear();
        self.projected.clear();
        Ok(())
    }

    /// The struct `item` at each integer type that meets the bounds of a type
    /// parameter which is the type of a field, if a proof field may bound it
    /// (`core.check.spare`).
    fn at_integers(
        &mut self,
        at: Node<'_>,
        item: ItemId,
        adt: &crate::items::AdtSig,
    ) -> R<Vec<(usize, t::TyId)>> {
        let mut out = vec![];
        if !adt.fields.iter().any(|f| f.proof) || adt.generics.iter().any(|g| g.logical) {
            return Ok(out);
        }
        let mut params: Vec<u32> = vec![];
        for f in adt.fields.iter().filter(|f| !f.logical) {
            if let Kind::Param(j) = self.view.kind(f.ty)
                && !params.contains(&j)
            {
                params.push(j);
            }
        }
        for j in params {
            let mut store = crate::ty::Types::resume(&self.sigs.interner, self.view.local.clone());
            let own: Vec<Ty> = (0..adt.generics.len())
                .map(|i| store.mk(Kind::Param(i as u32)))
                .collect();
            let mut met = vec![];
            for int in crate::ty::IntTy::ALL {
                let mut args = own.clone();
                args[j as usize] = store.mk(Kind::Int(int));
                let found = crate::founded::instance_evidence(
                    self.sigs,
                    &mut store,
                    self.owner,
                    self.assumed,
                    item,
                    &args,
                );
                if found.iter().all(Option::is_some) {
                    let args = store.mk_list(&args);
                    met.push(store.mk(Kind::Adt(item, args)));
                }
            }
            self.read_more(at, store.into_local())?;
            for ty in met {
                out.push((j as usize, self.ty(at, ty)?));
            }
        }
        Ok(out)
    }

    fn opened_bounds(
        &self,
        store: &mut crate::ty::Types<'_>,
    ) -> std::borrow::Cow<'a, [crate::items::TraitApplication]> {
        // The declaration's bounds do not include fresh parameters from
        // Any patterns. Recreate each opening with its own parameter IDs.
        let mut assumed = std::borrow::Cow::Borrowed(self.assumed);
        for group in self.body.opened.chunk_by(|a, b| a.pattern == b.pattern) {
            let Kind::Any(binders, _) = store.kind(group[0].any) else {
                continue;
            };
            let witnesses: Vec<_> = group
                .iter()
                .map(|o| store.mk(Kind::Param(o.index)))
                .collect();
            for (o, &receiver) in group.iter().zip(&witnesses) {
                let hidden = store.list(binders)[o.binder as usize];
                let Kind::Hidden(entries, _) = store.kind(hidden) else {
                    continue;
                };
                for entry in store.list(entries).to_vec() {
                    let Kind::Trait(interface, args) = store.kind(entry) else {
                        continue;
                    };
                    let arguments = store
                        .list(args)
                        .to_vec()
                        .into_iter()
                        .map(|t| crate::items::instantiate(store, t, &witnesses, 0))
                        .collect();
                    assumed.to_mut().push(crate::items::TraitApplication {
                        interface,
                        receiver,
                        arguments,
                    });
                }
            }
        }
        assumed
    }

    /// The `drop` of each type whose values may end in the function by one
    /// that borrows or gives something (`TypedDecl.drops`). `f` is the
    /// function: a `drop` ends the parts of its own `self`.
    fn drops(&mut self, at: Node<'_>, f: &FnSig) -> R<()> {
        // the checker's types leave out what proofs say, so one of them may
        // have been written several times, each with its own propositions
        let written = std::mem::take(&mut self.droppable);
        let mut types: Vec<Ty> = written.iter().map(|w| w.1).collect();
        types.dedup();
        let own = f.owner.map(|id| &self.sigs.impls[id.0 as usize]);
        let dropped = own
            .and_then(|imp| imp.application())
            .filter(|app| Some(app.interface) == self.sigs.drop_trait);
        if types.is_empty() && dropped.is_none() {
            return Ok(());
        }
        let mut store = crate::ty::Types::resume(&self.sigs.interner, self.view.local.clone());
        if let Some(app) = dropped {
            types.extend(crate::dropping::parts(&mut store, self.sigs, app.receiver));
        }
        let assumed = self.opened_bounds(&mut store);
        let (found, undropped) = crate::founded::drops_called(
            self.sigs,
            &mut store,
            self.generics,
            &assumed,
            self.equalities,
            types,
        );
        if found.is_empty() && undropped.is_empty() {
            return Ok(());
        }
        self.read_more(at, store.into_local())?;
        for ty in undropped {
            let ids = self.written_as(at, &written, ty)?;
            self.undropped.extend(ids);
        }
        for crate::founded::DropFound { ty, by, lists } in found {
            let [needs, needs_mut, gives] = lists;
            for ty in self.written_as(at, &written, ty)? {
                let drop = t::DropOf {
                    ty,
                    by: self.impl_ref(at, &by)?,
                    needs: self.ty(at, needs)?,
                    needs_mut: self.ty(at, needs_mut)?,
                    gives: self.ty(at, gives)?,
                };
                self.drops.push(drop);
            }
        }
        Ok(())
    }

    /// Every way `ty` is written among `written`, or `ty` itself where it is
    /// only a part of a type there.
    fn written_as(&mut self, at: Node<'_>, written: &[(t::TyId, Ty)], ty: Ty) -> R<Vec<t::TyId>> {
        let ids: Vec<_> = written.iter().filter(|w| w.1 == ty).map(|w| w.0).collect();
        if ids.is_empty() {
            return Ok(vec![self.ty(at, ty)?]);
        }
        Ok(ids)
    }

    // ---- tables ------------------------------------------------------

    /// The path of std's language item `name`, recorded as that item
    /// (`TypedDecl.langs`).
    fn lang_path(&mut self, name: &str) -> t::PathId {
        let world = &self.resolved.world;
        let p = match world.lang_item(name) {
            Some(id) => item_path(self.resolved, self.sigs, id),
            None => format!("<language item {name}>"),
        };
        let path = self.path(p);
        if !self.langs.iter().any(|(q, _)| *q == path) {
            self.langs.push((path, name.to_string()));
        }
        path
    }

    fn path(&mut self, p: impl Into<Name>) -> t::PathId {
        t::PathId(intern_entry(
            &mut self.paths,
            &mut self.path_index,
            p.into(),
        ))
    }

    fn intern(&mut self, ty: t::Ty) -> t::TyId {
        t::TyId(intern_entry(&mut self.tys, &mut self.ty_index, ty))
    }

    fn ty(&mut self, at: Node<'_>, ty: Ty) -> R<t::TyId> {
        self.ty_in(at, ty, None)
    }

    /// A type of a declaration's signature, with its parameters replaced
    /// by `args`.
    fn ty_with(&mut self, at: Node<'_>, ty: Ty, args: &[t::TyId]) -> R<t::TyId> {
        self.ty_in(at, ty, Some(args))
    }

    fn ty_list_in(
        &mut self,
        at: Node<'_>,
        tys: &[Ty],
        args: Option<&[t::TyId]>,
    ) -> R<Vec<t::TyId>> {
        tys.iter().map(|ty| self.ty_in(at, *ty, args)).collect()
    }

    /// The type of an index typed by the opaque logical type `item`
    /// (`types.logical.opaque`): `Lifetime`, `AllocId`.
    fn opaque_ty(&mut self, at: Node<'_>, item: ItemId) -> R<t::TyId> {
        if self
            .sigs
            .adts
            .get(&item)
            .is_none_or(|a| !a.generics.is_empty())
        {
            return unsupported(at, "an opaque index type with parameters");
        }
        let path = self.path(item_path(self.resolved, self.sigs, item));
        Ok(self.intern(t::Ty::Adt {
            path,
            args: Vec::new(),
            indices: Vec::new(),
        }))
    }

    /// Whether checking found no term for the index `part`: nothing is
    /// known of it, or it was written where no checked type is kept.
    fn open_index(&self, part: Ty) -> bool {
        match self.view.kind(part) {
            Kind::Unknown | Kind::Var(_) => true,
            Kind::ArgTerm(n) => {
                let mut at = self.resolved.world.file(self.file).parsed.tree.node(n);
                while matches!(at.kind(), K::Block | K::ExprStmt)
                    && let [only] = at.children().filter(|c| !c.is_token()).collect::<Vec<_>>()[..]
                {
                    at = only;
                }
                !matches!(at.kind(), K::Block | K::ExprStmt)
                    && !self.body.exprs.contains_key(&at.index())
            }
            _ => false,
        }
    }

    /// The index term the typer's argument `part` of an opaque logical
    /// parameter stands for: a logical parameter in scope.
    /// The term at an opaque index parameter whose type is `opaque`: the
    /// written index, or a hole of that type when inference left the
    /// argument open (elaboration fills it from the selected impl).
    fn opaque_index_arg(&mut self, at: Node<'_>, part: Ty, opaque: ItemId) -> R<t::TermId> {
        if !self.open_index(part) {
            return self.index_arg(at, part);
        }
        let ty = self.opaque_ty(at, opaque)?;
        Ok(self.unwritten_index(at, ty, t::ExprKind::Hole))
    }

    fn index_arg(&mut self, at: Node<'_>, part: Ty) -> R<t::TermId> {
        let term = self.index_expr(at, part)?;
        let id = t::TermId(self.terms.len() as u32);
        self.terms.push(term);
        Ok(id)
    }

    /// The declaration of component `i` of the tuple type `depth` tuple
    /// types out, when it has one here.
    fn component(&self, depth: u32, i: u32) -> Option<u32> {
        let frame = self.components.len().checked_sub(1 + depth as usize)?;
        self.components[frame]
            .get(i as usize)
            .copied()
            .filter(|&d| d != u32::MAX)
    }

    fn index_expr(&mut self, at: Node<'_>, part: Ty) -> R<t::Expr> {
        // the key of a `using` scope (`ops.using.key`)
        if let Kind::ScopedIndex(id, item) = self.view.kind(part) {
            let local = self.scope_key(id, item)?;
            let ty = self.locals[local.0 as usize].ty;
            return Ok(t::Expr {
                node: t::NodeId(id),
                ty,
                role: t::Role::Term,
                kind: t::ExprKind::Local(local),
            });
        }
        if let Kind::KeyPart(key, i) = self.view.kind(part) {
            let base = self.index_expr(at, key)?;
            let t::Ty::Tuple(parts) = &self.tys[base.ty.0 as usize] else {
                return unsupported(at, "a part of a key that is not a tuple");
            };
            return Ok(t::Expr {
                node: base.node,
                ty: parts[i as usize],
                role: t::Role::Term,
                kind: t::ExprKind::Field {
                    base: Box::new(base),
                    field: i.to_string(),
                },
            });
        }
        // the key of a `using` block of a type that is not opaque
        if let Kind::ScopeKey(id) = self.view.kind(part) {
            let Some(&local) = self.scope_keys.get(&id) else {
                return unsupported(at, "a scope's key before its block");
            };
            let ty = self.locals[local.0 as usize].ty;
            return Ok(t::Expr {
                node: t::NodeId(id),
                ty,
                role: t::Role::Term,
                kind: t::ExprKind::Local(local),
            });
        }
        let decl = match self.view.kind(part) {
            Kind::Numeral(n) => {
                let ty = self.intern(t::Ty::Nat);
                return Ok(t::Expr {
                    node: t::NodeId(at.index()),
                    ty,
                    role: t::Role::Term,
                    kind: t::ExprKind::Lit(t::Lit::Int(n.to_string())),
                });
            }
            // a logical constant: a call of it (`const.logical`)
            Kind::Constant(id) => {
                let Some(&fid) = self.sigs.fn_of_item.get(&id) else {
                    return unsupported(
                        at,
                        "a constant that is not a logical constant as an index",
                    );
                };
                let ret = self.sigs.fns[fid.0 as usize].ret;
                let ty = self.ty(at, ret)?;
                let item = self.path(fn_path(self.resolved, self.sigs, fid));
                return Ok(t::Expr {
                    node: t::NodeId(at.index()),
                    ty,
                    role: t::Role::Term,
                    kind: t::ExprKind::Call {
                        callee: t::Callee {
                            agree: Vec::new(),
                            item,
                            outputs: Vec::new(),
                            types: Vec::new(),
                            logical: Vec::new(),
                            impls: Vec::new(),
                        },
                        args: Vec::new(),
                        needs: Vec::new(),
                    },
                });
            }
            Kind::Param(i) => {
                let decl = self
                    .generics
                    .get(i as usize)
                    .ok_or_else(|| Unsupported::new(at.index(), "a type parameter out of place"))?
                    .decl;
                // a const parameter as an index is its number
                if let Some(term) = self.const_term(at.index(), decl) {
                    return Ok(term);
                }
                decl
            }
            // a call's logical argument that is no name: its term, which
            // the call passes too
            Kind::ArgTerm(n) => {
                let node = self.resolved.world.file(self.file).parsed.tree.node(n);
                let was = std::mem::replace(&mut self.logic, true);
                let term = match node.kind() {
                    K::Block => self.index_term(node),
                    _ => self.term(node),
                };
                self.logic = was;
                return term;
            }
            // a logical local written as the index (`keep<k>(..)` with `k`
            // a `Lifetime` parameter of a logic fn)
            Kind::LocalIndex(decl, _) | Kind::LocalTerm(decl) => decl,
            // a field of a value beside the one used, in a body
            Kind::FieldOf(base, field, ty) => {
                let base = self.resolved.world.file(self.file).parsed.tree.node(base);
                return self.field_of(at, base, field, ty);
            }
            // a field before this one, in a struct's field type
            Kind::FieldParam(i) => *self
                .field_params
                .get(i as usize)
                .ok_or_else(|| Unsupported::new(at.index(), "a field index out of place"))?,
            // an earlier component of a tuple type around this one, a
            // function's named results included
            Kind::Component(d, i) => self.component(d, i).ok_or_else(|| {
                Unsupported::new(at.index(), "a tuple component index out of place")
            })?,
            // a parameter of the function, in its signature
            Kind::ValueParam(i) => *self
                .value_params
                .get(i as usize)
                .ok_or_else(|| Unsupported::new(at.index(), "a parameter index out of place"))?,
            _ => return unsupported(at, "an index that is not a parameter in scope"),
        };
        let local = match self.local_index.get(&decl) {
            Some(&local) => local,
            None => self.unnamed_part(at, decl)?,
        };
        let ty = self.locals[local.0 as usize].ty;
        Ok(t::Expr {
            node: t::NodeId(decl),
            ty,
            role: t::Role::Term,
            kind: t::ExprKind::Local(local),
        })
    }

    /// The local for a part of a tuple that `_` takes, which the type of a
    /// later part names (`types.tuple.dependent`).
    fn unnamed_part(&mut self, at: Node<'_>, decl: u32) -> R<t::LocalId> {
        let p = self.resolved.world.file(self.file).parsed.tree.node(decl);
        match self.body.pats.get(&decl) {
            Some(&ty) if p.kind() == K::WildPat => {
                let ty = self.ty(p, ty)?;
                Ok(self.declare(p, "_", ty, false))
            }
            _ => unsupported(at, "an index parameter out of place"),
        }
    }

    /// The part of a call's result that `part` names in the type of
    /// another part (`types.tuple.dependent`), which is not a term here.
    fn names_result(&self, part: Ty) -> Option<t::ExprKind> {
        match self.view.kind(part) {
            Kind::Component(depth, index) if self.component(depth, index).is_none() => {
                Some(t::ExprKind::Component { depth, index })
            }
            _ => None,
        }
    }

    /// The type of logical parameter `i` of `item`, read with the type's
    /// earlier arguments `full`.
    fn index_ty(&mut self, at: Node<'_>, item: ItemId, i: usize, full: &[t::TyId]) -> R<t::TyId> {
        let adt = self.sigs.adts.get(&item);
        let lty = adt.and_then(|a| a.logical_tys.get(i).copied().flatten());
        // an opaque index (`a: Loc`) has its type by its declaration
        let opaque = adt
            .and_then(|a| a.generics.get(i))
            .and_then(|g| g.opaque_index);
        match (lty, opaque) {
            (Some(lty), _) => self.ty_in(at, lty, Some(full)),
            (None, Some(opaque)) => self.opaque_ty(at, opaque),
            (None, None) => unsupported(at, "a result part of an index without a type"),
        }
    }

    /// The type of parameter `i` of the associated type `member` of trait
    /// `item` itself, for the trait at `args`, its `Self` first.
    fn member_index_ty(
        &mut self,
        at: Node<'_>,
        item: ItemId,
        member: u32,
        i: usize,
        args: &[t::TyId],
    ) -> R<t::TyId> {
        let ty = self
            .sigs
            .traits
            .get(&item)
            .and_then(|tr| tr.associated.iter().find(|a| a.token == member))
            .and_then(|a| a.indices.get(i))
            .map(|index| index.ty);
        match ty {
            Some(ty) => self.ty_in(at, ty, Some(args)),
            None => unsupported(at, "a result part of an index without a type"),
        }
    }

    /// The index term `kind`, of type `ty`, that nothing at `at` writes.
    fn unwritten_index(&mut self, at: Node<'_>, ty: t::TyId, kind: t::ExprKind) -> t::TermId {
        let id = t::TermId(self.terms.len() as u32);
        self.terms.push(t::Expr {
            node: t::NodeId(at.index()),
            ty,
            role: t::Role::Term,
            kind,
        });
        id
    }

    /// A const argument for an array length or a declared alignment.
    fn len_key(&self, n: Ty, args: Option<&[t::TyId]>) -> Option<t::LenKey> {
        match (self.view.kind(n), args) {
            (Kind::Numeral(n), _) => Some(t::LenKey::Lit(n)),
            (Kind::Param(i), Some(args)) => {
                args.get(i as usize)
                    .and_then(|id| match &self.tys[id.0 as usize] {
                        t::Ty::Const(n) => Some(n.clone()),
                        _ => None,
                    })
            }
            (Kind::Param(i), None) => self
                .generics
                .get(i as usize)
                .filter(|g| g.counts)
                .map(|_| t::LenKey::Param(param_name(self.generics, i as usize))),
            _ => None,
        }
    }

    fn length(&self, at: Node<'_>, n: Ty, args: Option<&[t::TyId]>) -> R<t::LenKey> {
        self.len_key(n, args)
            .ok_or_else(|| Unsupported::new(at.index(), "this array length"))
    }

    fn ty_in(&mut self, at: Node<'_>, ty: Ty, args: Option<&[t::TyId]>) -> R<t::TyId> {
        let guest = self.guest_header || matches!(self.form, Some(macro_code::Form::Run(_)));
        // A projection through a hidden receiver is itself abstract until
        // a public equality resolves it. Give each distinct projection its
        // own parameter before runtime normalization can expose its witness.
        if self.public.is_some()
            && args.is_none()
            && matches!(
                self.view.kind(ty),
                Kind::Opaque(..) | Kind::Param(_) | Kind::Associated(..)
            )
            && self.opaque_paths(ty, None, &mut vec![]).is_some()
            && let Some(parameters) = &mut self.public
        {
            let n = self.witness_names.len();
            let name = self
                .witness_names
                .entry(ty)
                .or_insert_with(|| format!("$some{n}"))
                .clone();
            if !parameters.iter().any(|(t, _)| *t == ty) {
                parameters.push((ty, name.clone()));
            }
            return Ok(self.intern(t::Ty::Param(name)));
        }
        let out = match self.view.kind(ty) {
            Kind::Int(i) => t::Ty::Int(int_ty(i)),
            Kind::Float(w) => t::Ty::Float { width: w as u32 },
            Kind::Bool => t::Ty::Bool,
            Kind::Char => t::Ty::Char,
            // String literals and an argument's spelling are immutable
            // in the private program. The guest cannot borrow a pointer.
            Kind::Str if guest => {
                let id = self
                    .resolved
                    .world
                    .lang_item("macros.name")
                    .ok_or_else(|| Unsupported::new(at.index(), "missing macro text"))?;
                let path = self.path(item_path(self.resolved, self.sigs, id));
                t::Ty::Adt {
                    path,
                    args: vec![],
                    indices: vec![],
                }
            }
            Kind::Str => t::Ty::Str,
            Kind::Never => t::Ty::Never,
            Kind::Nat => t::Ty::Nat,
            Kind::LogicInt => t::Ty::IntLogic,
            Kind::Prop => t::Ty::Prop,
            Kind::Numeral(n) => t::Ty::Const(t::LenKey::Lit(n)),
            Kind::Constant(_) | Kind::ValueParam(_) | Kind::FieldParam(_) | Kind::LocalTerm(_) => {
                return unsupported(at, "a logical value where a type is expected");
            }
            Kind::Component(..) | Kind::ArgTerm(_) | Kind::FieldOf(..) => {
                return unsupported(at, "a logical value where a type is expected");
            }
            Kind::Proof => match self.proofs_at {
                Some(n) => return Ok(self.proof_from_callee(n)),
                None => {
                    return unsupported(
                        at,
                        "a proof type whose proposition the compiler cannot type",
                    );
                }
            },
            Kind::Arrow(a, b) => t::Ty::Arrow {
                param: self.ty_in(at, a, args)?,
                ret: self.ty_in(at, b, args)?,
            },
            Kind::Lent(..) => {
                return unsupported(at, "a lent parameter outside a function pointer");
            }
            Kind::Entry(..) => {
                return unsupported(at, "an entry outside a function pointer");
            }
            // an opaque type is the type its function hides, at the
            // call's arguments: Core sees it (`gen.some.compile`)
            Kind::Opaque(f, k, l) => {
                let Some(hidden) = self.sigs.hidden_type(f, k) else {
                    return unsupported(at, "an opaque type whose hidden type is not known here");
                };
                let parts = self.view.list(l).to_vec();
                // Lifetime and other logical arguments are terms, not
                // type IDs. Substitute before splitting types and indices
                // just as for an ordinary application of the hidden ADT.
                if args.is_none()
                    && self.sigs.fns[f.0 as usize]
                        .generics
                        .iter()
                        .any(|g| g.kind == GenericKind::Logical)
                {
                    let mut store =
                        crate::ty::Types::resume(&self.sigs.interner, self.view.local.clone());
                    let instantiated = crate::ty::Store::subst(&mut store, hidden, &parts);
                    self.read_more(at, store.into_local())?;
                    return self.ty_in(at, instantiated, None);
                }
                let lowered = self.ty_list_in(at, &parts, args)?;
                return self.ty_in(at, hidden, Some(&lowered));
            }
            Kind::Some(..) => return unsupported(at, "a `Some` type out of place"),
            Kind::FnPtr(l, r, ext) => self.pointer_ty(at, (l, r, ext), args)?,
            Kind::Tuple(l) => {
                // its parts' `Component(0, _)` name its own components,
                // which have no declarations here
                let parts = self.view.list(l).to_vec();
                self.components.push(vec![u32::MAX; parts.len()]);
                let parts = self.ty_list_in(at, &parts, args);
                self.components.pop();
                t::Ty::Tuple(parts?)
            }
            Kind::Array(elem, n)
                if matches!(self.view.kind(n), Kind::Unknown)
                    && let Some(macro_code::Form::Quote(q)) = self.form
                    && let Some(site) = self.sigs.impl_quote(self.file, q.node)
                    && site.result_count.is_some()
                    && let crate::items::generated::MethodBody::Expression { result, .. } =
                        &site.body
                    && *result == ty =>
            {
                t::Ty::Array {
                    elem: self.ty_in(at, elem, args)?,
                    len: t::LenKey::Param(macro_code::RESULT_COUNT.into()),
                }
            }
            Kind::Array(elem, n) => t::Ty::Array {
                elem: self.ty_in(at, elem, args)?,
                len: self.length(at, n, args)?,
            },
            Kind::Slice(elem) => t::Ty::Slice(self.ty_in(at, elem, args)?),
            // Inside the evaluator the field pack is also the opaque
            // identity for this declaration's metadata.
            Kind::Adt(item, _)
                if guest
                    && (self.resolved.world.is_lang(item, "macros.struct")
                        || self.resolved.world.is_lang(item, "macros.enum")
                        || self.resolved.world.is_lang(item, "macros.decl")) =>
            {
                self.struct_view_type(at)?
            }
            // Sequences and variables have distinct source types.
            // Both are opaque handles in the private program.
            Kind::Adt(item, _)
                if guest
                    && (self.resolved.world.lang_item("macros.fragments") == Some(item)
                        || self.resolved.world.lang_item("macros.field") == Some(item)
                        || self.resolved.world.lang_item("macros.param") == Some(item)
                        || self.resolved.world.lang_item("macros.generic") == Some(item)
                        || self.resolved.world.lang_item("macros.variant") == Some(item)
                        || self.resolved.world.lang_item("macros.trait") == Some(item)
                        || self.resolved.world.lang_item("macros.binding") == Some(item)
                        || self.resolved.world.lang_item("macros.pattern") == Some(item)
                        || self.resolved.world.lang_item("macros.payload") == Some(item)
                        || self.resolved.world.lang_item("macros.attrs") == Some(item)
                        || self.resolved.world.lang_item("macros.type") == Some(item)
                        || self.resolved.world.lang_item("macros.some") == Some(item)
                        || self.resolved.world.lang_item("macros.impl") == Some(item)
                        || self.resolved.world.lang_item("macros.generated_enum")
                            == Some(item)
                        || self.resolved.world.lang_item("macros.record") == Some(item)
                        || self.resolved.world.lang_item("macros.fn") == Some(item)
                        || self.resolved.world.lang_item("macros.var") == Some(item)) =>
            {
                return self.handle(at);
            }
            // Only the code handle travels through the evaluator. The
            // index was checked in source and remains exact on both the
            // template and its holes. Do not make the helper program
            // depend on the runtime layout of the caller's types.
            Kind::Adt(item, l)
                if guest && self.resolved.world.lang_item("macros.expr") == Some(item) =>
            {
                let unit = self.intern(t::Ty::Tuple(Vec::new()));
                t::Ty::Adt {
                    path: self.path(item_path(self.resolved, self.sigs, item)),
                    args: vec![unit; self.view.list(l).len()],
                    indices: Vec::new(),
                }
            }
            Kind::Adt(item, l) => {
                let parts = self.view.list(l).to_vec();
                // a logical parameter's argument is an index term,
                // outside type identity (`types.logical.opaque`,
                // `types.param.index`)
                let opaque: Vec<bool> = match self.sigs.adts.get(&item) {
                    Some(adt) if adt.generics.len() == parts.len() => adt
                        .generics
                        .iter()
                        .map(|g| g.kind == GenericKind::Logical)
                        .collect(),
                    _ => vec![false; parts.len()],
                };
                let (mut types, mut indices) = (Vec::new(), Vec::new());
                let mut full = Vec::with_capacity(parts.len());
                for (&part, &opaque) in parts.iter().zip(&opaque) {
                    if opaque {
                        full.push(self.intern(t::Ty::Tuple(Vec::new())));
                    } else {
                        let ty = self.ty_in(at, part, args)?;
                        types.push(ty);
                        full.push(ty);
                    }
                }
                for (i, (part, opaque)) in parts.into_iter().zip(opaque).enumerate() {
                    if !opaque {
                        continue;
                    }
                    if args.is_some() {
                        return unsupported(at, "an index argument of a signature's type");
                    }
                    // another part of the same call's result
                    // (`types.tuple.dependent`): not a term here
                    if let Some(part) = self.names_result(part) {
                        let ty = self.index_ty(at, item, i, &full)?;
                        indices.push(self.unwritten_index(at, ty, part));
                        continue;
                    }
                    // an index the typer keeps no term for, written as one
                    // where the type was declared (`Grant<T, a, {full()}>`)
                    // or met only such a one: a hole of its type, which
                    // elaboration fills from the declaration the value's
                    // type comes from
                    if self.open_index(part) {
                        let ty = self.index_ty(at, item, i, &full)?;
                        indices.push(self.unwritten_index(at, ty, t::ExprKind::Hole));
                        continue;
                    }
                    indices.push(self.index_arg(at, part)?);
                }
                t::Ty::Adt {
                    path: self.path(item_path(self.resolved, self.sigs, item)),
                    args: types,
                    indices,
                }
            }
            Kind::Std(Std::Ptr, l) => {
                let target = self.view.list(l)[0];
                t::Ty::Ptr(self.ty_in(at, target, args)?)
            }
            Kind::Std(Std::Static, l) => {
                let target = self.view.list(l)[0];
                if guest && matches!(self.view.kind(target), Kind::Str) {
                    // The guest owns immutable text, never a runtime address.
                    return self.ty_in(at, target, args);
                }
                t::Ty::Static(self.ty_in(at, target, args)?)
            }
            Kind::Std(Std::Snap, l) => {
                let of = self.view.list(l)[0];
                t::Ty::Snap(self.ty_in(at, of, args)?)
            }
            Kind::Param(i) if args.is_some() => {
                return args
                    .unwrap()
                    .get(i as usize)
                    .copied()
                    .ok_or_else(|| Unsupported::new(at.index(), "a type parameter out of place"));
            }
            Kind::Param(i) if i as usize >= self.generics.len() => {
                if let Some(&(_, hidden, _, _)) =
                    self.body.let_hidden.iter().find(|(p, _, _, _)| *p == i)
                {
                    return self.ty_in(at, hidden, args);
                }
                // Let-bound Some and opened Any share the parameter
                // namespace. Only the latter have emitted names.
                let Ok(index) = self.body.opened.binary_search_by_key(&i, |o| o.index) else {
                    return unsupported(at, "a type parameter out of place");
                };
                let name = &self.opened[index];
                t::Ty::Param(name.clone())
            }
            Kind::Param(i) => {
                let Some(g) = self.generics.get(i as usize) else {
                    return unsupported(at, "a type parameter out of place");
                };
                let name = param_name(self.generics, i as usize);
                match g.kind {
                    GenericKind::Type => t::Ty::Param(name),
                    GenericKind::Const => t::Ty::Const(t::LenKey::Param(name)),
                    GenericKind::Logical => {
                        return unsupported(at, "a type that depends on a logical parameter");
                    }
                }
            }
            // `<T as Trait<..>>::Name`: the receiver first, then the trait's
            // arguments
            Kind::Associated(item, member, l, own) => {
                let parts = self.view.list(l).to_vec();
                // Resolve projections after substituting the witness, including
                // projections nested inside a pattern or aggregate type.
                if args.is_none() && self.projects_hidden(ty) {
                    let mut store =
                        crate::ty::Types::resume(&self.sigs.interner, self.view.local.clone());
                    if let Some(projection) = self.at_witness(&mut store, ty)
                        && projection != ty
                    {
                        self.read_more(at, store.into_local())?;
                        return self.ty_in(at, projection, None);
                    }
                }

                let index_args = self.view.list(own).to_vec();
                // Parameters in a substituted signature belong to the
                // callee, not to this implementation.
                let own = if args.is_none() { self.owner } else { None };
                if let Some(value) =
                    crate::projection::concrete(self.sigs, own, item, member, &parts)
                {
                    if self.projecting.contains(&ty) {
                        return unsupported(at, "a recursive associated type projection");
                    }
                    self.projecting.push(ty);
                    let result = self.ty_in(at, value, args);
                    self.projecting.pop();
                    return result;
                }
                if args.is_none()
                    && Some(item) != self.sigs.model_trait
                    && let Some(value) = self.closed_projection(at, ty)?
                {
                    return self.ty_in(at, value, None);
                }
                let trait_file = self.resolved.world.item(item).file;
                let file = self.resolved.world.file(trait_file);
                let name = file.parsed.tree.node(member).text(&file.text).to_string();
                let full = self.ty_list_in(at, &parts, args)?;
                // its own index arguments (`gen.assoc`); one this stage
                // does not know leaves them all to elaboration, which
                // reads them from the written value
                let mut indices = Vec::with_capacity(index_args.len());
                if args.is_none()
                    && index_args
                        .iter()
                        .all(|&o| !matches!(self.view.kind(o), Kind::Unknown | Kind::Error))
                {
                    for (i, o) in index_args.into_iter().enumerate() {
                        indices.push(match self.names_result(o) {
                            Some(part) => {
                                let ty = self.member_index_ty(at, item, member, i, &full)?;
                                self.unwritten_index(at, ty, part)
                            }
                            None => self.index_arg(at, o)?,
                        });
                    }
                }
                t::Ty::Assoc {
                    r#trait: self.path(item_path(self.resolved, self.sigs, item)),
                    name,
                    args: full,
                    indices,
                }
            }
            Kind::ScopedIndex(..)
            | Kind::ScopeKey(_)
            | Kind::KeyPart(..)
            | Kind::LocalIndex(..) => {
                return unsupported(at, "a type indexed by a logical value");
            }
            Kind::Any(l, body) => {
                let hidden = self.view.list(l).to_vec();
                let mut binders = Vec::with_capacity(hidden.len());
                for h in hidden {
                    binders.push(self.any_binder(at, h, args)?);
                }
                t::Ty::Any {
                    binders,
                    body: self.ty_in(at, body, args)?,
                }
            }
            Kind::BoundVar(depth, index) => t::Ty::Bound { depth, index },
            Kind::Hidden(..) | Kind::HiddenValue(_) | Kind::Trait(..) | Kind::Equal(..) => {
                return unsupported(at, "a part of a trait value type out of place");
            }
            // a type the type checker leaves to elaboration, which fixes it
            // from the propositions of the proofs given
            Kind::Var(_) => t::Ty::Infer,
            Kind::Unknown => return unsupported(at, "this type"),
            Kind::Error => return unsupported(at, "a type with an error"),
        };
        let id = self.intern(out);
        if args.is_none() {
            self.note_bounds(id, ty);
        }
        Ok(id)
    }

    /// Notes the emitted type `id` of the checked type `ty` for
    /// [`Self::type_impls`], once, where it carries evidence: an instance of
    /// a bounded struct or enum for its bounds (`core.check.instance`), and
    /// a projection whose receiver is not a type parameter for its trait
    /// (`core.check.evidence`). The same checked type with other index
    /// terms is another emitted type.
    fn note_bounds(&mut self, id: t::TyId, ty: Ty) {
        if self.may_need_drop(ty) && !self.droppable.contains(&(id, ty)) {
            self.droppable.push((id, ty));
        }
        let (item, l, projected) = match (self.view.kind(ty), &self.tys[id.0 as usize]) {
            (Kind::Adt(item, l), t::Ty::Adt { .. })
                if (self.sigs.adts.get(&item)).is_some_and(|a| !a.bounds.is_empty()) =>
            {
                (item, l, false)
            }
            (Kind::Associated(item, _, l, _), t::Ty::Assoc { .. }) => (item, l, true),
            _ => return,
        };
        let parts = self.view.list(l).to_vec();
        if projected
            && parts.first().is_none_or(|&r| {
                matches!(self.view.kind(r), Kind::Param(_))
                    && !self.sigs.impls_of_trait.get(&item).is_some_and(|all| {
                        all.matching(self.view.kind(r)).any(|i| {
                            matches!(
                                self.sigs
                                    .interner
                                    .global_kind(self.sigs.impls[i.0 as usize].self_ty),
                                Kind::Param(_)
                            )
                        })
                    })
            })
        {
            return;
        }
        let noted = match projected {
            true => &mut self.projected,
            false => &mut self.bounded,
        };
        if !noted.iter().any(|(t, ..)| *t == id) && !self.type_impls.iter().any(|(t, _)| *t == id) {
            noted.push((id, item, parts));
        }
    }

    /// A type binder of a trait value type: its traits, with the
    /// associated types its bound fixes as their bindings.
    fn any_binder(&mut self, at: Node<'_>, h: Ty, args: Option<&[t::TyId]>) -> R<t::AnyBinder> {
        let Kind::Hidden(entries, flags) = self.view.kind(h) else {
            return unsupported(at, "a trait value type with a logical binder");
        };
        if flags & HIDDEN_LOGICAL != 0 {
            return unsupported(at, "a trait value type whose hidden type is logical");
        }
        let mut bounds: Vec<(ItemId, t::TraitRef)> = Vec::new();
        for e in self.view.list(entries).to_vec() {
            match self.view.kind(e) {
                Kind::Trait(item, l) => {
                    let parts = self.view.list(l).to_vec();
                    let r = t::TraitRef {
                        r#trait: self.path(item_path(self.resolved, self.sigs, item)),
                        args: self.ty_list_in(at, &parts, args)?,
                        indices: Vec::new(),
                        bindings: Vec::new(),
                    };
                    bounds.push((item, r));
                }
                Kind::Equal(projection, value) => {
                    let Kind::Associated(item, member, _, _) = self.view.kind(projection) else {
                        return unsupported(
                            at,
                            "an equality on a type that is not an associated type",
                        );
                    };
                    let file = self
                        .resolved
                        .world
                        .file(self.resolved.world.item(item).file);
                    let name = file.parsed.tree.node(member).text(&file.text).to_string();
                    let value = self.ty_in(at, value, args)?;
                    let Some((_, r)) = bounds.iter_mut().find(|(i, _)| *i == item) else {
                        return unsupported(at, "an equality on a trait the bound does not name");
                    };
                    r.bindings.push((name, value));
                }
                _ => return unsupported(at, "a part of a trait value type out of place"),
            }
        }
        Ok(t::AnyBinder {
            bounds: bounds.into_iter().map(|(_, r)| r).collect(),
            maybe_linear: flags & HIDDEN_LINEAR != 0,
            maybe_local: flags & HIDDEN_LOCAL != 0,
            copy: flags & HIDDEN_COPY != 0,
        })
    }

    /// Whether a value of `ty`, leaving out what its parts say, may end by a
    /// `drop` that borrows or gives something.
    fn may_need_drop(&self, ty: Ty) -> bool {
        match self.view.kind(ty) {
            Kind::Adt(item, _) => (self.sigs.adts.get(&item)).is_some_and(|adt| {
                !adt.not_discard
                    && (adt.generics.iter().any(|g| g.maybe_linear)
                        || self.sigs.drop_impl(item).is_some())
            }),
            Kind::Param(_) | Kind::Associated(..) => (self.assumed.iter())
                .any(|b| Some(b.interface) == self.sigs.drop_trait && b.receiver == ty),
            _ => false,
        }
    }

    fn ty_list(&mut self, at: Node<'_>, tys: &[Ty]) -> R<Vec<t::TyId>> {
        tys.iter().map(|ty| self.ty(at, *ty)).collect()
    }

    fn bool(&mut self) -> t::TyId {
        self.intern(t::Ty::Bool)
    }

    /// Recover the types of proof components from the producer. A tuple
    /// literal carries its actual proofs. For a call each result gets a
    /// separate slot, filled by the instantiated signature in elaboration.
    fn value_type(&mut self, n: Node<'a>, kind: &t::ExprKind) -> R<t::TyId> {
        if let Some(&ty) = self.body.exprs.get(&n.index())
            && let Kind::Tuple(parts) = self.view.kind(ty)
            && self.needs_proposition(ty)
        {
            match kind {
                t::ExprKind::Tuple(values) | t::ExprKind::PlaceTuple { parts: values, .. } => {
                    return Ok(self.intern(t::Ty::Tuple(values.iter().map(|v| v.ty).collect())));
                }
                t::ExprKind::Call { .. } => {
                    let raw = self.view.list(parts).to_vec();
                    let mut result = Vec::with_capacity(raw.len());
                    for part in raw {
                        result.push(if self.view.kind(part) == Kind::Proof {
                            self.proof_from_callee(n)
                        } else {
                            self.ty(n, part)?
                        });
                    }
                    return Ok(self.intern(t::Ty::Tuple(result)));
                }
                _ => {}
            }
        }
        if let t::ExprKind::Local(l) = kind {
            let ty = self.locals[l.0 as usize].ty;
            if matches!(&self.tys[ty.0 as usize], t::Ty::Adt { indices, .. } if !indices.is_empty())
            {
                return Ok(ty);
            }
        }
        if let t::ExprKind::Call { callee, .. } = kind
            && let Some(&ty) = self.body.exprs.get(&n.index())
            && let Kind::Adt(item, _) = self.view.kind(ty)
            && self
                .sigs
                .adts
                .get(&item)
                .is_some_and(|a| !a.indices.is_empty())
        {
            return self.indexed_result(n, ty, callee);
        }
        match kind {
            t::ExprKind::Block(b) => Ok(b.ty),
            _ => self.expr_ty(n),
        }
    }

    /// The compact result omits value indices. Instantiate the declared
    /// result at the call's logical arguments, by binder identity. Neither
    /// the receiving binding nor the order of the input records determines
    /// the result indices.
    fn indexed_result(&mut self, n: Node<'a>, ty: Ty, callee: &t::Callee) -> R<t::TyId> {
        let Some(call) = self.body.calls.get(&n.index()) else {
            return unsupported(n, "an unresolved indexed result");
        };
        let sig = &self.sigs.fns[call.function.0 as usize];
        let reader = crate::items::Reader::new(self.resolved);
        let decl = reader.node(sig.file, sig.node);
        let result = decl.child(K::Ret).and_then(|ret| {
            let part = match ret.child(K::NamedRet) {
                Some(named) => named.child(K::Param)?,
                None => ret,
            };
            part.child(K::PathType)?.child(K::ValueArgs)
        });
        let Some(result) = result else {
            return unsupported(n, "an indexed result without its declared arguments");
        };
        let id = self.ty(n, ty)?;
        let t::Ty::Adt {
            path,
            args,
            mut indices,
        } = self.tys[id.0 as usize].clone()
        else {
            return unsupported(n, "an indexed result without its record type");
        };
        for arg in result.children().filter(|c| !c.is_token()) {
            let slot = crate::items::index_binding(&reader, sig.file, arg).and_then(|binding| {
                sig.generics
                    .iter()
                    .filter(|g| g.kind == GenericKind::Logical)
                    .position(|g| g.decl == binding)
            });
            let Some(term) = slot.and_then(|i| callee.logical.get(i)) else {
                return unsupported(n, "a computed record result index");
            };
            indices.push(t::TermId(self.terms.len() as u32));
            self.terms.push(term.clone());
        }
        let id = self.intern(t::Ty::Adt {
            path,
            args,
            indices,
        });
        self.note_bounds(id, ty);
        Ok(id)
    }

    /// Whether `ty` has a proof part: a tuple's or a type argument's, at
    /// any depth.
    fn has_proof_part(&self, ty: Ty) -> bool {
        match self.view.kind(ty) {
            Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => self
                .view
                .list(l)
                .iter()
                .any(|&p| self.view.kind(p) == Kind::Proof || self.has_proof_part(p)),
            Kind::FnPtr(l, ..) => (self.view.list(l).iter())
                .any(|&p| matches!(self.view.kind(p), Kind::Entry(t, _) if self.view.kind(t) == Kind::Proof)),
            _ => false,
        }
    }

    /// `ty` with each proof part's proposition left to where the value
    /// stands, as [`Self::proof_from_callee`].
    fn expected_parts_ty(&mut self, n: Node<'a>, ty: Ty) -> R<t::TyId> {
        let outer = self.proofs_at.replace(n);
        let r = self.ty(n, ty);
        self.proofs_at = outer;
        r
    }

    /// The type checking found for an expression.
    fn expr_ty(&mut self, n: Node<'a>) -> R<t::TyId> {
        match self.body.exprs.get(&n.index()) {
            // a proof whose proposition checking does not track, as a
            // `match` that proves one thing in every arm: the proposition
            // is the one expected where it stands, which elaboration knows
            Some(&ty) if self.view.kind(ty) == Kind::Proof => Ok(self.proof_from_callee(n)),
            // a tuple with a proof component: likewise, its proposition is
            // the one expected where the tuple stands (`types.tuple.dependent`)
            Some(&ty) if self.has_proof_part(ty) => self.expected_parts_ty(n, ty),
            Some(&ty) => self.ty(n, ty),
            None => unsupported(n, "an expression the compiler could not type"),
        }
    }

    fn opaque_use(&self, ty: Ty) -> Option<t::OpaqueUse> {
        let linear = self.opaque_paths(ty, None, &mut vec![])?;
        Some(t::OpaqueUse {
            implementation: vec![],
            through_bound: false,
            proposition: None,
            arguments: vec![],
            public: None,
            by_move: !self.is_copy(ty),
            linear,
        })
    }

    /// Follow the declared fields of a product. Its arguments alone do not
    /// tell us which field owns a value, or how many fields contain one.
    fn opaque_paths(
        &self,
        ty: Ty,
        args: Option<&[Option<OpaquePaths>]>,
        active: &mut Vec<ItemId>,
    ) -> Option<OpaquePaths> {
        let mut paths = vec![];
        let mut field = |name: &str, inner: Vec<Vec<String>>| {
            for mut path in inner {
                path.insert(0, name.to_owned());
                paths.push(path);
            }
        };
        match self.view.kind(ty) {
            Kind::Opaque(f, k, _) => {
                if self.sigs.fns[f.0 as usize].opaques[k as usize].maybe_linear {
                    paths.push(vec![]);
                }
            }
            Kind::Param(i) => {
                if let Some(args) = args {
                    return args.get(i as usize)?.clone();
                }
                if self.body.let_hidden.iter().find(|p| p.0 == i)?.3 {
                    paths.push(vec![]);
                }
            }
            // A projection through an opaque receiver may normalize to a
            // Copy representation. Its public bounds still govern moves.
            Kind::Associated(id, member, l, _) => {
                self.opaque_paths(*self.view.list(l).first()?, args, active)?;
                if self
                    .sigs
                    .traits
                    .get(&id)?
                    .associated
                    .iter()
                    .any(|a| a.token == member && !a.discard)
                {
                    paths.push(vec![]);
                }
            }
            Kind::Tuple(l) => {
                let mut found = false;
                for (i, &part) in self.view.list(l).iter().enumerate() {
                    if let Some(inner) = self.opaque_paths(part, args, active) {
                        found = true;
                        field(&i.to_string(), inner);
                    }
                }
                if !found {
                    return None;
                }
            }
            Kind::Adt(id, l) => {
                let a = self.sigs.adts.get(&id)?;
                let parts: Vec<_> = self
                    .view
                    .list(l)
                    .iter()
                    .map(|&t| self.opaque_paths(t, args, active))
                    .collect();
                if parts.iter().all(Option::is_none) {
                    return None;
                }
                if a.generics
                    .iter()
                    .zip(&parts)
                    .any(|(g, u)| g.maybe_linear && u.as_ref().is_some_and(|p| !p.is_empty()))
                {
                    if !active.contains(&id)
                        && a.kind == crate::items::AdtKind::Struct
                        && !a.fields.is_empty()
                        && !a.not_discard
                        && self.sigs.drop_impl(id).is_none()
                    {
                        active.push(id);
                        for f in &a.fields {
                            if let Some(inner) = self.opaque_paths(f.ty, Some(&parts), active) {
                                field(&f.name, inner);
                            }
                        }
                        active.pop();
                    } else {
                        paths.push(vec![]);
                    }
                }
            }
            Kind::Array(t, _) => {
                if !self.opaque_paths(t, args, active)?.is_empty() {
                    paths.push(vec![]);
                }
            }
            _ => return None,
        }
        Some(paths)
    }

    fn source_type(&self, n: u32, ty: Ty) -> Ty {
        self.body
            .source_projections
            .get(&n)
            .copied()
            .filter(|&src| self.opaque_paths(src, None, &mut vec![]).is_some())
            .unwrap_or(ty)
    }

    fn opaque_uses(&mut self) -> Vec<(t::NodeId, t::OpaqueUse)> {
        if self.sigs.hidden.is_empty() && self.body.let_hidden.is_empty() {
            return vec![];
        }
        let mut out = vec![];
        for (&n, l) in &self.body.locals {
            if let Some(mut u) = self.opaque_use(self.source_type(n, l.ty)) {
                if !l.opaque_linear {
                    u.linear.clear();
                }
                if l.opaque_linear && u.linear.is_empty() {
                    u.linear.push(vec![]);
                }
                out.push((t::NodeId(n), u));
            }
        }
        for (&n, &ty) in &self.body.exprs {
            if let Some(u) = self.opaque_use(self.source_type(n, ty)) {
                out.push((t::NodeId(n), u));
            }
        }
        out.sort_by_key(|p| p.0);
        // Use the ordinary type emitter for every nesting depth. Only
        // the treatment of the witness itself differs from runtime emission.
        for (node, u) in &mut out {
            let Some(ty) = self
                .body
                .locals
                .get(&node.0)
                .map(|l| l.ty)
                .or_else(|| self.body.exprs.get(&node.0).copied())
            else {
                continue;
            };
            let at = self.node(node.0);
            self.public = Some(vec![]);
            let source = self.source_type(node.0, ty);
            let public = self.ty(at, source);
            let params = self.public.take().unwrap();
            if !params.is_empty()
                && let Ok(public) = public
                && let Ok(subst) = params
                    .into_iter()
                    .map(|(param, name)| {
                        self.ty(at, if param == source { ty } else { param })
                            .map(|id| (name, id))
                    })
                    .collect::<R<Vec<_>>>()
            {
                u.public = Some((public, subst));
            }
        }
        if out.is_empty() {
            return out;
        }
        let mut uses: BTreeMap<_, _> = out.into_iter().collect();
        let empty = || t::OpaqueUse {
            proposition: None,
            arguments: vec![],
            implementation: vec![],
            through_bound: false,
            public: None,
            by_move: false,
            linear: vec![],
        };
        for (node, p) in std::mem::take(&mut self.public_proofs) {
            uses.entry(node).or_insert_with(empty).proposition = Some(p);
        }
        for (&n, call) in &self.body.calls {
            let sig = &self.sigs.fns[call.function.0 as usize];
            if sig.logic {
                continue;
            }
            let at = self.node(n);
            let public = self.public_arguments(at, &sig.generics, &call.arguments);
            // The bound on the receiver is a trait member's first one.
            let met = (sig.bounds.iter())
                .zip(call.impls.iter().flatten())
                .find(|(b, _)| matches!(self.view.kind(b.receiver), Kind::Param(0)))
                .map(|(_, met)| met);
            let mut implementation = vec![];
            let mut through_bound = false;
            if sig.owner.is_none()
                && let Some(&receiver) = call.arguments.first()
                && let Some(CallImpl::Impl { id, args, .. }) = met
            {
                through_bound = match self.view.kind(receiver) {
                    Kind::Opaque(..) => true,
                    Kind::Param(i) => self.body.let_hidden.iter().any(|p| p.0 == i),
                    _ => false,
                };
                if !through_bound {
                    let generics = &self.sigs.impls[id.0 as usize].generics;
                    implementation = self.public_arguments(at, generics, args);
                }
            }
            if through_bound || !public.is_empty() || !implementation.is_empty() {
                let u = uses.entry(t::NodeId(n)).or_insert_with(empty);
                u.arguments = public;
                u.implementation = implementation;
                u.through_bound = through_bound;
            }
        }
        uses.into_iter().collect()
    }

    /// Those of `args`, the arguments of `generics`, that mention a hidden
    /// type, as the source has them. Logical parameters take no position.
    fn public_arguments(
        &mut self,
        at: Node<'_>,
        generics: &[crate::items::Generic],
        args: &[Ty],
    ) -> Vec<(usize, t::TyId)> {
        let logical = |i: usize| (generics.get(i)).is_some_and(|g| g.kind == GenericKind::Logical);
        let types = (args.iter().enumerate()).filter(|(i, _)| !logical(*i));
        let mut out = vec![];
        for (slot, (_, &ty)) in types.enumerate() {
            if self.opaque_paths(ty, None, &mut vec![]).is_none() {
                continue;
            }
            self.public = Some(vec![]);
            let arg = self.ty(at, ty);
            let params = self.public.take().unwrap();
            if !params.is_empty()
                && let Ok(arg) = arg
            {
                out.push((slot, arg));
            }
        }
        out
    }

    fn is_copy(&self, ty: Ty) -> bool {
        let scope = crate::Scope {
            let_hidden: &self.body.let_hidden,
            generics: self.generics,
            projected: self.projected_copy,
            equalities: self.equalities,
        };
        crate::is_copy(self.view, self.sigs, scope, ty)
    }

    // ---- the declaration ---------------------------------------------

    /// The node `index` of the declaration's file.
    fn node(&self, index: u32) -> Node<'a> {
        self.resolved.world.file(self.file).parsed.tree.node(index)
    }

    /// Whether a name after `#` is written `mut r`.
    fn written_mut(&self, name: Node<'_>) -> bool {
        name.index() > 0 && self.node(name.index() - 1).kind() == K::Mut
    }

    fn declare(&mut self, token: Node<'_>, name: &str, ty: t::TyId, mutable: bool) -> t::LocalId {
        let id = t::LocalId(self.locals.len() as u32);
        self.locals.push(t::LocalDecl {
            opaque_linear: self
                .body
                .locals
                .get(&token.index())
                .is_some_and(|l| l.opaque_linear),
            name: name.to_string(),
            ty,
            mutable,
            node: t::NodeId(token.index()),
        });
        self.local_index.insert(token.index(), id);
        id
    }

    fn fn_decl(&mut self, decl: Node<'a>, f: &'a FnSig) -> R<(t::FnDecl, SignatureEnd)> {
        let tree = &self.resolved.world.file(self.file).parsed.tree;
        // the logical parameters, `<p: Prop>`, `<k: Lifetime>`: locals at
        // their types, which the signature's types and terms name
        let mut generic = Vec::new();
        let own = f.generics.iter().skip(f.inherited_generics);
        if f.trait_owner.is_some() && own.into_iter().any(|g| g.kind == GenericKind::Const) {
            return unsupported(decl, "a trait's function with a const parameter");
        }
        let free = self.free_generics(f);
        for (i, (g, lt)) in f.generics.iter().zip(&f.logical_tys).enumerate() {
            if free.contains(&i) {
                continue;
            }
            if g.kind != GenericKind::Logical {
                continue;
            }
            if g.default.is_some() {
                return unsupported(decl, "a logical parameter with a default");
            }
            let ty = match (lt, g.opaque_index) {
                (_, Some(item)) => self.opaque_ty(decl, item)?,
                (Some(lt), None) => self.ty(decl, *lt)?,
                (None, None) => {
                    return unsupported(decl, "a declaration with a logical index parameter");
                }
            };
            let local = self.declare(tree.node(g.decl), &g.name, ty, false);
            generic.push((local, None));
        }
        // the declaration that the trait has of an implementation's method
        let member = f.owner.and_then(|owner| {
            let Some((Def::Item(id), _)) = &self.sigs.impls[owner.0 as usize].interface else {
                return None;
            };
            let methods = &self.sigs.traits.get(id)?.methods;
            let mut methods = methods.iter().map(|id| &self.sigs.fns[id.0 as usize]);
            Some((owner, methods.find(|m| m.name == f.name)?))
        });
        let bounds = match member {
            Some((owner, m)) => crate::members::bounds_in_order(self.sigs, owner, f, m),
            None => std::borrow::Cow::Borrowed(&f.bounds[..]),
        };
        let (mut type_params, mut wheres) =
            self.type_params(decl, &f.generics, &bounds, f.self_ty, true)?;
        // the implementation's come first, after its own parameters: each
        // of its functions takes the parameters it has
        let of_impl = f.owner.map_or(0, |id| {
            crate::items::impl_projected(self.sigs, &self.sigs.impls[id.0 as usize]).len()
        });
        let projections = crate::items::projected(self.sigs, f);
        let declared = type_params.len();
        let mut aliases = self.hide_projections(
            decl,
            &projections,
            &f.projected_copy,
            &mut type_params,
            &mut wheres,
        )?;
        for (i, param) in type_params[declared..].iter_mut().enumerate() {
            if let Some(own) = i.checked_sub(of_impl) {
                param.name = format!("$where{own}");
                aliases[i].1.clone_from(&param.name);
            }
        }
        let inherited = f.generics[..f.inherited_generics]
            .iter()
            .filter(|g| g.kind != GenericKind::Logical)
            .count();
        type_params[inherited..declared + of_impl].rotate_right(of_impl);
        let own = projections.len() - of_impl;
        // Overrides take the same trailing projection arguments as the
        // member. Their source signatures may already use concrete types.
        if let Some((_, member)) = member {
            for i in own..crate::items::projected(self.sigs, member).len() {
                type_params.push(t::TyParam {
                    name: format!("$where{i}"),
                    bounds: vec![],
                    default: None,
                    maybe_linear: true,
                    maybe_local: true,
                    copy: false,
                    logical: false,
                    closed: false,
                    maybe_foreign: false,
                    r#const: false,
                });
            }
        }
        let mut params = Vec::new();
        if let Some((m, token)) = f.receiver {
            let Some(self_ty) = f.written_receiver.or(f.self_ty) else {
                return unsupported(decl, "a method with no type for `self`");
            };
            let token = tree.node(token);
            let ty = self.ty(token, self_ty)?;
            let local = self.declare(token, "self", ty, false);
            params.push(t::Param {
                local,
                mode: mode(m),
                ty,
            });
        }
        let written: Vec<Node<'a>> = decl
            .child(K::Params)
            .into_iter()
            .flat_map(|ps| ps.children())
            .filter(|c| c.kind() == K::Param)
            .collect();
        if written.len() != f.params.len() {
            return unsupported(decl, "a parameter list the compiler could not read");
        }
        for (p, syntax) in f.params.iter().zip(written) {
            let token = tree.node(p.decl);
            let ty = match syntax
                .children()
                .find(|c| crate::items::is_type_node(c.kind()))
            {
                Some(written) => self.written_ty(written, p.ty)?,
                None => self.ty(token, p.ty)?,
            };
            let local = self.declare(token, &p.name, ty, p.mutable);
            // A fixed Expr<Prop> hole has a position among the ordinary
            // arguments of the macro use. It is substituted before Core
            // sees a function. Only runtime signatures move by-value
            // propositions into the logical parameter group.
            let proposition = decl.kind() == K::MacroItem && self.view.kind(p.ty) == Kind::Prop;
            if !proposition && self.logical_parameter(f, p.mode, p.ty) {
                generic.push((local, None));
                continue;
            }
            params.push(t::Param {
                local,
                mode: mode(p.mode),
                ty,
            });
        }
        // an accessor's body yields a place: its tails and returns are
        // places, not reads
        let ret_mode = mode(f.ret_mode);
        if ret_mode != t::Mode::Val
            && let Some(block) = decl.child(K::Block)
        {
            let places = !f.ret_places.is_empty();
            yielded(block, places, &mut self.yields);
            returned(block, places, &mut self.yields);
        }
        self.hidden_indices(decl, f, &mut params)?;
        // a written result type: a proof type takes its proposition from it
        let written_ret = decl
            .child(K::Ret)
            .and_then(|r| r.children().find(|c| crate::items::is_type_node(c.kind())));
        // the result, each named part as written and in scope in the parts
        // after it (`-> (at: Asset<C>, share: Share<C>(at, s))`)
        let Results {
            logical: logical_results,
            ret,
            result,
            parts: result_parts,
        } = self.result(decl, f, written_ret)?;
        let needs = self.needs(decl, f)?;
        // Written contract slots retain their original numbering.
        let gives = self.gives(decl, f)?;
        self.given_tys = gives.iter().map(|g| g.ty).collect();
        // `#[decreases(e)]`: the measure, logical code over the parameters
        // (`logic.fn.total`)
        // A pure term can be copied or forgotten. A bare logical type
        // parameter can also denote a permission. Until the call can be
        // classified parametrically, require Copy or a stake witness
        // before export. Check the contract first so a permission
        // step used as a term is diagnosed at the offending expression.
        if f.logic {
            let inputs = f
                .params
                .iter()
                .filter(|p| p.mode == Mode::Val)
                .map(|p| p.ty);
            for ty in inputs.chain([f.ret]) {
                if let Kind::Param(i) = self.view.kind(ty)
                    && let Some(g) = f.generics.get(i as usize)
                    && g.decl != u32::MAX // implicit Self is supplied by the witness
                    && g.kind == GenericKind::Type
                    && g.logical
                    && !self.is_copy(ty)
                    && !f.bounds.iter().any(|b| b.receiver == ty && b.is_charter(self.resolved))
                {
                    return Err(Unsupported {
                        node: g.decl,
                        what: "an unrestricted logical type parameter".into(),
                        problem: Some(SourceProblem::UnrestrictedLogicalCarrier),
                    });
                }
            }
        }
        let decreases = match decl.children().find_map(proverb_syntax::decreases_measure) {
            Some(m) => {
                let was = std::mem::replace(&mut self.logic, true);
                let e = self.term(m);
                self.logic = was;
                Some(e?)
            }
            None => None,
        };
        self.type_impls(decl)?;
        let decidable = f.decidable.and_then(|by| {
            Some(match by {
                Decidable::Body => t::Decidable::Body,
                Decidable::By(p) => {
                    let proof = *self.sigs.fn_of_item.get(&p?)?;
                    let named = proverb_syntax::decidable(decl);
                    let named = named.and_then(proverb_syntax::decidable_proof)?;
                    t::Decidable::By {
                        proof: self.path(fn_path(self.resolved, self.sigs, proof)),
                        node: t::NodeId(named.index()),
                    }
                }
            })
        });
        let end = SignatureEnd {
            paths: self.paths.len(),
            tys: self.tys.len(),
            terms: self.terms.len(),
            locals: self.locals.len(),
            type_impls: self.type_impls.len(),
            // those of the body stand after it in the source
            strategies: self.strategies.len(),
        };
        // a constant's body is its initializer (`const.logical`)
        let body = if decl.kind() == K::ConstItem {
            let Some(init) = decl
                .children()
                .skip_while(|c| c.kind() != K::Eq)
                .find(|c| crate::check::is_expr(c.kind()))
            else {
                return unsupported(decl, "a constant without an initializer");
            };
            let was = std::mem::replace(&mut self.logic, f.logic);
            let value = self.value(init);
            self.logic = was;
            let value = value?;
            Some(t::Block {
                node: t::NodeId(init.index()),
                ty: value.ty,
                stmts: Vec::new(),
                tail: Some(Box::new(value)),
            })
        } else {
            match decl.child(K::Block).filter(|b| !crate::check::elided(*b)) {
                // Emit the reserved signature. The selected expression
                // supplies the entire body, including its own locals.
                Some(block)
                    if self
                        .sigs
                        .method_body(self.file, block.index(), self.owner)
                        .is_some_and(|(body, _)| body.expression().is_some()) =>
                {
                    None
                }
                // in a run-time body, a value's proof parts take their
                // propositions from where it stands: the place it is written
                // to, or the signature it came from (`types.tuple.dependent`)
                Some(block) if !f.logic => {
                    let outer = self.proofs_at.replace(block);
                    let body = self.block(block);
                    self.proofs_at = outer;
                    Some(body?)
                }
                // a logic fn's body is logical code: a term, or a proof
                Some(block) => {
                    let was = std::mem::replace(&mut self.logic, true);
                    let body = self.block(block);
                    self.logic = was;
                    Some(body?)
                }
                None => None,
            }
        };
        self.hidden = aliases;
        let function = t::FnDecl {
            opaque: self.opaque_uses(),
            type_params,
            wheres,
            generic,
            params,
            needs,
            ret,
            ret_mode,
            ret_places: f.ret_places.iter().map(|m| mode(*m)).collect(),
            result,
            result_parts,
            logical_results,
            gives,
            decreases,
            decidable,
            attrs: t::FnAttrs {
                module_output: !f.logic
                    && self.resolved.world.module_output(self.file, decl.span()),
                derived_method: self.sigs.generated_subject(f.owner).is_some(),
                structural_comparison: structural_comparison(self.resolved, f),
                lang: self.lang_item(decl),
                trusted: decl.child(K::TrustedNote).is_some(),
                // permission steps are gone (RFC 0080): erased fns are
                // marked `#[attr(Erase)]`
                erased: false,
                erase: f.erase,
                const_fn: f.const_fn,
                c_abi: decl.child(K::Extern).is_some() || crate::objects::imported(decl),
                constant: f.logic && decl.kind() == K::ConstItem,
                open: f.open,
            },
            unwritten: self
                .body
                .unwritten
                .iter()
                .filter_map(|n| self.local_index.get(n).copied())
                .collect(),
            passed_on: self.take_passed_on(),
            locals: std::mem::take(&mut self.locals),
            body,
        };
        Ok((function, end))
    }

    /// `#[attr(Lang { item: "name" })]` on a declaration of the standard
    /// library: the language item it is (RFC 0018).
    fn lang_item(&self, decl: Node<'_>) -> Option<String> {
        let world = &self.resolved.world;
        if !world.in_std(world.file(self.file).module) {
            return None;
        }
        proverb_resolve::lang_attr(decl, self.text)
    }

    /// The entries of `needs`, each a local: a proof of a proposition, or
    /// a root permission.
    fn needs(&mut self, decl: Node<'a>, f: &'a FnSig) -> R<Vec<t::Need>> {
        let mut out = Vec::new();
        for entry in crate::items::contract_entries(decl, K::Needs) {
            let (local, mode, ty) = self.contract_entry(entry, f)?;
            out.push(t::Need {
                local,
                mode,
                ty,
                after: None,
            });
        }
        Ok(out)
    }

    fn gives(&mut self, decl: Node<'a>, f: &'a FnSig) -> R<Vec<t::Give>> {
        let mut out = Vec::new();
        for entry in crate::items::contract_entries(decl, K::Gives) {
            self.mentions_final = false;
            self.components.push(crate::items::result_names(decl));
            let given = self.contract_entry(entry, f);
            self.components.pop();
            let (local, mode, ty) = given?;
            if mode != t::Mode::Val {
                return unsupported(entry, "a borrowed entry in `gives`");
            }
            out.push(t::Give {
                local,
                ty,
                at_release: f.ret_mode != Mode::Val && self.mentions_final,
            });
        }
        Ok(out)
    }

    /// The named result, `-> (r: T)`, or its named parts, `-> (q: u32,
    /// rem: u32)`: locals the `gives` entries may use.
    fn result(&mut self, decl: Node<'a>, f: &'a FnSig, written: Option<Node<'a>>) -> R<Results> {
        let ret = f.ret;
        let parts = |list: Node<'a>| -> Vec<ResultPart<'a>> {
            let ty = |p: Node<'a>| p.children().find(|c| crate::items::is_type_node(c.kind()));
            match list.kind() {
                K::NamedRet => list
                    .children()
                    .filter(|c| c.kind() == K::Param)
                    .map(|p| (p, p.child(K::Ident), ty(p).map(Node::unparenthesized_type)))
                    .collect(),
                _ => list
                    .children()
                    .filter(|c| crate::items::is_type_node(c.kind()))
                    .map(|t| (t, None, Some(t.unparenthesized_type())))
                    .collect(),
            }
        };
        let list = decl.child(K::Ret).and_then(|r| {
            r.child(K::NamedRet)
                .or_else(|| r.child(K::TupleType).map(Node::unparenthesized_type))
                .filter(|l| matches!(l.kind(), K::NamedRet | K::TupleType))
        });
        let params = list.map(parts).unwrap_or_default();
        let named = params.iter().all(|(_, name, _)| name.is_some());
        // One proof beside other parts is given as an entry of `gives` is
        // (`fn.contract.final`), whether or not the parts have names. Any
        // other list with an unnamed part is one dependent tuple type, its
        // names seen only by its later parts (`types.tuple.dependent`).
        let proofs = params
            .iter()
            .filter(|(_, _, ty)| ty.is_some_and(|t| t.kind() == K::ProofType))
            .count();
        let given = !f.logic && proofs == 1 && params.len() > 1;
        if let Some(list) = list
            && list.kind() == K::NamedRet
            && !named
            && !given
            && let Kind::Tuple(l) = self.view.kind(ret)
        {
            let ret = self.dependent_tuple_ty(list, l)?;
            return Ok(Results {
                logical: Vec::new(),
                ret,
                result: None,
                parts: Vec::new(),
            });
        }
        let Some(list) = list.filter(|l| l.kind() == K::NamedRet || given) else {
            let ret = match written {
                Some(w) => self.written_ty(w, ret)?,
                None => self.ty(decl, ret)?,
            };
            return Ok(Results {
                logical: Vec::new(),
                ret,
                result: None,
                parts: Vec::new(),
            });
        };
        let mut logical = Vec::new();
        self.components = vec![
            params
                .iter()
                .map(|(at, name, _)| name.unwrap_or(*at).index())
                .collect(),
        ];
        let part = |e: &mut Self, at: Node<'a>, w: Option<Node<'a>>, ty: Ty| match w {
            Some(w) => e.written_ty(w, ty),
            None => e.ty(at, ty),
        };
        if let [(_, Some(name), w)] = params[..] {
            let ty = part(self, decl, w, ret)?;
            let local = self.declare(name, name.text(self.text), ty, false);
            self.components.clear();
            // a logical value is no value of the program: it is bound by
            // the call, which returns nothing else (`fn.result.logical`)
            if self.logical_result(f) {
                return Ok(Results {
                    logical: vec![local],
                    ret: self.intern(t::Ty::Tuple(Vec::new())),
                    result: None,
                    parts: Vec::new(),
                });
            }
            return Ok(Results {
                logical,
                ret: ty,
                result: Some(local),
                parts: Vec::new(),
            });
        }
        let parts = match self.view.kind(ret) {
            Kind::Tuple(l) if self.view.list(l).len() == params.len() => self.view.list(l).to_vec(),
            _ => {
                // the result's own type says first why it is not emitted
                self.ty(decl, ret)?;
                return unsupported(list, "a result with names for parts it does not have");
            }
        };
        let leading = self.leading_results(f)?;
        let mut tys = Vec::new();
        let mut locals = Vec::new();
        for (r, ((at, name, w), ty)) in params.into_iter().zip(parts).enumerate() {
            let ty = part(self, decl, w, ty)?;
            let local = match name {
                Some(name) => self.declare(name, name.text(self.text), ty, false),
                None => self.declare(at, "part", ty, false),
            };
            // a logical result's type is logical, which elaboration checks
            if r < leading {
                logical.push(local);
                continue;
            }
            tys.push(ty);
            locals.push(local);
        }
        // in the body, a `Component` of a call's result is a part of it
        self.components.clear();
        if leading > 0 && locals.len() == 1 {
            return Ok(Results {
                logical,
                ret: tys[0],
                result: Some(locals[0]),
                parts: Vec::new(),
            });
        }
        Ok(Results {
            logical,
            ret: self.intern(t::Ty::Tuple(tys)),
            result: None,
            parts: locals,
        })
    }

    /// How many of a function's named result parts are logical results:
    /// the first parts, up to one that is neither of a logical type nor
    /// named by a later part (`fn.result.logical`). The last part is always
    /// the result itself. An implementation's method has as many as the
    /// trait's declaration, whatever types it chose for the trait's
    /// associated types.
    fn leading_results(&self, f: &FnSig) -> R<usize> {
        // every part of a logic function's result is logical: it is one value
        if f.logic {
            return Ok(0);
        }
        let f = self.declared_by_trait(f).unwrap_or(f);
        let reader = crate::items::Reader::new(self.resolved);
        let file = f.file;
        let decl = self.resolved.world.file(file).parsed.tree.node(f.node);
        let Some(named) = decl.child(K::Ret).and_then(|r| r.child(K::NamedRet)) else {
            return Ok(0);
        };
        let written: Vec<(Node<'_>, Option<Node<'_>>)> = named
            .children()
            .filter(|c| c.kind() == K::Param)
            .filter_map(|p| {
                let ty = p
                    .children()
                    .find(|c| crate::items::is_type_node(c.kind()))
                    .map(Node::unparenthesized_type);
                p.child(K::Ident).map(|name| (name, ty))
            })
            .collect();
        let Kind::Tuple(l) = self.view.kind(f.ret) else {
            return Ok(0);
        };
        let parts = self.view.list(l);
        if parts.len() != written.len() {
            return Ok(0);
        }
        // a later proof that names the part says so only as written
        let proved = |r: usize| {
            written[r + 1..].iter().any(|(_, later)| {
                later.is_some_and(|w| {
                    w.kind() == K::ProofType && names_decl(&reader, file, w, written[r].0.index())
                })
            })
        };
        let named = |r: usize| {
            parts[r + 1..]
                .iter()
                .any(|&t| mentions_component(&self.view, t, 0, r as u32))
        };
        // a proof is a part of the result: it is no value later types name
        let logical = |r: usize| {
            written[r].1.is_some_and(|w| {
                w.kind() != K::ProofType
                    && (crate::items::logical_type_node(&reader, file, w)
                        || match self.view.kind(parts[r]) {
                            Kind::Associated(id, token, ..) => {
                                crate::items::associated_logical(&reader, id, token)
                            }
                            // a type parameter bound `Logical` (`S: Charter`)
                            Kind::Param(i) => f.generics.get(i as usize).is_some_and(|g| g.logical),
                            _ => false,
                        })
            })
        };
        let last = parts.len().saturating_sub(1);
        let leading = (0..last).take_while(|&r| logical(r) || named(r)).count();
        if let Some(r) = (leading..last).find(|&r| named(r) || logical(r) && proved(r)) {
            return unsupported(
                written[r].0,
                "a result part a later one names, after a part it does not",
            );
        }
        Ok(leading)
    }

    /// Whether the only part of a run-time function's result, which it
    /// names, is a logical value, as its trait declares it.
    fn logical_result(&self, f: &FnSig) -> bool {
        if f.logic {
            return false;
        }
        let f = self.declared_by_trait(f).unwrap_or(f);
        let reader = crate::items::Reader::new(self.resolved);
        let decl = self.resolved.world.file(f.file).parsed.tree.node(f.node);
        let written = (decl.child(K::Ret))
            .and_then(|r| r.child(K::NamedRet))
            .and_then(|named| named.child(K::Param))
            .and_then(|p| {
                p.children()
                    .find(|c| crate::items::is_type_node(c.kind()))
                    .map(Node::unparenthesized_type)
            });
        written.is_some_and(|w| {
            w.kind() != K::ProofType
                && (crate::items::logical_type_node(&reader, f.file, w)
                    || match self.view.kind(f.ret) {
                        Kind::Associated(id, token, ..) => {
                            crate::items::associated_logical(&reader, id, token)
                        }
                        Kind::Param(i) => f.generics.get(i as usize).is_some_and(|g| g.logical),
                        _ => false,
                    })
        })
    }

    /// The declaration in its trait of an implementation's method.
    fn declared_by_trait(&self, f: &FnSig) -> Option<&'a FnSig> {
        let imp = &self.sigs.impls[f.owner?.0 as usize];
        let (Def::Item(id), _) = imp.interface.as_ref()? else {
            return None;
        };
        self.sigs
            .traits
            .get(id)?
            .methods
            .iter()
            .map(|m| &self.sigs.fns[m.0 as usize])
            .find(|m| m.name == f.name)
    }

    /// One entry of `needs` or `gives`: its local, mode and type.
    fn contract_entry(
        &mut self,
        entry: Node<'a>,
        f: &'a FnSig,
    ) -> R<(t::LocalId, t::Mode, t::TyId)> {
        let Some(written) = entry
            .children()
            .find(|c| crate::items::is_type_node(c.kind()))
        else {
            return unsupported(entry, "an entry with no type");
        };
        let written = written.unparenthesized_type();
        let (mode, ty) = match written.kind() {
            K::ProofType => (t::Mode::Val, self.proof_ty(written)?),
            _ => self.permission_ty(written, f, entry)?,
        };
        let (token, name) = match entry.child(K::Ident) {
            Some(name) => (name, name.text(self.text)),
            None => (entry, "_"),
        };
        // `needs(mut own: P)`: the body may lend `own` by `&mut`
        let mutable = entry.child(K::Mut).is_some();
        Ok((self.declare(token, name, ty, mutable), mode, ty))
    }

    /// Lower the definition's written indices once in their own scope.
    fn permission_ty(&mut self, at: Node<'a>, f: &FnSig, entry: Node<'a>) -> R<(t::Mode, t::TyId)> {
        let Some(e) = f.contract_tys.iter().find(|e| e.node == entry.index()) else {
            return unsupported(at, "a permission the compiler could not type");
        };
        if matches!(self.view.kind(e.ty), Kind::Unknown | Kind::Error) {
            return unsupported(at, "a permission the compiler could not type");
        }
        // Use the same path as parameters. A compact permission type
        // contains its carrier but omits the asset and stake terms.
        let ty = self.combined(at, e.ty)?;
        Ok((mode(e.mode), self.written_ty(at, ty)?))
    }

    /// What the associated type `ty` is by the implementation here, as
    /// `Needs = (A::Needs, B::Needs)` or `Needs = B::Needs` says: lookup finds
    /// a type by its form, and a tuple by its parts (`perm.tuple.parts`).
    fn combined(&mut self, at: Node<'_>, ty: Ty) -> R<Ty> {
        if self.extra.is_none() || !matches!(self.view.kind(ty), Kind::Associated(..)) {
            return Ok(ty);
        }
        let mut store = crate::ty::Types::resume(&self.sigs.interner, self.view.local.clone());
        let found = crate::founded::own_projection(self.sigs, &mut store, self.owner, ty);
        if found == ty {
            return Ok(ty);
        }
        self.read_more(at, store.into_local())?;
        Ok(found)
    }

    /// The opaque logical parameters (`k: Lifetime`) among `generics`, each
    /// declared a local at its type.
    fn opaque_indices(
        &mut self,
        decl: Node<'_>,
        generics: &[crate::items::Generic],
    ) -> R<Vec<t::LogicalParam>> {
        self.logical_indices(decl, generics, &[])
    }

    /// The logical parameters among `generics`, in order, each declared a
    /// local at its type: an opaque one (`k: Lifetime`) at its index type,
    /// another (`prior: Asset<C>`) at its type in `logical_tys`, where
    /// they are given.
    fn logical_indices(
        &mut self,
        decl: Node<'_>,
        generics: &[crate::items::Generic],
        logical_tys: &[Option<crate::ty::Ty>],
    ) -> R<Vec<t::LogicalParam>> {
        let mut out = Vec::new();
        for (i, g) in generics.iter().enumerate() {
            if g.kind != GenericKind::Logical {
                continue;
            }
            let (ty, opaque) = match (g.opaque_index, logical_tys.get(i).copied().flatten()) {
                (Some(item), _) => (self.opaque_ty(decl, item)?, true),
                (None, Some(ty)) => (self.ty(decl, ty)?, false),
                (None, None) if logical_tys.is_empty() => continue,
                (None, None) => {
                    return unsupported(decl, "a declaration with a logical index parameter");
                }
            };
            if g.default.is_some() {
                return unsupported(decl, "a logical parameter with a default");
            }
            let token = self.resolved.world.file(self.file).parsed.tree.node(g.decl);
            self.declare(token, &g.name, ty, false);
            out.push(t::LogicalParam {
                name: g.name.clone(),
                ty,
                default: None,
                opaque,
            });
        }
        Ok(out)
    }

    /// Turn each bound on an associated type, `I::Item: Show`, into one on
    /// a hidden parameter that a binding fixes, `I: Source<Item = $impl0>`
    /// with `$impl0: Show`, added after the declared parameters. Returns the
    /// projections with the parameters that replace them.
    fn hide_projections(
        &mut self,
        decl: Node<'_>,
        projections: &[Ty],
        copy: &[Ty],
        type_params: &mut Vec<t::TyParam>,
        wheres: &mut Vec<t::WhereBound>,
    ) -> R<Vec<(t::TyId, String)>> {
        let mut aliases = Vec::new();
        for &projection in projections {
            let id = self.ty(decl, projection)?;
            let t::Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } = &self.tys[id.0 as usize]
            else {
                return unsupported(decl, "a bound on a concrete projection");
            };
            let Some((first, rest)) = args.split_first() else {
                return unsupported(decl, "a projection without a receiver");
            };
            let nested = aliases.iter().position(|(id, _)| id == first);
            let owner = if let Some(index) = nested {
                let offset = type_params.len() - aliases.len();
                &mut type_params[offset + index]
            } else if let t::Ty::Param(owner) = &self.tys[first.0 as usize]
                && let Some(param) = type_params.iter_mut().find(|p| &p.name == owner)
            {
                param
            } else {
                return unsupported(decl, "a projected bound without a parameter owner");
            };
            // An intermediate projection may carry the next trait bound
            // on its declaration, instead of a separate where predicate.
            let position = owner
                .bounds
                .iter()
                .position(|b| b.r#trait == *r#trait && b.args == rest && b.indices.is_empty());
            let source = match position {
                Some(i) => &mut owner.bounds[i],
                None if nested.is_some() => {
                    owner.bounds.push(t::TraitRef {
                        r#trait: *r#trait,
                        args: rest.to_vec(),
                        indices: vec![],
                        bindings: vec![],
                    });
                    owner.bounds.last_mut().unwrap()
                }
                None => return unsupported(decl, "a projected bound without a direct owner bound"),
            };
            if !indices.is_empty() || source.bindings.iter().any(|(key, _)| key == name) {
                return unsupported(decl, "an indexed or already fixed projected bound");
            }
            source.bindings.push((name.clone(), id));
            let param = format!("$impl{}", aliases.len());
            let declared = match self.view.kind(projection) {
                Kind::Associated(tr, token, ..) => (self.sigs.traits.get(&tr))
                    .and_then(|t| t.associated.iter().find(|a| a.token == token)),
                _ => None,
            };
            let mut bounds = Vec::new();
            wheres.retain(|w| {
                if w.ty == id {
                    bounds.push(w.bound.clone());
                    false
                } else {
                    true
                }
            });
            type_params.push(t::TyParam {
                name: param.clone(),
                bounds,
                default: None,
                maybe_linear: declared.is_some_and(|a| !a.discard),
                maybe_local: declared.is_some_and(|a| !a.send),
                copy: copy.contains(&projection),
                logical: false,
                closed: false,
                maybe_foreign: false,
                r#const: false,
            });
            aliases.push((id, param));
        }
        Ok(aliases)
    }

    /// The type parameters in scope, each with the bounds whose receiver
    /// it is, in declaration order. `self_ty` is the type that the
    /// declaration is an implementation for, or a part of one.
    fn type_params(
        &mut self,
        decl: Node<'_>,
        generics: &[crate::items::Generic],
        bounds: &[crate::items::TraitApplication],
        self_ty: Option<crate::ty::Ty>,
        logical_ok: bool,
    ) -> R<(Vec<t::TyParam>, Vec<t::WhereBound>)> {
        let mut type_params = Vec::new();
        let mut wheres = Vec::new();
        // a generic's position among the type parameters
        let mut position = Vec::new();
        for (i, g) in generics.iter().enumerate() {
            // a logical parameter is not a type parameter: a function's
            // are locals, an opaque index (`k: Lifetime`) is an index of
            // any declaration (`types.logical.opaque`)
            if g.kind == GenericKind::Logical && (logical_ok || g.opaque_index.is_some()) {
                position.push(None);
                continue;
            }
            position.push(Some(type_params.len()));
            if g.kind == GenericKind::Logical {
                return unsupported(decl, "a declaration with a logical parameter");
            }
            if g.kind == GenericKind::Const && !g.counts {
                return unsupported(decl, "a const parameter of another type than `usize`");
            }
            let default = match self.sigs.default_of(self.file, g) {
                Some(ty) => Some(self.ty(decl, ty)?),
                None => None,
            };
            type_params.push(t::TyParam {
                name: param_name(generics, i),
                bounds: Vec::new(),
                default,
                maybe_linear: g.maybe_linear,
                maybe_local: g.maybe_local,
                copy: g.copy,
                logical: g.logical,
                closed: g.closed,
                maybe_foreign: self_ty
                    .is_some_and(|t| crate::objects::may_stand_for(self.sigs, t, i as u32)),
                r#const: g.kind == GenericKind::Const,
            });
        }
        for b in bounds {
            let Kind::Param(i) = self.view.kind(b.receiver) else {
                let ty = self.ty(decl, b.receiver)?;
                let bound = self.trait_ref(decl, b)?;
                wheres.push(t::WhereBound { ty, bound });
                continue;
            };
            let r = self.trait_ref(decl, b)?;
            let Some(tp) = position
                .get(i as usize)
                .copied()
                .flatten()
                .and_then(|p| type_params.get_mut(p))
            else {
                return unsupported(decl, "a bound on a parameter out of place");
            };
            tp.bounds.push(r);
        }
        Ok((type_params, wheres))
    }

    fn trait_ref(&mut self, at: Node<'_>, b: &crate::items::TraitApplication) -> R<t::TraitRef> {
        self.trait_ref_at(at, b, &[])
    }

    /// The typed bound `b`. Its arguments at the trait's opaque index
    /// parameters (`types.logical.opaque`) are its index terms: in place
    /// in `b`'s arguments when they hold every position, else `indices`
    /// (an implementation's head, whose arguments omit them).
    fn trait_ref_at(
        &mut self,
        at: Node<'_>,
        b: &crate::items::TraitApplication,
        indices: &[Ty],
    ) -> R<t::TraitRef> {
        let r#trait = self.path(item_path(self.resolved, self.sigs, b.interface));
        let generics = self
            .sigs
            .traits
            .get(&b.interface)
            .map_or(&[][..], |tr| &tr.generics[..]);
        let logical = generics
            .iter()
            .filter(|g| g.kind == GenericKind::Logical)
            .count();
        let (mut args, mut terms) = (Vec::new(), Vec::new());
        if logical > 0 && b.arguments.len() == generics.len() {
            for (g, &a) in generics.iter().zip(&b.arguments) {
                match (g.kind, g.opaque_index) {
                    (GenericKind::Logical, Some(o)) => terms.push(self.opaque_index_arg(at, a, o)?),
                    (GenericKind::Logical, None) => {
                        return unsupported(at, "a bound with a logical argument");
                    }
                    _ => args.push(self.ty(at, a)?),
                }
            }
        } else {
            args = self.ty_list(at, &b.arguments)?;
            if indices.len() != logical {
                return unsupported(at, "a bound with a logical argument");
            }
            for (g, &a) in generics
                .iter()
                .filter(|g| g.kind == GenericKind::Logical)
                .zip(indices)
            {
                let Some(o) = g.opaque_index else {
                    return unsupported(at, "a bound with a logical argument");
                };
                terms.push(self.opaque_index_arg(at, a, o)?);
            }
        }
        // the bindings written on this bound: equalities whose projection
        // is a member of its trait at its receiver and arguments
        let mut bindings = Vec::new();
        for q in self.equalities {
            let Kind::Associated(item, member, l, _) = self.view.kind(q.projection) else {
                continue;
            };
            let parts = self.view.list(l);
            if item != b.interface
                || parts.first() != Some(&b.receiver)
                || parts[1..] != b.arguments[..]
            {
                continue;
            }
            let file = self
                .resolved
                .world
                .file(self.resolved.world.item(item).file);
            let name = file.parsed.tree.node(member).text(&file.text).to_string();
            if bindings.iter().any(|(n, _)| *n == name) {
                continue;
            }
            bindings.push((name, self.ty(at, q.value)?));
        }
        Ok(t::TraitRef {
            r#trait,
            args,
            indices: terms,
            bindings,
        })
    }

    /// What meets each of a declaration's `bounds`, given in their order,
    /// as its typed tree lists them: by type parameter, the `projected`
    /// types a function's bounds are on after those it declares (the first
    /// `of_impl` of them after the `inherited` parameters), and each
    /// parameter's in the order written (`Self::type_params`). A `where`
    /// clause can bound an earlier parameter after a later one.
    fn impl_refs<'c>(
        &mut self,
        at: Node<'_>,
        bounds: &[crate::items::TraitApplication],
        projected: &[Ty],
        (inherited, of_impl): (usize, usize),
        met: impl ExactSizeIterator<Item = &'c CallImpl>,
    ) -> R<Vec<t::ImplRef>> {
        if met.len() != bounds.len() {
            return unsupported(at, "a requirement met by none of the bounds declared");
        }
        let mut order: Vec<_> = bounds.iter().zip(met).collect();
        order.sort_by_key(|(b, _)| match self.view.kind(b.receiver) {
            Kind::Param(i) => (if (i as usize) < inherited { 0 } else { 2 }, i as usize),
            _ => {
                let at = projected
                    .iter()
                    .position(|p| *p == b.receiver)
                    .unwrap_or(projected.len());
                (if at < of_impl { 1 } else { 3 }, at)
            }
        });
        order
            .into_iter()
            .map(|(_, c)| self.impl_ref(at, c))
            .collect()
    }

    /// What meets each bound of an associated type, as
    /// [`crate::founded::assoc_evidence`] found it.
    fn trait_mets(
        &mut self,
        at: Node<'_>,
        met: &[crate::founded::AssocMet],
    ) -> R<Vec<t::TraitMet>> {
        met.iter()
            .map(|(interface, found)| {
                let bound = self.path(item_path(self.resolved, self.sigs, *interface));
                let found = found.as_ref().map(|f| self.impl_ref(at, f)).transpose()?;
                Ok((bound, found))
            })
            .collect()
    }

    fn impl_ref(&mut self, at: Node<'_>, c: &CallImpl) -> R<t::ImplRef> {
        Ok(match c {
            CallImpl::Bound(b) => {
                let r = self.trait_ref(at, b)?;
                let receiver = self.ty(at, b.receiver)?;
                t::ImplRef::Bound(r, receiver)
            }
            CallImpl::Builtin { goal, nested } => {
                let elems = match self.view.kind(goal.receiver) {
                    // the `drop` of a type that is `Discard`
                    _ if Some(goal.interface) == self.sigs.drop_trait => vec![goal.receiver],
                    Kind::Tuple(elems) => self.view.list(elems).to_vec(),
                    _ => return unsupported(at, "a built-in implementation for no tuple"),
                };
                t::ImplRef::Builtin {
                    r#trait: self.path(item_path(self.resolved, self.sigs, goal.interface)),
                    elems: (elems.into_iter())
                        .map(|t| self.ty(at, t))
                        .collect::<R<_>>()?,
                    impls: (nested.iter())
                        .map(|c| self.impl_ref(at, c))
                        .collect::<R<_>>()?,
                }
            }
            CallImpl::Impl { id, args, nested } => {
                // an opaque index parameter's argument is a term
                let crate::items::ImplSig {
                    generics, bounds, ..
                } = &self.sigs.impls[id.0 as usize];
                let (mut types, mut indices) = (Vec::new(), Vec::new());
                for (i, &a) in args.iter().enumerate() {
                    match generics.get(i) {
                        Some(g) if g.kind == GenericKind::Logical && g.opaque_index.is_some() => {
                            let o = g.opaque_index.unwrap();
                            indices.push(self.opaque_index_arg(at, a, o)?);
                        }
                        // another logical parameter is fixed by the self
                        // type's indices, outside selection: elaboration
                        // reads it from the type selected at
                        // (`gen.impl.coherence`)
                        Some(g) if g.kind == GenericKind::Logical => {}
                        _ => types.push(self.ty(at, a)?),
                    }
                }
                let imp = &self.sigs.impls[id.0 as usize];
                let projections = crate::items::impl_projected(self.sigs, imp);
                t::ImplRef::Impl {
                    path: self.path(impl_path(self.resolved, self.sigs, *id)),
                    args: types,
                    indices,
                    impls: self.impl_refs(
                        at,
                        bounds,
                        &projections,
                        (generics.len(), projections.len()),
                        nested.iter(),
                    )?,
                }
            }
        })
    }

    /// The function a call at `n` calls, with every argument checking
    /// found for it.
    fn callee(&mut self, n: Node<'a>) -> R<(&'a FnSig, t::Callee)> {
        let (sig, callee) = self.any_callee(n)?;
        if sig.logic {
            return unsupported(n, "a call of a logic function");
        }
        Ok((sig, callee))
    }

    /// Whether the call at `n` is of a logic function.
    /// The call is of a logic fn that is a term or a proof: not of a
    /// permission step, which is called as a step, with its `needs` and
    /// `gives` (`fn.erase`).
    fn calls_logic_fn(&self, n: Node<'_>) -> bool {
        self.body.calls.get(&n.index()).is_some_and(|c| {
            let sig = &self.sigs.fns[c.function.0 as usize];
            sig.logic
        })
    }

    /// The call at `n`. Of a chain of steps, the one being written.
    fn call_at(&self, n: Node<'_>) -> Option<&'a crate::BodyCall> {
        let body = self.body;
        match self.earlier_step {
            Some((at, i)) if at == n.index() => body.chains.get(&at)?.get(i).map(|(c, _)| c),
            _ => body.calls.get(&n.index()),
        }
    }

    /// The function a call calls, a logic function included.
    fn any_callee(&mut self, n: Node<'a>) -> R<(&'a FnSig, t::Callee)> {
        let Some(call) = self.call_at(n) else {
            return unsupported(n, "a call the compiler could not resolve to a function");
        };
        let sig = &self.sigs.fns[call.function.0 as usize];
        let Some(found) = &call.impls else {
            return unsupported(
                n,
                "a call whose implementations the compiler could not find",
            );
        };
        let item = self.path(fn_path(self.resolved, self.sigs, call.function));
        // The private program gives all code handles the same opaque
        // representation. Mirror Program::add on calls to forwarding
        // helpers. The source checker already unified every index.
        if matches!(self.form, Some(macro_code::Form::Run(..)))
            && !sig.generics.is_empty()
            && matches!(
                self.sigs.macro_code.get(&(sig.file.0, sig.node)),
                Some(crate::templates::Code::Helper)
            )
        {
            if call.arguments.len() != sig.generics.len()
                || found.len() != sig.bounds.len()
                || !call.output_names.is_empty()
                || sig.generics.iter().any(|g| g.kind != GenericKind::Type)
            {
                return unsupported(
                    n,
                    "a code helper with mismatched evidence or additional arguments",
                );
            }
            return Ok((
                sig,
                t::Callee {
                    item,
                    outputs: vec![],
                    types: vec![],
                    logical: vec![],
                    impls: vec![],
                    agree: vec![],
                },
            ));
        }
        // Keep explicit logical arguments distinct from omitted ones.
        // Only the latter may be inferred from the actual parameters.
        let logical_at = |i: usize| {
            sig.generics
                .get(i)
                .is_some_and(|g| g.kind == GenericKind::Logical)
        };
        if call.arguments.len()
            != sig.generics.len() + crate::items::projected(self.sigs, sig).len()
            && sig.generics.iter().any(|g| g.kind == GenericKind::Logical)
        {
            return unsupported(n, "a call of a function with a logical parameter");
        }
        let mut types = Vec::new();
        let mut all = Vec::new();
        for (i, &a) in call.arguments.iter().enumerate() {
            if logical_at(i) {
                all.push(self.intern(t::Ty::Prop));
            } else {
                let ty = self.ty(n, a)?;
                types.push(ty);
                all.push(ty);
            }
        }
        let mut logical = Vec::new();
        let mut logical_at_generic = Vec::new();
        let free = self.free_generics(sig);
        for (i, g) in sig.generics.iter().enumerate() {
            if g.kind != GenericKind::Logical || free.contains(&i) {
                continue;
            }
            logical_at_generic.push(i);
            // an opaque index: the parameter in scope the call's types fix
            // it to, else a hole at its type
            if let Some(opaque) = g.opaque_index {
                let ty = self.opaque_ty(n, opaque)?;
                let known = match call.arguments.get(i) {
                    Some(&a) => self.index_expr(n, a).ok(),
                    None => None,
                };
                logical.push(known.unwrap_or(t::Expr {
                    node: t::NodeId(n.index()),
                    ty,
                    role: t::Role::Term,
                    kind: t::ExprKind::Hole,
                }));
                continue;
            }
            let Some(Some(lt)) = sig.logical_tys.get(i) else {
                return unsupported(n, "a call of a function with a logical index parameter");
            };
            let ty = self.ty_with(n, *lt, &all)?;
            if let Some(arg) = i
                .checked_sub(sig.inherited_generics)
                .and_then(|slot| {
                    crate::check::written_call_args(n)?
                        .children()
                        .filter(|child| !child.is_token())
                        .nth(slot)
                })
                .filter(|arg| arg.kind() != K::Hole)
            {
                logical.push(self.index_term(arg)?);
                continue;
            }
            // an argument checking fixed from the call's types: a logical
            // parameter in scope or a numeral (`types.param.index`)
            if let Some(&a) = call.arguments.get(i)
                && let Ok(known) = self.index_expr(n, a)
            {
                logical.push(known);
                continue;
            }
            logical.push(t::Expr {
                node: t::NodeId(n.index()),
                ty,
                role: if self.tys[ty.0 as usize] == t::Ty::Prop {
                    t::Role::Prop
                } else {
                    t::Role::Term
                },
                kind: t::ExprKind::Hole,
            });
        }
        let projected = crate::items::projected(self.sigs, sig);
        let of_impl = sig.owner.map_or(0, |id| {
            crate::items::impl_projected(self.sigs, &self.sigs.impls[id.0 as usize]).len()
        });
        let impls = self.impl_refs(
            n,
            &sig.bounds,
            &projected,
            (sig.inherited_generics, of_impl),
            found.iter(),
        )?;
        let mut agree = Vec::new();
        for &(param, generic, term) in &call.agreements {
            let Some(at) = logical_at_generic
                .iter()
                .position(|&g| g == generic as usize)
            else {
                return unsupported(n, "a call whose arguments find a parameter differently");
            };
            agree.push(t::Agreement {
                param,
                logical: at as u32,
                term: {
                    let node = self.resolved.world.file(self.file).parsed.tree.node(term);
                    self.term(node)?
                },
            });
        }
        let mut outputs = Vec::new();
        for (slot, g) in sig.permission_outputs() {
            let ty = match call.contract.get(slot) {
                Some(&ty) => self.ty(n, ty)?,
                None => self.ty_in(n, g.ty, Some(&types))?,
            };
            let local = if let Some((_, token)) =
                call.output_names.iter().find(|(i, _)| *i == g.position)
            {
                let name = self.node(*token);
                let mutable = self.written_mut(name);
                self.declare(name, name.text(self.text), ty, mutable)
            } else {
                self.declare(n, "_", ty, false)
            };
            outputs.push((
                g.position,
                t::Give {
                    local,
                    ty,
                    at_release: false,
                },
            ));
        }
        // A named proof takes its proposition from the instantiated
        // signature in Core. Do not evaluate the operands a second time.
        let mut names: Vec<(usize, Option<u32>)> = (call.output_names.iter())
            .map(|&(position, token)| (position, Some(token)))
            .collect();
        // and so does one that a `let` around a form with branches names
        if self.ends_a_named_form(n) {
            names.extend(self.given_proofs(sig).map(|position| (position, None)));
        }
        for (position, token) in names {
            if outputs.iter().any(|(slot, _)| *slot == position) {
                continue;
            }
            let (name, text) = match token {
                Some(token) => (self.node(token), self.node(token).text(self.text)),
                None => (n, "_"),
            };
            let ty = self.proof_from_callee(name);
            let local = self.declare(name, text, ty, false);
            outputs.push((
                position,
                t::Give {
                    local,
                    ty,
                    at_release: false,
                },
            ));
        }
        // the implementation's hidden parameters come after its own
        // parameters, before the function's (`Self::function`)
        if of_impl > 0 {
            let inherited = sig.generics[..sig.inherited_generics]
                .iter()
                .filter(|g| g.kind == GenericKind::Type)
                .count();
            let own = types.len() + of_impl - projected.len();
            types[inherited..own].rotate_right(of_impl);
        }
        Ok((
            sig,
            t::Callee {
                item,
                outputs,
                types,
                logical,
                impls,
                agree,
            },
        ))
    }

    /// The opaque logical parameters of `sig` that `ty`, a type of its
    /// contract, names outside any associated type.
    fn opaque_keys(&self, sig: &FnSig, ty: Ty, out: &mut Vec<usize>) {
        match self.view.kind(ty) {
            Kind::Param(i) => {
                let i = i as usize;
                if sig
                    .generics
                    .get(i)
                    .is_some_and(|g| g.opaque_index.is_some())
                {
                    out.push(i);
                }
            }
            Kind::Adt(_, l) | Kind::Tuple(l) | Kind::Std(_, l) => {
                for &t in self.view.list(l) {
                    self.opaque_keys(sig, t, out);
                }
            }
            Kind::Lent(t, _) => self.opaque_keys(sig, t, out),
            _ => {}
        }
    }

    /// What a call passes for each entry of the callee's `needs`
    /// (`fn.contract`): a hole for a proposition, a permission at its
    /// exact type.
    fn call_needs(&mut self, n: Node<'a>, sig: &'a FnSig, types: &[t::TyId]) -> R<Vec<t::Entry>> {
        let mut out = Vec::new();
        let givens = match self.givens.take() {
            Some((at, slots)) if at == n.index() => slots,
            other => {
                self.givens = other;
                Vec::new()
            }
        };
        let given = |i: usize| {
            givens
                .get(i)
                .copied()
                .flatten()
                .filter(|a: &Node<'a>| a.kind() != K::Hole)
        };
        // the opaque keys the call fixes: by the types of its arguments and
        // of the permissions it passes. Written generic arguments fix all.
        let all_fixed = crate::check::written_call_args(n).is_some();
        let mut fixed = self
            .body
            .call_input_indices
            .get(&n.index())
            .cloned()
            .unwrap_or_default();
        for (i, entry) in sig.needs.iter().enumerate() {
            if let Some(slot) = entry.permission
                && given(i).is_some()
            {
                self.opaque_keys(sig, sig.contract_tys[slot].ty, &mut fixed);
            }
        }
        for (i, entry) in sig.needs.iter().enumerate() {
            let written = given(i);
            if let Some(given) = written
                && entry.proof
            {
                out.push(t::Entry::Given(Box::new(self.expr(given)?)));
            } else if entry.proof {
                out.push(t::Entry::Hole);
            } else {
                let Some(slot) = entry.permission else {
                    return unsupported(n, "a permission the compiler could not type");
                };
                let e = &sig.contract_tys[slot];
                if matches!(self.view.kind(e.ty), Kind::Unknown | Kind::Error) {
                    return unsupported(n, "a permission the compiler could not type");
                }
                // the entry's type must be known before it is looked
                // for: an opaque key of the callee in it is fixed by what
                // the call passes, its result context or a written argument
                // (`fn.contract.determined`)
                let mut keys = Vec::new();
                self.opaque_keys(sig, e.ty, &mut keys);
                if !all_fixed && let Some(&key) = keys.iter().find(|key| !fixed.contains(key)) {
                    return Err(Unsupported {
                        node: n.index(),
                        what: "an undetermined key in a `needs` entry".into(),
                        problem: Some(SourceProblem::UndeterminedNeed(
                            sig.generics[key].name.to_string(),
                        )),
                    });
                }
                // Projected types are resolved in the caller's context.
                let ty = match self.call_at(n).and_then(|c| c.contract.get(slot)) {
                    Some(&ty) => self.ty(n, ty)?,
                    None => self.ty_in(n, e.ty, Some(types))?,
                };
                let explicit = written.and_then(|arg| self.permission_local(arg));
                out.push(match (written, explicit) {
                    (Some(arg), None) => t::Entry::Passed(Box::new(self.argument(arg, e.mode)?)),
                    _ => t::Entry::Perm {
                        ty,
                        explicit,
                        mode: mode(e.mode),
                    },
                });
            }
        }
        Ok(out)
    }

    /// The local that the written entry `arg` passes, by itself or by a
    /// borrow of it.
    fn permission_local(&self, arg: Node<'a>) -> Option<t::LocalId> {
        let mut place = arg;
        while matches!(self.plain(place), K::RefExpr | K::ParenExpr) {
            place = place.children().find(|c| !c.is_token())?;
        }
        let Some(Def::Local(local)) = self.def_of_path(place) else {
            return None;
        };
        self.local_index.get(&local.decl).copied()
    }

    /// An argument passed in mode `m`: by value, a move or a copy; by `&`
    /// or `&mut`, a borrow of the place written, with or without the `&`, or
    /// of the tuple of the places written (`values.place.tuple`).
    /// A borrowed value that is not a place is borrowed where it stands.
    fn argument(&mut self, a: Node<'a>, m: Mode) -> R<t::Expr> {
        if m == Mode::Val {
            return self.value(a);
        }
        if self.is_place_group(a) {
            return self.place_group(a, m);
        }
        let place = self.lent_place(a)?;
        let ty = place.ty;
        Ok(self.node_expr(
            a,
            ty,
            t::ExprKind::Borrow {
                mode: mode(m),
                place: Box::new(place),
            },
        ))
    }

    /// Whether the argument `a` is written as places, `(&a, &b)` or
    /// `Merged(&a, &b)`. No call gives a value of the type `Merged`.
    fn is_place_group(&self, a: Node<'_>) -> bool {
        crate::check::is_place_tuple(a) || a.kind() == K::CallExpr && self.is_merged(a)
    }

    /// Whether the type of the expression `n` is a `Merged`.
    fn is_merged(&self, n: Node<'_>) -> bool {
        self.body.exprs.get(&n.index()).is_some_and(|&ty| {
            let kind = match self.view.kind(ty) {
                Kind::Std(Std::Snap, of) => self.view.kind(self.view.list(of)[0]),
                kind => kind,
            };
            self.sigs.merged(kind)
        })
    }

    /// The places and proofs that `(&a, &b)` or `Merged(&mut a, &mut b)`
    /// lends, passed in mode `m`.
    fn place_group(&mut self, a: Node<'a>, m: Mode) -> R<t::Expr> {
        let merged = a.kind() == K::CallExpr;
        let raw = if merged {
            a.child(K::Args).map(exprs).unwrap_or_default()
        } else {
            exprs(a)
        };
        let mut parts = vec![];
        for part in raw {
            let ty = self.body.exprs.get(&part.index());
            let proof = ty.is_some_and(|&ty| self.view.kind(ty) == Kind::Proof);
            parts.push(if proof {
                self.value(part)?
            } else if self.is_place_group(part) {
                self.place_group(part, m)?
            } else {
                self.lent_place(part)?
            });
        }
        let kind = t::ExprKind::PlaceTuple {
            mode: mode(m),
            parts,
            merged,
        };
        let ty = self.value_type(a, &kind)?;
        Ok(self.node_expr(a, ty, kind))
    }

    /// The place an argument lends, written with or without its borrow.
    fn lent_place(&mut self, a: Node<'a>) -> R<t::Expr> {
        let inner = if a.kind() == K::RefExpr {
            a.children()
                .find(|c| !c.is_token())
                .ok_or_else(|| Unsupported::new(a.index(), "a borrow of nothing"))?
        } else {
            a
        };
        // Keep an explicit loan of an opened witness as a place
        // demand. An implicit receiver may instead evaluate a value.
        if a.kind() == K::RefExpr && self.witnessed_splice(inner) {
            let value = self.expr(inner)?;
            return Ok(match value.kind {
                t::ExprKind::Use { place, .. } => *place,
                _ => value,
            });
        }
        match self.read_place(inner)? {
            Some(place) => Ok(place),
            None => self.value(inner),
        }
    }

    /// The place that an index, a range, a length or a shared borrow reads:
    /// `n`, or, where `n` is a constant or a part of one, its place in the
    /// compiled program, so that reading one element of a table does not
    /// copy the table (`const.use`). `None` where `n` is another value.
    fn read_place(&mut self, n: Node<'a>) -> R<Option<t::Expr>> {
        if self.place_expr(n) {
            return self.expr(n).map(Some);
        }
        self.constant_place(n)
    }

    fn constant_place(&mut self, n: Node<'a>) -> R<Option<t::Expr>> {
        let kind = match n.kind() {
            K::ParenExpr => {
                return match n.children().find(|c| !c.is_token()) {
                    Some(inner) => self.constant_place(inner),
                    None => Ok(None),
                };
            }
            K::PathExpr if self.names_constant(n) => {
                let value = self.expr(n)?;
                // a number is no table, and a constant with parts that this
                // module does not see is made by a call
                if matches!(value.kind, t::ExprKind::Lit(_) | t::ExprKind::Call { .. }) {
                    return Ok(None);
                }
                t::ExprKind::Constant(Box::new(value))
            }
            K::FieldExpr => {
                let (base, field) = self.field_step(n)?;
                let Some(base) = self.constant_place(base)? else {
                    return Ok(None);
                };
                t::ExprKind::Field {
                    base: Box::new(base),
                    field,
                }
            }
            _ => return Ok(None),
        };
        let ty = self.expr_ty(n)?;
        Ok(Some(self.node_expr(n, ty, kind)))
    }

    /// Whether `n` is a constant, or a field of one.
    fn part_of_constant(&self, n: Node<'_>) -> bool {
        match n.kind() {
            K::PathExpr => self.names_constant(n),
            K::FieldExpr | K::ParenExpr => {
                self.base(n).is_some_and(|base| self.part_of_constant(base))
            }
            _ => false,
        }
    }

    /// Whether the path `n` names a constant: an item, or an
    /// implementation's.
    fn names_constant(&self, n: Node<'_>) -> bool {
        match self.variant_def(n) {
            Some(Def::Item(id)) => self.resolved.world.item(id).kind == ItemKind::Const,
            Some(Def::Member) => {
                let reader = crate::items::Reader::new(self.resolved);
                let cx = crate::constants::ConstCx::of_body(&reader, self.sigs);
                cx.member(self.file, n).is_some()
            }
            _ => false,
        }
    }

    /// The modes of a callee's arguments: `self` first when it is passed
    /// as one.
    fn modes(sig: &FnSig) -> Vec<Mode> {
        sig.receiver
            .map(|(m, _)| m)
            .into_iter()
            .chain(sig.params.iter().map(|p| p.mode))
            .collect()
    }

    // ---- statements and blocks ---------------------------------------

    /// After a diverging statement Core has no continuation in which to
    /// check evidence. Keep checking ordinary dead code, but never silently
    /// omit a proof. Nested declarations have their own bodies.
    fn unreachable_proof(&self, n: Node<'a>) -> Option<Node<'a>> {
        match n.kind() {
            k if proverb_syntax::identity::is_declaration(k) => return None,
            K::ProveExpr | K::UnfoldExpr | K::SnapExpr | K::ModelExpr => {
                return Some(n);
            }
            K::LetStmt if n.proof_annotation().is_some() => return Some(n),
            K::CallExpr | K::MethodCall if self.calls_logic_fn(n) => return Some(n),
            _ => {}
        }
        n.children()
            .filter(|child| !child.is_token())
            .find_map(|child| self.unreachable_proof(child))
    }

    /// Proof propositions live on expressions, not in the checker's bare
    /// Proof kind. Products and arrows can contain such types.
    fn needs_proposition(&self, ty: Ty) -> bool {
        match self.view.kind(ty) {
            Kind::Proof => true,
            Kind::Arrow(param, ret) => self.needs_proposition(param) || self.needs_proposition(ret),
            Kind::Tuple(parts) => self
                .view
                .list(parts)
                .iter()
                .any(|&part| self.needs_proposition(part)),
            _ => false,
        }
    }

    fn block(&mut self, n: Node<'a>) -> R<t::Block> {
        // The tail carries the propositions of any proof components.
        let proof = self
            .body
            .exprs
            .get(&n.index())
            .is_some_and(|&ty| self.needs_proposition(ty));
        let ty = if proof { None } else { Some(self.expr_ty(n)?) };
        let mut stmts = Vec::new();
        let mut tail = None;
        let parts: Vec<Node<'a>> = n.children().filter(|c| !c.is_token()).collect();
        let mut diverged = false;
        for (i, s) in parts.iter().enumerate() {
            if diverged && let Some(proof) = self.unreachable_proof(*s) {
                return unsupported(proof, "a proof statement in unreachable source");
            }
            let last = i + 1 == parts.len();
            match s.kind() {
                K::LetStmt => {
                    stmts.push(self.let_stmt(*s)?);
                    stmts.append(&mut self.continued);
                }
                K::ExprStmt => {
                    let Some(inner) = s.children().find(|c| !c.is_token()) else {
                        continue;
                    };
                    let semi = s.children().any(|c| c.kind() == K::Semi);
                    if last && !semi {
                        tail = Some(Box::new(if crate::check::generated_arm_block(n) {
                            self.arm_value(inner)?
                        } else {
                            self.value(inner)?
                        }));
                    } else {
                        stmts.push(t::Stmt::Expr(self.value(inner)?));
                    }
                }
                // a declaration in a block is a declaration of its own, with
                // a tree of its own; it runs nothing here (`mod.names.block`)
                K::FnItem
                | K::StructItem
                | K::EnumItem
                | K::UnionItem
                | K::TraitItem
                | K::ImplItem
                | K::TypeItem
                | K::ConstItem
                | K::StaticItem
                | K::PropItem
                | K::PermItem
                | K::UseItem => {}
                k if is_expr(k) && last => tail = Some(Box::new(self.value(*s)?)),
                k if is_expr(k) => stmts.push(t::Stmt::Expr(self.value(*s)?)),
                _ => return unsupported(*s, "this statement"),
            }
            if !self.logic && !diverged && !last {
                let value = match stmts.last() {
                    Some(t::Stmt::Expr(e) | t::Stmt::Let { init: Some(e), .. }) => Some(e),
                    _ => None,
                };
                diverged = value.is_some_and(|e| self.tys[e.ty.0 as usize] == t::Ty::Never);
            }
        }
        let ty = match (ty, &tail) {
            (Some(ty), _) => ty,
            (None, Some(tail)) => tail.ty,
            (None, None) => return unsupported(n, "a proof block with no final expression"),
        };
        // a `bool` block whose tail is coerced to a proposition is one
        // (`types.logical.bool`)
        let ty = if tail
            .as_ref()
            .is_some_and(|t| self.tys[t.ty.0 as usize] == t::Ty::Prop)
            && self.tys[ty.0 as usize] == t::Ty::Bool
        {
            self.intern(t::Ty::Prop)
        } else {
            ty
        };
        Ok(t::Block {
            node: t::NodeId(n.index()),
            ty,
            stmts,
            tail,
        })
    }

    fn let_stmt(&mut self, s: Node<'a>) -> R<t::Stmt> {
        let pattern = s
            .children()
            .find(|c| is_pattern(c.kind()))
            .ok_or_else(|| Unsupported::new(s.index(), "a `let` without a pattern"))?;
        // `let p = e else { .. }` (`ops.match.let-else`)
        let els = match s.child(K::Else) {
            Some(_) => {
                let Some(b) = s
                    .children()
                    .skip_while(|c| c.kind() != K::Else)
                    .find(|c| c.kind() == K::Block)
                else {
                    return unsupported(s, "`let .. else` with no block");
                };
                Some(b)
            }
            None => None,
        };
        let init = s
            .children()
            .skip_while(|c| c.kind() != K::Eq)
            .find(|c| !c.is_token());
        // `let r # (e) = loop gives(..) { .. };` names the loop's entries
        if let (Some(e), Some(list)) = (init, s.child(K::PermBinds))
            && matches!(e.kind(), K::LoopExpr | K::WhileExpr | K::ForExpr)
        {
            self.loop_binds = Some((e.index(), list));
        }
        // `let r # (e) = p(x);` names what the call through `p` gives
        if let (Some(e), Some(list)) = (init, s.child(K::PermBinds))
            && let call = crate::check::outermost_call(e)
            && self.pointer_callee(call).is_some()
        {
            self.pointer_binds = Some((call.index(), list));
        }
        let (pat, init) = if let Some(b) = els {
            let value =
                init.ok_or_else(|| Unsupported::new(b.index(), "a let-else without a value"))?;
            let (pat, value) = self.let_scrutinee(pattern, value)?;
            (pat, Some(value))
        } else {
            self.plain_let(s, pattern, init)?
        };
        if let Some(e) = &init {
            self.name_passed_on(e.node.0)?;
        }
        let els = match els {
            Some(b) => Some(self.block(b)?),
            None => None,
        };
        // `h: let p = e else { .. };` (`ops.match.named.let`)
        let name = match (s.child(K::Ident), &init) {
            (Some(h), Some(e)) => {
                let prop = {
                    let m = self.model_of(e)?;
                    self.arm_prop(t::NodeId(s.index()), m, &pat, None)?
                };
                Some(self.proof_local(h, prop))
            }
            _ => None,
        };
        Ok(t::Stmt::Let {
            pat,
            init,
            els,
            name,
        })
    }

    fn plain_let(
        &mut self,
        s: Node<'a>,
        pattern: Node<'a>,
        init: Option<Node<'a>>,
    ) -> R<(t::Pat, Option<t::Expr>)> {
        let init = match init {
            // `let p = &e`: `e`'s place, which `p` binds in `&` mode
            // (`values.alias`, `ops.pat.modes`)
            Some(e) if e.kind() == K::RefExpr => Some(self.borrowed_place(e)?),
            // A snapshot literal or a selection from a snapshot is a
            // logical term. There is no temporary runtime record to move.
            Some(e)
                if (e.kind() == K::StructExpr
                    && self.body.exprs.get(&e.index()).is_some_and(|&t| {
                        matches!(self.view.kind(t), Kind::Std(Std::Snap, _))
                    }))
                    || (e.kind() == K::FieldExpr
                        && crate::check::first_expr(e)
                            .and_then(|b| self.body.exprs.get(&b.index()))
                            .is_some_and(|&t| {
                                matches!(self.view.kind(t), Kind::Std(Std::Snap, _))
                            })) =>
            {
                Some(self.term(e)?)
            }
            Some(e) => Some(self.value(e)?),
            None => None,
        };
        // a proof local takes its type, with its proposition, from its
        // written type `@(P)` (a kept binding's template, `logic.kept`),
        // else from its initializer; `_` there proves the written `P`
        let written = s
            .children()
            .skip_while(|c| c.index() != pattern.index())
            .skip(1)
            .take_while(|c| c.kind() != K::Eq)
            .find(|c| c.kind().is_type_node())
            .map(Node::unparenthesized_type);
        let mut init = init;
        let proof = match written.filter(|w| w.kind() == K::ProofType) {
            Some(pt)
                if init.as_ref().is_none_or(|e| {
                    matches!(self.tys[e.ty.0 as usize], t::Ty::Never | t::Ty::Proof(_))
                }) =>
            {
                let ty = self.proof_ty(pt)?;
                if let Some(e) = init.as_mut().filter(|e| e.kind == t::ExprKind::Hole) {
                    e.ty = ty;
                }
                Some(ty)
            }
            _ => init
                .as_ref()
                .filter(|e| matches!(self.tys[e.ty.0 as usize], t::Ty::Proof(_)))
                .map(|e| e.ty),
        };
        let outer = std::mem::take(&mut self.moves);
        let mut pat = match proof {
            Some(ty) => self.proof_pattern(pattern, ty)?,
            None if pattern.kind() == K::TuplePat
                && let Some(value) = &init
                && let t::Ty::Tuple(parts) = &self.tys[value.ty.0 as usize]
                && parts
                    .iter()
                    .any(|p| matches!(self.tys[p.0 as usize], t::Ty::Proof(_))) =>
            {
                let parts = parts.clone();
                let subs = pattern
                    .children()
                    .filter(|c| is_pattern(c.kind()) || c.kind() == K::RestPat)
                    .collect::<Vec<_>>();
                let patterns = self.with_rest(pattern, &subs, parts.len(), &parts)?;
                t::Pat {
                    node: t::NodeId(pattern.index()),
                    ty: value.ty,
                    kind: t::PatKind::Tuple(patterns),
                }
            }
            None => self.pattern(pattern)?,
        };
        // A call whose result carries proofs: the annotation restates each
        // part on its own binding (below), and the call keeps its own type.
        let proof_result = init.as_ref().is_some_and(|value| {
            matches!(value.kind, t::ExprKind::Call { .. })
                && self.body.exprs.get(&value.node.0).is_some_and(|&raw| {
                    matches!(self.view.kind(raw), Kind::Tuple(items) if self
                        .view
                        .list(items)
                        .iter()
                        .any(|&ty| matches!(self.view.kind(ty), Kind::Proof)))
                })
        });
        // a tuple type whose components have names (`types.tuple.dependent`):
        // the value is built at it, and the pattern takes it apart at it
        if let Some(w) = written.filter(|w| logic::dependent_tuple(*w))
            && let Some(&raw) = self.body.pats.get(&pattern.index())
            && !(proof_result && w.child(K::Param).is_none())
        {
            let ty = self.written_ty(w, raw)?;
            pat.ty = ty;
            if let t::PatKind::Bind { local, .. } = pat.kind {
                self.locals[local.0 as usize].ty = ty;
            }
            if let (t::PatKind::Tuple(subs), t::Ty::Dependent { parts, .. }) =
                (&mut pat.kind, self.tys[ty.0 as usize].clone())
            {
                for (sub, part) in subs.iter_mut().zip(parts) {
                    if matches!(self.tys[part.0 as usize], t::Ty::Proof(_)) {
                        sub.ty = part;
                        if let t::PatKind::Bind { local, .. } = sub.kind {
                            self.locals[local.0 as usize].ty = part;
                        }
                    }
                }
            }
            if let Some(value) = &mut init {
                value.ty = ty;
            }
        }
        // A written permission retains its indices, and a pointer type the
        // propositions of its contract. A binding without an
        // annotation gets them from the checked source of the permission.
        if let Some(&raw) = self.body.pats.get(&pattern.index())
            && let t::PatKind::Bind { local, .. } = pat.kind
        {
            let indexed_record = matches!(self.view.kind(raw), Kind::Adt(item, _)
                if self.sigs.adts.get(&item).is_some_and(|a| !a.indices.is_empty()));
            let pointer = matches!(self.view.kind(raw), Kind::FnPtr(..));
            if let Some(w) = written
                && (indexed_record || pointer && self.has_proof_part(raw))
            {
                pat.ty = self.written_ty(w, raw)?;
                self.locals[local.0 as usize].ty = pat.ty;
                // A literal is constructed at its expected type. A move
                // or a call retains its own type for the equality check.
                if indexed_record
                    && let Some(value) = &mut init
                    && matches!(value.kind, t::ExprKind::Struct { .. })
                {
                    value.ty = pat.ty;
                }
            } else if indexed_record
                && let Some(value) = &init
                && matches!(&self.tys[value.ty.0 as usize], t::Ty::Adt { indices, .. } if !indices.is_empty())
            {
                pat.ty = value.ty;
                self.locals[local.0 as usize].ty = value.ty;
            }
        }
        // The compact tuple type omits proof propositions and share
        // indices. Preserve each written constraint on its own binding,
        // leaving the initializer's inferred types untouched.
        if let Some(w) = written.filter(|w| w.kind() == K::TupleType)
            && let Some(value) = &init
            && matches!(value.kind, t::ExprKind::Call { .. })
            && let t::PatKind::Tuple(parts) = &mut pat.kind
            && let Some(&raw) = self.body.exprs.get(&value.node.0)
            && let Kind::Tuple(items) = self.view.kind(raw)
            && self
                .view
                .list(items)
                .iter()
                .any(|&ty| matches!(self.view.kind(ty), Kind::Proof))
        {
            pat.ty = self.written_ty(w, raw)?;
            let types = match &self.tys[pat.ty.0 as usize] {
                t::Ty::Tuple(types) => types.clone(),
                // proofs beside run-time parts, with no names among them:
                // each part restates one binding's type, so the pattern
                // splits the call's result as a plain tuple of them
                t::Ty::Dependent { parts, names } if names.iter().all(Option::is_none) => {
                    let parts = parts.clone();
                    pat.ty = self.intern(t::Ty::Tuple(parts.clone()));
                    parts
                }
                _ => return unsupported(w, "a non-tuple annotation on a tuple result"),
            };
            if types.len() != parts.len() {
                return unsupported(w, "an incomplete tuple annotation");
            }
            for (part, ty) in parts.iter_mut().zip(types) {
                if let t::PatKind::Bind { local, .. } = part.kind {
                    part.ty = ty;
                    self.locals[local.0 as usize].ty = ty;
                }
            }
        }
        // Like a refutable let, a pattern binding only Copy parts
        // leaves its source place whole. Moving an opaque linear owner
        // to a temporary here would lose its Discard obligation.
        if !self.moves
            && let Some(value) = &mut init
            && let t::ExprKind::Use {
                mode: t::UseMode::Move,
                place,
            } = &value.kind
            && let t::ExprKind::Local(id) = place.kind
            && self.locals[id.0 as usize].opaque_linear
        {
            *value = (**place).clone();
        }
        self.moves = outer;
        Ok((pat, init))
    }

    // ---- patterns ----------------------------------------------------

    fn pattern(&mut self, p: Node<'a>) -> R<t::Pat> {
        if p.kind() == K::ParenPat {
            return match p.children().find(|c| is_pattern(c.kind())) {
                Some(inner) => self.pattern(inner),
                None => unsupported(p, "empty brackets in a pattern"),
            };
        }
        let ty = match self.body.pats.get(&p.index()) {
            Some(&ty) => ty,
            None => return unsupported(p, "a pattern the compiler could not type"),
        };
        if self.view.kind(ty) == Kind::Proof
            && let Some(kind) = self.arm_pattern(p)?
        {
            let ty = self.proof_from_callee(p);
            return Ok(t::Pat {
                node: t::NodeId(p.index()),
                ty,
                kind,
            });
        }
        let pat_ty = self.ty(p, ty)?;
        let subs = |p: Node<'a>| -> Vec<Node<'a>> {
            p.children()
                .filter(|c| is_pattern(c.kind()) || c.kind() == K::RestPat)
                .collect()
        };
        let kind = match p.kind() {
            K::WildPat => t::PatKind::Wild,
            K::MacroPat => {
                use crate::items::{BoolPattern, Reader};
                match Reader::new(self.resolved).bool_pattern(self.file, p) {
                    Some(BoolPattern::Wild) => t::PatKind::Wild,
                    Some(BoolPattern::Literal(b)) => t::PatKind::Lit(t::Lit::Bool(b)),
                    None => return unsupported(p, "unresolved pattern macro"),
                }
            }
            K::IdentPat if p.child(K::Splice).is_some() => self.variable_pattern(p, pat_ty)?,
            K::IdentPat => {
                let name = p
                    .child(K::Ident)
                    .ok_or_else(|| Unsupported::new(p.index(), "a binding with no name"))?;
                match self.def_at(name) {
                    Some(Def::Variant(..)) => t::PatKind::Variant {
                        // an import may give it another name
                        variant: self.variant_of(p, ty)?.0,
                        fields: Vec::new(),
                    },
                    Some(Def::Item(id)) => t::PatKind::Lit(self.constant(p, id)?),
                    _ => self.binding(name, pat_ty)?,
                }
            }
            K::OrPat => {
                let alts = p
                    .children()
                    .filter(|c| is_pattern(c.kind()))
                    .map(|a| self.pattern(a))
                    .collect::<R<Vec<_>>>()?;
                t::PatKind::Or(alts)
            }
            // `x @ p` (`ops.pat.bind`)
            K::BindPat => {
                let parts: Vec<Node<'a>> = p.children().filter(|c| is_pattern(c.kind())).collect();
                let name = parts.first().and_then(|n| n.child(K::Ident));
                let (Some(name), Some(&sub)) = (name, parts.get(1)) else {
                    return unsupported(p, "a binding with no pattern after `@`");
                };
                if !matches!(self.def_at(name), None | Some(Def::Local(_))) {
                    return unsupported(p, "a proof named after its constructor");
                }
                let t::PatKind::Bind { local, mode, .. } = self.binding(name, pat_ty)? else {
                    return unsupported(p, "a binding the compiler could not type");
                };
                t::PatKind::Bind {
                    local,
                    mode,
                    sub: Some(Box::new(self.pattern(sub)?)),
                }
            }
            K::RangePat => {
                let ends: Vec<Node<'a>> = p.children().filter(|c| is_pattern(c.kind())).collect();
                let inclusive = p.child(K::DotDotEq).is_some();
                let starts_open = p.children().next().is_some_and(|c| c.is_token());
                let (lo, hi) = match (starts_open, ends.as_slice()) {
                    (true, [hi]) => (None, Some(*hi)),
                    (false, [lo]) => (Some(*lo), None),
                    (false, [lo, hi]) => (Some(*lo), Some(*hi)),
                    _ => return unsupported(p, "a range with no ends"),
                };
                t::PatKind::Range {
                    lo: lo.map(|e| self.range_end(e)).transpose()?,
                    hi: hi.map(|e| self.range_end(e)).transpose()?,
                    inclusive,
                }
            }
            K::SlicePat => self.slice_pattern(p, pat_ty, &subs(p))?,
            K::LitPat => {
                let negated = p.child(K::Minus).is_some();
                let tok = p
                    .children()
                    .find(|c| c.kind() != K::Minus)
                    .ok_or_else(|| Unsupported::new(p.index(), "an empty literal"))?;
                t::PatKind::Lit(self.lit_token(p, tok, negated)?)
            }
            K::TuplePat => {
                let Kind::Tuple(l) = self.view.kind(ty) else {
                    return unsupported(p, "a tuple pattern of a value that is not a tuple");
                };
                let arity = self.view.list(l).len();
                t::PatKind::Tuple(self.with_rest(p, &subs(p), arity, &[])?)
            }
            // `Any::<S..>(p)`: a trait value taken apart
            K::TupleStructPat if matches!(self.view.kind(ty), Kind::Any(..)) => {
                let [sub] = subs(p)[..] else {
                    return unsupported(p, "a trait value pattern with other than one part");
                };
                let params = self
                    .body
                    .opened
                    .iter()
                    .zip(&self.opened)
                    .filter(|(o, _)| o.pattern == p.index())
                    .map(|(_, name)| name.clone())
                    .collect();
                t::PatKind::Any {
                    params,
                    sub: Box::new(self.pattern(sub)?),
                }
            }
            K::TupleStructPat
                if matches!(self.variant_def(p), Some(Def::Item(id))
                    if self.sigs.adts.get(&id).is_some_and(|a| a.tuple)) =>
            {
                // `Name(p, ..)`: a struct pattern by position
                let Kind::Adt(id, _) = self.view.kind(self.carrier(ty)) else {
                    return unsupported(p, "a struct pattern of a value that is not a struct");
                };
                let arity = self.sigs.adts[&id].fields.len();
                let parts = self.with_rest(p, &subs(p), arity, &[])?;
                t::PatKind::Struct {
                    fields: parts
                        .into_iter()
                        .enumerate()
                        .map(|(i, part)| (i.to_string(), part))
                        .collect(),
                    rest: false,
                }
            }
            K::TupleStructPat | K::PathPat => {
                let (name, arity) = self.variant_of(p, ty)?;
                let fields = if p.kind() == K::PathPat {
                    Vec::new()
                } else {
                    self.with_rest(p, &subs(p), arity, &[])?
                };
                t::PatKind::Variant {
                    variant: name,
                    fields,
                }
            }
            K::StructPat => {
                let carrier = self.view.kind(self.carrier(ty));
                let structural = matches!(self.form, Some(macro_code::Form::Quote(_)))
                    && matches!(carrier, Kind::Param(0))
                    && p.child(K::RestPat).is_some()
                    && p.child(K::FieldPat).is_none()
                    && (matches!(self.view.kind(ty), Kind::Param(0) | Kind::Std(Std::Snap, _))
                        || matches!(self.view.kind(ty), Kind::Associated(tr, _, _, _) if Some(tr) == self.sigs.model_trait));
                if !structural && !matches!(carrier, Kind::Adt(..)) {
                    return unsupported(p, "a struct pattern of a value that is not a struct");
                }
                let mut fields = Vec::new();
                for f in p.children().filter(|c| c.kind() == K::FieldPat) {
                    let name = f
                        .child(K::Ident)
                        .ok_or_else(|| Unsupported::new(f.index(), "a field with no name"))?;
                    let sub = match f.children().find(|c| is_pattern(c.kind())) {
                        // The declared field supplies the proposition after
                        // substitution of the actual sibling values, just as
                        // a call supplies its instantiated result proposition.
                        Some(sub)
                            if self
                                .body
                                .pats
                                .get(&sub.index())
                                .is_some_and(|&ty| self.view.kind(ty) == Kind::Proof) =>
                        {
                            let ty = self.proof_from_callee(sub);
                            self.proof_pattern(sub, ty)?
                        }
                        Some(sub) => self.pattern(sub)?,
                        None => {
                            // `name` alone binds the field to `name`
                            let Some(local) = self.body.locals.get(&name.index()).copied() else {
                                return unsupported(f, "a binding the compiler could not type");
                            };
                            let ty = if self.view.kind(local.ty) == Kind::Proof {
                                self.proof_from_callee(f)
                            } else {
                                self.ty(f, local.ty)?
                            };
                            t::Pat {
                                node: t::NodeId(f.index()),
                                ty,
                                kind: self.binding(name, ty)?,
                            }
                        }
                    };
                    fields.push((name.text(self.text).to_string(), sub));
                }
                t::PatKind::Struct {
                    fields,
                    rest: p.children().any(|c| c.kind() == K::RestPat),
                }
            }
            _ => return unsupported(p, "this pattern"),
        };
        Ok(t::Pat {
            node: t::NodeId(p.index()),
            ty: pat_ty,
            kind,
        })
    }

    fn variable_pattern(&mut self, p: Node<'a>, ty: t::TyId) -> R<t::PatKind> {
        let Some(macro_code::Form::Quote(q)) = self.form else {
            return unsupported(p, "a variable binding outside a template");
        };
        // The binding site, like a read, refers to a hole.
        // Placement allocates the actual local after its initializer.
        let site = p.child(K::Splice).unwrap();
        let Some(i) = q.splices.iter().position(|&at| at == site.index()) else {
            return unsupported(site, "a binding outside its own template");
        };
        self.locals[i].mutable = p.child(K::Mut).is_some();
        // In particular a proof takes its type from the initializer,
        // not the independent placeholder on the splice.
        self.locals[i].ty = ty;
        Ok(t::PatKind::Bind {
            local: t::LocalId(i as u32),
            mode: t::BindMode::ByValue,
            sub: None,
        })
    }

    /// A pattern binding a proof of type `ty`: a name or `_`,
    /// or an arm of its proposition.
    fn proof_pattern(&mut self, p: Node<'a>, ty: t::TyId) -> R<t::Pat> {
        if let Some(kind) = self.arm_pattern(p)? {
            return Ok(t::Pat {
                node: t::NodeId(p.index()),
                ty,
                kind,
            });
        }
        let kind = match p.kind() {
            K::WildPat => t::PatKind::Wild,
            K::IdentPat if p.child(K::Splice).is_some() => self.variable_pattern(p, ty)?,
            K::IdentPat => match p.child(K::Ident) {
                Some(name) if p.children().filter(|c| !c.is_token()).count() == 0 => {
                    self.binding(name, ty)?
                }
                _ => return unsupported(p, "this pattern for a proof"),
            },
            _ => return unsupported(p, "this pattern for a proof"),
        };
        Ok(t::Pat {
            node: t::NodeId(p.index()),
            ty,
            kind,
        })
    }

    /// A binding of a local, held as checking found.
    fn binding(&mut self, name: Node<'a>, ty: t::TyId) -> R<t::PatKind> {
        // a later alternative's name is the first's local (`ops.pat.or`)
        if let Some(Def::Local(l)) = self.def_at(name)
            && l.decl != name.index()
        {
            let (Some(&id), Some(local)) = (
                self.local_index.get(&l.decl),
                self.body.locals.get(&l.decl).copied(),
            ) else {
                return unsupported(name, "a binding the compiler could not type");
            };
            return Ok(t::PatKind::Bind {
                local: id,
                mode: match local.mode {
                    Mode::Val => t::BindMode::ByValue,
                    Mode::Shr => t::BindMode::ByRef,
                    Mode::Mut => t::BindMode::ByRefMut,
                },
                sub: None,
            });
        }
        let Some(local) = self.body.locals.get(&name.index()).copied() else {
            return unsupported(name, "a binding the compiler could not type");
        };
        if local.mode == Mode::Val && !self.is_copy(self.source_type(name.index(), local.ty)) {
            self.moves = true;
        }
        let id = self.declare(name, name.text(self.text), ty, local.mutable);
        Ok(t::PatKind::Bind {
            local: id,
            mode: match local.mode {
                Mode::Val => t::BindMode::ByValue,
                Mode::Shr => t::BindMode::ByRef,
                Mode::Mut => t::BindMode::ByRefMut,
            },
            sub: None,
        })
    }

    /// The value of a constant a pattern names (`ops.pat.const`).
    fn constant(&mut self, at: Node<'a>, id: ItemId) -> R<t::Lit> {
        let reader = crate::items::Reader::new(self.resolved);
        crate::constants::const_value(&reader, self.sigs, id)
            .ok()
            .and_then(|value| literal(&value))
            .ok_or_else(|| Unsupported::new(at.index(), "a constant whose value is not a literal"))
    }

    /// The value of a constant used at `at`, whose type is `ty`: each part
    /// takes the type it has there (`const.use`).
    fn constant_expr(
        &mut self,
        at: Node<'_>,
        value: &ConstValue,
        ty: Ty,
        scope: Option<&Application<'_>>,
    ) -> R<t::Expr> {
        // a type parameter of the declaration a part is written in
        if let (Kind::Param(i), Some(applied)) = (self.view.kind(ty), scope) {
            let i = i as usize;
            return self.constant_expr(at, value, applied.args[i], applied.outer);
        }
        let known = scope.map(|applied| applied.known.as_slice());
        let id = self.ty_in(at, ty, known)?;
        if self.static_text(at) {
            let ConstValue::Placed(target, None) = value else {
                return unsupported(at, "a static text address in macro code");
            };
            let ConstValue::Text(text) = target.as_ref() else {
                return unsupported(at, "a non-text value in a static text handle");
            };
            let kind = self.name_call(
                self.node(at.index()),
                macro_code::NameOp::Literal(text.clone()),
                vec![],
            )?;
            return Ok(self.node_expr(at, id, kind));
        }
        let wrong = || Unsupported::new(at.index(), "a constant of this type");
        let each = |e: &mut Self, values: &[ConstValue], types: &[Ty], scope| {
            if values.len() != types.len() {
                return Err(wrong());
            }
            values
                .iter()
                .zip(types)
                .map(|(v, t)| e.constant_expr(at, v, *t, scope))
                .collect::<R<Vec<_>>>()
        };
        let kind = match (value, self.view.kind(ty)) {
            (ConstValue::Tuple(values), Kind::Tuple(types)) => {
                let types = self.view.list(types).to_vec();
                t::ExprKind::Tuple(each(self, values, &types, scope)?)
            }
            (ConstValue::Array(values), Kind::Array(elem, _)) => {
                t::ExprKind::Array(each(self, values, &vec![elem; values.len()], scope)?)
            }
            (ConstValue::Repeat(value, _), Kind::Array(elem, _)) => {
                let t::Ty::Array { len, .. } = self.tys[id.0 as usize].clone() else {
                    return Err(wrong());
                };
                t::ExprKind::Repeat {
                    value: Box::new(self.constant_expr(at, value, elem, scope)?),
                    len,
                }
            }
            (ConstValue::Struct(_) | ConstValue::Variant(..), Kind::Adt(item, args)) => {
                let args = self.view.list(args).to_vec();
                let known = self.ty_list_in(at, &args, known)?;
                let applied = Application {
                    args,
                    known,
                    outer: scope,
                };
                let adt = &self.sigs.adts[&item];
                match value {
                    ConstValue::Variant(i, values) => {
                        let variant = &adt.variants[*i as usize];
                        t::ExprKind::Variant {
                            variant: variant.name.clone(),
                            fields: each(self, values, &variant.payload, Some(&applied))?,
                        }
                    }
                    ConstValue::Struct(values) => {
                        let mut fields = Vec::with_capacity(values.len());
                        for (name, v) in values {
                            let field = adt
                                .fields
                                .iter()
                                .find(|f| f.name == *name && !f.logical)
                                .ok_or_else(wrong)?;
                            let v = self.constant_expr(at, v, field.ty, Some(&applied))?;
                            fields.push((name.clone(), v));
                        }
                        t::ExprKind::Struct {
                            fields,
                            definition: None,
                            base: None,
                        }
                    }
                    _ => return Err(wrong()),
                }
            }
            (ConstValue::Text(text), Kind::Str) => t::ExprKind::Lit(t::Lit::Str(text.clone())),
            (
                ConstValue::Placed(_, len) | ConstValue::Static(_, len),
                Kind::Std(Std::Static, target),
            ) => {
                let target = self.view.list(target)[0];
                let to = self.handle_to(at, value, (target, *len), scope)?;
                t::ExprKind::Handle(Box::new(to))
            }
            _ => t::ExprKind::Lit(literal(value).ok_or_else(wrong)?),
        };
        Ok(self.node_expr(at, id, kind))
    }

    /// What the handle `value` leads to, a value of the type `target`, or
    /// an array of `len` elements where that is a slice
    /// (`types.static.form`).
    fn handle_to(
        &mut self,
        at: Node<'_>,
        value: &ConstValue,
        (target, len): (Ty, Option<u64>),
        scope: Option<&Application<'_>>,
    ) -> R<t::Expr> {
        let wrong = || Unsupported::new(at.index(), "a handle to this value");
        // a type parameter of the declaration that the handle is a part of
        if let (Kind::Param(i), Some(applied)) = (self.view.kind(target), scope) {
            let target = applied.args[i as usize];
            return self.handle_to(at, value, (target, len), applied.outer);
        }
        let known = scope.map(|applied| applied.known.as_slice());
        let (ty, elem) = match (self.view.kind(target), len) {
            (Kind::Slice(elem), Some(len)) => {
                let of = self.ty_in(at, elem, known)?;
                let array = t::Ty::Array {
                    elem: of,
                    len: t::LenKey::Lit(len),
                };
                (self.intern(array), Some(elem))
            }
            _ => (self.ty_in(at, target, known)?, None),
        };
        let value = match value {
            ConstValue::Static(id, _) => {
                let path = self.path(item_path(self.resolved, self.sigs, *id));
                return Ok(self.node_expr(at, ty, t::ExprKind::Static(path)));
            }
            ConstValue::Placed(value, _) => value,
            _ => return Err(wrong()),
        };
        let Some(elem) = elem else {
            return self.constant_expr(at, value, target, scope);
        };
        let kind = match &**value {
            ConstValue::Array(values) => t::ExprKind::Array(
                (values.iter())
                    .map(|v| self.constant_expr(at, v, elem, scope))
                    .collect::<R<_>>()?,
            ),
            ConstValue::Repeat(value, _) => {
                let t::Ty::Array { len, .. } = self.tys[ty.0 as usize].clone() else {
                    return Err(wrong());
                };
                t::ExprKind::Repeat {
                    value: Box::new(self.constant_expr(at, value, elem, scope)?),
                    len,
                }
            }
            _ => return Err(wrong()),
        };
        Ok(self.node_expr(at, ty, kind))
    }

    /// The handle that the expression `n` forms (`types.static.form`).
    fn static_handle(&mut self, n: Node<'a>) -> R<t::Expr> {
        let ty = self.body.exprs.get(&n.index()).copied();
        let ty = ty.ok_or_else(|| Unsupported::new(n.index(), "a handle of an unknown type"))?;
        let Kind::Std(Std::Static, target) = self.view.kind(ty) else {
            return unsupported(n, "a handle of another type");
        };
        let target = self.view.list(target)[0];
        let reader = crate::items::Reader::new(self.resolved);
        let within = crate::constants::Within {
            reader: &reader,
            sigs: self.sigs,
            local: self.view.local,
            owner: self.owner.map(|id| self.sigs.impls[id.0 as usize].place()),
        };
        match within.handle(self.file, n, target) {
            Ok(Some(value)) => self.constant_expr(n, &value, ty, None),
            _ => unsupported(n, "a handle to this value"),
        }
    }

    /// The use of the static `name` as the expression `n`: its place, or the
    /// call that lends it where it is a shared static (`static.shared`).
    fn static_use(&mut self, n: Node<'a>, name: t::PathId) -> R<t::ExprKind> {
        let place = t::ExprKind::Static(name);
        if !self.body.calls.contains_key(&n.index()) {
            return Ok(place);
        }
        let (sig, callee) = self.callee(n)?;
        let needs = self.call_needs(n, sig, &callee.types)?;
        let ty = self.expr_ty(n)?;
        let lent = t::ExprKind::Borrow {
            mode: t::Mode::Shr,
            place: Box::new(self.node_expr(n, ty, place)),
        };
        Ok(t::ExprKind::Call {
            callee,
            args: vec![self.node_expr(n, ty, lent)],
            needs,
        })
    }

    /// The use of a constant as the expression `n` (`const.use`): its
    /// value, or, where that has parts this module does not see, a call of
    /// the constant's function. A logical constant is always called
    /// (`const.logical`).
    fn constant_use(
        &mut self,
        n: Node<'a>,
        value: Result<ConstValue, crate::constants::NoValue>,
    ) -> R<t::ExprKind> {
        if !self.calls_logic_fn(n)
            && let Ok(value) = &value
        {
            if let Some(value) = literal(value) {
                return Ok(t::ExprKind::Lit(value));
            }
            if let Some(&ty) = self.body.exprs.get(&n.index())
                && self.sees(value, ty)
            {
                return Ok(self.constant_expr(n, value, ty, None)?.kind);
            }
        }
        if !self.body.calls.contains_key(&n.index()) {
            return unsupported(n, "a constant whose value is not known");
        }
        let (_, callee) = self.any_callee(n)?;
        Ok(t::ExprKind::Call {
            callee,
            args: Vec::new(),
            needs: Vec::new(),
        })
    }

    /// Whether this module sees every struct a constant of type `ty`
    /// builds (`perm.struct`).
    fn sees(&self, value: &ConstValue, ty: Ty) -> bool {
        let (values, types): (Vec<&ConstValue>, Vec<Ty>) = match (value, self.view.kind(ty)) {
            (ConstValue::Tuple(vs), Kind::Tuple(l)) => {
                (vs.iter().collect(), self.view.list(l).to_vec())
            }
            (ConstValue::Array(vs), Kind::Array(elem, _)) => {
                (vs.iter().collect(), vec![elem; vs.len()])
            }
            (ConstValue::Repeat(v, _), Kind::Array(elem, _)) => (vec![v], vec![elem]),
            (ConstValue::Variant(i, vs), Kind::Adt(item, _)) => (
                vs.iter().collect(),
                self.sigs.adts[&item].variants[*i as usize].payload.clone(),
            ),
            (ConstValue::Struct(fs), Kind::Adt(item, _)) => {
                let adt = &self.sigs.adts[&item];
                let world = &self.resolved.world;
                let here = &world.module(world.file(self.file).module).path;
                if sealed_scope(self.resolved, adt).is_some_and(|scope| !here.starts_with(scope)) {
                    return false;
                }
                let ty = |name: &str| adt.fields.iter().find(|f| f.name == name).map(|f| f.ty);
                fs.iter()
                    .filter_map(|(name, v)| Some((v, ty(name)?)))
                    .unzip()
            }
            // what a handle leads to is not built here
            (ConstValue::Placed(..) | ConstValue::Static(..), _) => return true,
            // a type parameter's value is not looked into
            _ => return literal(value).is_some(),
        };
        values.iter().zip(types).all(|(v, t)| self.sees(v, t))
    }

    /// An end of a range pattern: a literal or a constant.
    fn range_end(&mut self, e: Node<'a>) -> R<t::Lit> {
        match e.kind() {
            K::LitPat => {
                let negated = e.child(K::Minus).is_some();
                let Some(tok) = e.children().find(|c| c.kind() != K::Minus) else {
                    return unsupported(e, "an empty literal");
                };
                self.lit_token(e, tok, negated)
            }
            K::IdentPat | K::PathPat => {
                let name = e
                    .children()
                    .filter(|c| matches!(c.kind(), K::Ident | K::PathSeg))
                    .last();
                let tok = match name {
                    Some(n) if n.kind() == K::PathSeg => {
                        n.children().filter(|c| c.kind() == K::Ident).last()
                    }
                    other => other,
                };
                match tok.and_then(|t| self.def_at(t)) {
                    Some(Def::Item(id)) => self.constant(e, id),
                    _ => unsupported(e, "a range end that is not a constant"),
                }
            }
            _ => unsupported(e, "a range end that is not a literal or a constant"),
        }
    }

    /// `[p, .., q]` (`ops.pat.slice`): the parts before `..`, what `..`
    /// stands for (bound by `rest @ ..`, else a wildcard), the parts after.
    fn slice_pattern(&mut self, p: Node<'a>, ty: t::TyId, subs: &[Node<'a>]) -> R<t::PatKind> {
        let (elem, len) = match self.tys[ty.0 as usize].clone() {
            t::Ty::Array { elem, len } => (elem, Some(len)),
            t::Ty::Slice(elem) => (elem, None),
            _ => {
                return unsupported(
                    p,
                    "a slice pattern of a value that is not an array or slice",
                );
            }
        };
        let is_rest = |s: &Node<'_>| {
            s.kind() == K::RestPat
                || (s.kind() == K::BindPat && s.children().any(|c| c.kind() == K::RestPat))
        };
        let at = subs.iter().position(is_rest);
        let (before, after) = match at {
            Some(i) => (&subs[..i], &subs[i + 1..]),
            None => (subs, &subs[..0]),
        };
        let prefix = before
            .iter()
            .map(|s| self.pattern(*s))
            .collect::<R<Vec<_>>>()?;
        let suffix = after
            .iter()
            .map(|s| self.pattern(*s))
            .collect::<R<Vec<_>>>()?;
        let rest = match at.map(|i| subs[i]) {
            None => None,
            Some(r) => {
                let name = r
                    .children()
                    .find(|c| c.kind() == K::IdentPat)
                    .and_then(|n| n.child(K::Ident));
                let rest_ty = match (&name, len) {
                    (Some(n), _) => match self.body.locals.get(&n.index()).copied() {
                        Some(local) => self.ty(*n, local.ty)?,
                        None => return unsupported(r, "a binding the compiler could not type"),
                    },
                    (None, Some(t::LenKey::Lit(len))) => {
                        let written = (prefix.len() + suffix.len()) as u64;
                        self.intern(t::Ty::Array {
                            elem,
                            len: t::LenKey::Lit(len.saturating_sub(written)),
                        })
                    }
                    (None, Some(t::LenKey::Param(_))) => {
                        return unsupported(r, "`..` in an array of a length that is a parameter");
                    }
                    (None, None) => self.intern(t::Ty::Slice(elem)),
                };
                let kind = match name {
                    Some(n) => self.binding(n, rest_ty)?,
                    None => t::PatKind::Wild,
                };
                Some(Box::new(t::Pat {
                    node: t::NodeId(r.index()),
                    ty: rest_ty,
                    kind,
                }))
            }
        };
        Ok(t::PatKind::Slice {
            prefix,
            rest,
            suffix,
        })
    }

    /// The parts of a tuple or variant pattern of `arity` parts, with `..`
    /// written out as wildcards.
    fn with_rest(
        &mut self,
        p: Node<'a>,
        subs: &[Node<'a>],
        arity: usize,
        components: &[t::TyId],
    ) -> R<Vec<t::Pat>> {
        let rest = subs.iter().position(|s| s.kind() == K::RestPat);
        let written = subs.len() - usize::from(rest.is_some());
        if written > arity || (rest.is_none() && written != arity) {
            return unsupported(p, "a pattern with a different number of parts");
        }
        let mut out = Vec::with_capacity(arity);
        for (i, s) in subs.iter().enumerate() {
            if Some(i) == rest {
                for _ in 0..arity - written {
                    let ty = match components.get(out.len()) {
                        Some(&ty) => ty,
                        None => self.part_ty(p, out.len())?,
                    };
                    out.push(t::Pat {
                        node: t::NodeId(s.index()),
                        ty,
                        kind: t::PatKind::Wild,
                    });
                }
            } else if let Some(&ty) = components.get(out.len())
                && matches!(self.tys[ty.0 as usize], t::Ty::Proof(_))
            {
                out.push(self.proof_pattern(*s, ty)?);
            } else {
                out.push(self.pattern(*s)?);
            }
        }
        // a part `_` takes, once the type of a later part names it
        for part in &mut out {
            if part.kind == t::PatKind::Wild
                && let Some(&local) = self.local_index.get(&part.node.0)
            {
                part.kind = t::PatKind::Bind {
                    local,
                    mode: t::BindMode::ByValue,
                    sub: None,
                };
            }
        }
        Ok(out)
    }

    /// The type of the `i`th part of what tuple or variant pattern `p`
    /// takes apart.
    fn part_ty(&mut self, p: Node<'a>, i: usize) -> R<t::TyId> {
        let ty = self.body.pats[&p.index()];
        match self.view.kind(ty) {
            Kind::Tuple(l) => {
                let part = self.view.list(l)[i];
                self.ty(p, part)
            }
            Kind::Adt(id, l) if self.sigs.adts[&id].tuple => {
                let args = self.view.list(l).to_vec();
                let args = self.ty_list(p, &args)?;
                let field = self.sigs.adts[&id].fields[i].ty;
                self.ty_with(p, field, &args)
            }
            Kind::Adt(id, l) => {
                let Some(Def::Variant(_, v)) = self.variant_def(p) else {
                    return unsupported(p, "a pattern of a variant the compiler could not find");
                };
                let args = self.view.list(l).to_vec();
                let args = self.ty_list(p, &args)?;
                let payload = self.sigs.adts[&id].variants[v as usize].payload[i];
                self.ty_with(p, payload, &args)
            }
            _ => unsupported(p, "a pattern of a value that is not a tuple or enum"),
        }
    }

    /// The variant a variant pattern names, and how many values it holds.
    /// The type whose constructors a pattern of a `ty` value names:
    /// structural models and snapshots have the variants and fields of
    /// their runtime type (`types.logical.snapshot`).
    fn carrier(&self, ty: Ty) -> Ty {
        match self.view.kind(ty) {
            Kind::Associated(tr, _, args, _) if Some(tr) == self.sigs.model_trait => {
                self.view.list(args)[0]
            }
            Kind::Std(Std::Snap, args) => self.view.list(args)[0],
            _ => ty,
        }
    }

    fn variant_of(&mut self, p: Node<'a>, ty: Ty) -> R<(String, usize)> {
        let carrier = self.carrier(ty);
        let (Some(Def::Variant(id, v)), Kind::Adt(of, _)) =
            (self.variant_def(p), self.view.kind(carrier))
        else {
            return unsupported(p, "a pattern of a variant the compiler could not find");
        };
        if id != of {
            return unsupported(p, "a pattern of a variant of another type");
        }
        let variant = &self.sigs.adts[&id].variants[v as usize];
        Ok((variant.name.clone(), variant.payload.len()))
    }

    /// What the last name of a path pattern or path expression is.
    fn variant_def(&self, p: Node<'_>) -> Option<Def> {
        let last = p
            .children()
            .take_while(|c| !matches!(c.kind(), K::LParen | K::LBrace))
            .filter(|c| {
                matches!(
                    c.kind(),
                    K::Ident | K::SelfUpper | K::SelfLower | K::PathSeg
                )
            })
            .last()?;
        let tok = if last.kind() == K::PathSeg {
            last.children()
                .filter(|c| matches!(c.kind(), K::Ident | K::SelfUpper | K::SelfLower))
                .last()?
        } else {
            last
        };
        self.def_at(tok)
    }

    /// The variant `v` of the enum `id`, that `n` builds. An arm of a
    /// proposition is none: it builds a proof only with an `@`
    /// (`logic.prop.build`), and the tree of a program with that error is
    /// still asked for.
    fn enum_variant(
        &self,
        n: Node<'_>,
        id: proverb_resolve::ItemId,
        v: u32,
    ) -> R<&'a crate::items::VariantSig> {
        match self.sigs.adts.get(&id) {
            Some(adt) => Ok(&adt.variants[v as usize]),
            None => unsupported(n, "an arm of a proposition without its proof"),
        }
    }

    /// What resolution found the name at this token to be.
    /// The logical generics of `f`'s inherent `impl` that its signature never
    /// names, as `prior` and `old` for `Share::create` in `impl<C, prior,
    /// old> Share<C, prior, old>`: no parameter of `f`, since no call could
    /// give them (`types.param.index`).
    fn free_generics(&self, f: &FnSig) -> Vec<usize> {
        let inherited = &f.generics[..f.inherited_generics.min(f.generics.len())];
        // a trait's member takes what its `impl` binds whether it names it or
        // not: a call gives it by the `impl` selected (`core.check.trait`)
        let of_trait = (f.owner).is_some_and(|i| self.sigs.impls[i.0 as usize].interface.is_some());
        if of_trait || !inherited.iter().any(|g| g.kind == GenericKind::Logical) {
            return Vec::new();
        }
        // A call of a trait's member gives them all: `Self` is part of it,
        // as in `<Arena<k, page, room> as Allocator>::id()`.
        if f.owner
            .is_some_and(|owner| self.sigs.impls[owner.0 as usize].interface.is_some())
        {
            return Vec::new();
        }
        let file = self.resolved.world.file(f.file);
        let decl = file.parsed.tree.node(f.node);
        let uses = &self.resolved.files[f.file.0 as usize].uses;
        // every name the signature uses, the body left out
        let body = decl.child(K::Block);
        let in_signature = |at: u32| {
            at >= decl.index()
                && at < decl.end_index()
                && body.is_none_or(|b| at < b.index() || at >= b.end_index())
        };
        // `Self` or a receiver names every generic of the `impl`'s type
        if f.receiver.is_some()
            || (decl.index()..decl.end_index())
                .filter(|&at| in_signature(at))
                .any(|at| file.parsed.tree.node(at).kind() == K::SelfUpper)
        {
            return Vec::new();
        }
        let named: Vec<u32> = uses
            .iter()
            .filter(|u| in_signature(u.at))
            .filter_map(|u| match u.def {
                Def::Local(l) => Some(l.decl),
                _ => None,
            })
            .collect();
        inherited
            .iter()
            .enumerate()
            .filter(|(_, g)| g.kind == GenericKind::Logical && !named.contains(&g.decl))
            .map(|(i, _)| i)
            .collect()
    }

    fn def_at(&self, tok: Node<'_>) -> Option<Def> {
        self.resolved.files[self.file.0 as usize]
            .uses
            .def(tok.index())
    }

    // ---- expressions -------------------------------------------------

    /// The term `n` stands for where a number of the logic is expected: a
    /// run-time value is read as its model, and a `Nat` where an `Int` is
    /// due is that `Int` (`types.logical.model.structural`).
    fn logic_number(&mut self, n: Node<'a>) -> R<t::Expr> {
        let e = self.term(n)?;
        if self.body.to_int.binary_search(&n.index()).is_err() {
            return Ok(e);
        }
        Ok(t::Expr {
            node: e.node,
            ty: self.intern(t::Ty::IntLogic),
            role: t::Role::Term,
            kind: t::ExprKind::ToInt(Box::new(e)),
        })
    }

    /// During template export the parameter's typed read marks a splice.
    /// Placement substitutes the argument's code at that read.
    fn template_code(n: Node<'a>) -> Option<Node<'a>> {
        matches!(n.kind(), K::TemplateExpr | K::Splice)
            .then(|| n.children().find(|c| !c.is_token()))
            .flatten()
    }

    fn macro_use(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let (sig, mut callee) = self.callee(n)?;
        let (constants, rest, options) = match self.sigs.macro_code.get(&(sig.file.0, sig.node)) {
            Some(crate::templates::Code::Entry {
                constants,
                rest,
                options,
                ..
            }) => (constants.as_slice(), *rest, *options),
            _ => (&[][..], None, None),
        };
        let mut args = n
            .children()
            .filter(|c| !c.is_token() && c.kind() != K::MacroOption)
            .skip(1)
            .enumerate()
            .map(|(i, a)| {
                let formal = rest.map_or(i, |first| i.min(first));
                // A name is the literal text itself. An ordinary value
                // read would move from the string place before expansion.
                if constants.binary_search(&formal).is_ok()
                    && matches!(self.view.kind(sig.params[formal].ty), Kind::Str)
                    && a.kind() == K::Lit
                {
                    return self.expr(a);
                }
                if a.kind() != K::Lit && constants.binary_search(&formal).is_ok() {
                    let reader = crate::items::Reader::new(self.resolved);
                    let ty = sig.params[formal].ty;
                    let Ok(value) =
                        crate::constants::macro_scalar(&reader, self.sigs, self.file, a, ty)
                    else {
                        return unsupported(a, "a macro constant with no known value");
                    };
                    return self.constant_expr(a, &value, ty, None);
                }
                if sig
                    .params
                    .get(formal)
                    .is_some_and(|p| self.view.kind(p.ty) == Kind::Prop)
                {
                    let was = std::mem::replace(&mut self.logic, true);
                    let term = self.prop(a);
                    self.logic = was;
                    term
                } else {
                    self.value(a)
                }
            })
            .collect::<R<Vec<_>>>()?;
        if let Some(record) = options {
            let Some(last) = sig.params.last() else {
                return unsupported(n, "missing option record");
            };
            args.push(self.macro_options(n, record, last.ty)?);
        }
        let named = usize::from(options.is_some());
        if rest.map_or(args.len() != sig.params.len(), |first| {
            args.len() < first + named || first + 1 + named != sig.params.len()
        }) {
            return unsupported(n, "a use with a different number of arguments");
        }
        let needs = self.call_needs(n, sig, &callee.types)?;
        self.argument_witnesses(n, &args, &mut callee)?;
        Ok(t::ExprKind::Call {
            callee,
            args,
            needs,
        })
    }

    /// Both method consumers require an evaluated value and the source
    /// of the chosen constructor in this revision.
    fn selected_implementation(
        &self,
        n: Node<'a>,
        producer: FnId,
        subject: ItemId,
    ) -> R<(u32, std::sync::Arc<macro_code::Implementation>)> {
        let sigs = self.sigs;
        let problem = |node, what| Unsupported {
            node,
            what,
            problem: Some(SourceProblem::MacroExpansion),
        };
        let (templates, counts) = self
            .placement
            .ok_or_else(|| problem(n.index(), "expected a checked declaring macro".into()))?;
        let path = fn_path(self.resolved, sigs, producer);
        let declaration = &sigs.adts[&subject];
        let value = templates
            .implementation(self.resolved, self.sigs, &path, declaration, counts)
            .map_err(|why| problem(n.index(), why.reason))?;
        let site = sigs
            .impl_site(producer, &value.constructor)
            .ok_or_else(|| {
                problem(
                    n.index(),
                    "implementation outside the reserved declaration".into(),
                )
            })?;
        Ok((site, value))
    }

    /// An expression read for its value: a place is read by a move or a
    /// copy.
    fn value(&mut self, n: Node<'a>) -> R<t::Expr> {
        if n.kind() == K::TemplateExpr
            && let Some(form @ macro_code::Form::Run(_)) = self.form
        {
            // A list has no distinguished first expression. Even an
            // empty iteration uses its typed list constructor.
            if n.parent().is_some_and(crate::templates::array_fill) {
                return self.staged(n, form, true);
            }
            if let Some(operand) = n.children().find(|n| n.kind().is_type_node()) {
                return self.type_quote(n, operand);
            }
            if self.sigs.impl_quote(self.file, n.index()).is_some() {
                return self.implementation_quote(n);
            }
            // An empty quote has no inner expression for template_code.
            // Its category has already been checked at the definition.
            if crate::templates::empty_quote(n) {
                return self.empty_fragments(n);
            }
            if self.fragment_list(n, "macros.generic") {
                return self.parameter_list(n);
            }
            if let Some(values) = self.entry_splices(n) {
                return self.join_entries(n, values, |emit, value| emit.value(value));
            }
            if let Some(members) = self.sigs.member_quote(self.file, n.index()) {
                return self.member_list(n, members);
            }
            if self.is_initializer_list(n) {
                return self.initializer_list(n);
            }
        }
        if n.kind() == K::FieldExpr
            && !self.parameter_view(n)
            && (self.view_projection(n, "macros.struct", "macros.const_array")
                || self.view_projection(n, "macros.enum", "macros.const_array")
                || self.view_projection(n, "macros.field", "macros.attrs"))
        {
            let base = crate::check::first_expr(n)
                .ok_or_else(|| Unsupported::new(n.index(), "missing struct view"))?;
            return self.value(base);
        }
        if let Some(code) = Self::template_code(n) {
            let Some(form) = self.form else {
                return self.value(code);
            };
            // A text hole denotes a literal place. In value position,
            // pass through the ordinary read below, just as for "abc".
            if !self.splice_of(n, "macros.name") {
                return self.staged(n, form, true);
            }
        }
        if let Some(at) = self.returns.iter().position(|&r| r == n.index()) {
            self.returns.swap_remove(at);
            let value = self.value(n)?;
            let never = self.intern(t::Ty::Never);
            if value.ty == never {
                return Ok(value);
            }
            return Ok(t::Expr {
                node: value.node,
                ty: never,
                role: t::Role::Runtime,
                kind: t::ExprKind::Return(Some(Box::new(value))),
            });
        }
        // parentheses change nothing of what stands in them
        if self.plain(n) == K::ParenExpr
            && let Some(inner) = n.children().find(|c| !c.is_token())
        {
            if self.element_splice(inner) {
                return self.expr(n);
            }
            // nor of the place that an accessor yields
            if self.yields.contains(&n.index()) {
                self.yields.insert(inner.index());
            }
            return self.value(inner);
        }
        if [&self.body.models, &self.body.to_int]
            .iter()
            .any(|read| read.binary_search(&n.index()).is_ok())
        {
            return self.logic_number(n);
        }
        // The accessor result already carries the borrow mode. Export
        // the yielded place, as for an accessor without an explicit &.
        if n.kind() == K::RefExpr
            && self.yields.contains(&n.index())
            && let Some(inner) = n.children().find(|c| !c.is_token())
        {
            // `&x # (p)` yields `x`, and gives `p` beside it
            if self.return_tails.contains(&inner.index()) {
                self.yields.insert(inner.index());
                return self.value(inner);
            }
            return self.expr(inner);
        }
        if self.return_tails.contains(&n.index()) {
            return self.giving(n);
        }
        // `v # (p)` ending a loop's `else` block: `v`, and the loop's
        // entries (`ops.loop.gives`)
        if let Some((at, gives)) = self.exit_tail
            && at == n.index()
        {
            self.exit_tail = None;
            self.exit_entries = self.exit_entries(n, gives)?;
            let Some(v) = n.children().find(|c| !c.is_token()) else {
                return unsupported(n, "`#` with no value");
            };
            return self.value(v);
        }
        // Reading an immutable text handle is the identity in the guest.
        // Only the resolved library primitive can produce this projection.
        if matches!(n.kind(), K::MethodCall | K::CallExpr)
            && self.source_text(n)
            && let Some(call) = self.body.calls.get(&n.index())
            && let sig = &self.sigs.fns[call.function.0 as usize]
            && let file = self.resolved.world.file(sig.file)
            && self.resolved.world.in_std(file.module)
            && proverb_resolve::lang_attr(file.parsed.tree.node(sig.node), &file.text).as_deref()
                == Some("mem.static_get")
            && let Some(operands) = if n.kind() == K::MethodCall {
                Some(n)
            } else {
                n.child(K::Args)
            }
            && let Some(base) = operands.children().find(|c| is_expr(c.kind()))
            && self.static_text(base)
        {
            return self.value(base);
        }
        let e = self.expr(n)?;
        // a proof is not moved or copied, nor a proposition: each is a term;
        // nor is the place an accessor yields. A logical index reads
        // an element from a list or a snapshot, even at a return site.
        // It has no runtime place from which to move a value.
        if self.yields.contains(&n.index())
            || (self.logic && n.kind() == K::IndexExpr && matches!(e.role, t::Role::Term))
            || !self.place_expr(n)
            || matches!(e.role, t::Role::Proof | t::Role::Prop)
        {
            return Ok(e);
        }
        let ty = self.body.exprs.get(&n.index()).copied();
        let copy = ty.is_some_and(|ty| self.is_copy(self.source_type(n.index(), ty)));
        if !copy && matches!(self.form, Some(macro_code::Form::Quote(_))) {
            self.note_field_move(self.node(e.node.0))?;
        }
        Ok(t::Expr {
            node: e.node,
            ty: e.ty,
            role: t::Role::Runtime,
            kind: t::ExprKind::Use {
                mode: if copy {
                    t::UseMode::Copy
                } else {
                    t::UseMode::Move
                },
                place: Box::new(e),
            },
        })
    }

    fn element_base(&self, n: Node<'_>) -> Option<Node<'a>> {
        let &(crate::BuiltinOp::Element, receiver) = self.body.builtins.get(&n.index())? else {
            return None;
        };
        Some(self.led(n, self.node(receiver)))
    }

    /// What the dot or the brackets of `n` are on: `base`, or the step from
    /// it that they leave out, by its token (`ops.deref.dot`,
    /// `ops.deref.index`).
    fn led(&self, n: Node<'_>, base: Node<'a>) -> Node<'a> {
        let site = crate::check::deref::step_site(n).index();
        if site != n.index() && self.body.calls.contains_key(&site) {
            self.node(site)
        } else {
            base
        }
    }

    /// What `n`, a field, an index, a step or parentheses, is a part of.
    fn base(&self, n: Node<'_>) -> Option<Node<'a>> {
        let base = n.children().find(|c| !c.is_token())?;
        Some(self.led(n, self.node(base.index())))
    }

    /// `x.*`, or the step that the dot or the bracket `n` leaves out: a
    /// call that yields the place `x` leads to (`ops.deref`).
    fn step(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let from = if n.is_token() { n.parent() } else { Some(n) };
        let base = from.and_then(|from| from.children().find(|c| !c.is_token()));
        let Some(base) = base else {
            return unsupported(n, "a step from nothing");
        };
        let chain = self.body.chains.get(&n.index());
        let Some(chain) = chain else {
            let call = self.operator_member_call(n, &[base])?;
            let ty = self.expr_ty(n)?;
            return Ok(t::ExprKind::Deref(Box::new(self.node_expr(n, ty, call))));
        };
        let mut from = None;
        for (i, &(_, to)) in chain.iter().enumerate() {
            self.earlier_step = Some((n.index(), i));
            let made = self.any_callee(n);
            self.earlier_step = None;
            let (sig, callee) = made?;
            let args = vec![self.step_from(n, base, from, sig)?];
            self.earlier_step = Some((n.index(), i));
            let needs = self.call_needs(n, sig, &callee.types);
            self.earlier_step = None;
            let needs = needs?;
            let call = t::ExprKind::Call {
                callee,
                args,
                needs,
            };
            let ty = self.ty(n, to)?;
            let call = Box::new(self.node_expr(n, ty, call));
            from = Some(self.node_expr(n, ty, t::ExprKind::Deref(call)));
        }
        let (sig, callee) = self.callee(n)?;
        let args = vec![self.step_from(n, base, from, sig)?];
        let needs = self.call_needs(n, sig, &callee.types)?;
        let call = t::ExprKind::Call {
            callee,
            args,
            needs,
        };
        let ty = self.expr_ty(n)?;
        Ok(t::ExprKind::Deref(Box::new(self.node_expr(n, ty, call))))
    }

    /// The argument of a step of the chain at `n`: the place `from` that the
    /// step before it yields, or `base` for the first.
    fn step_from(
        &mut self,
        n: Node<'a>,
        base: Node<'a>,
        from: Option<t::Expr>,
        sig: &FnSig,
    ) -> R<t::Expr> {
        let &[m] = Self::modes(sig).as_slice() else {
            return unsupported(n, "a step with other arguments");
        };
        let Some(place) = from else {
            return self.argument(base, m);
        };
        let (ty, mode) = (place.ty, mode(m));
        let place = Box::new(place);
        Ok(self.node_expr(n, ty, t::ExprKind::Borrow { mode, place }))
    }

    /// `n` without the parentheses around it, and without a `*` that makes
    /// no step: `*x` for a borrowed `x` is the value there, which the name
    /// stands for (`refs.value`).
    fn plain(&self, n: Node<'_>) -> K {
        match n.kind() {
            K::DerefExpr if !self.body.calls.contains_key(&n.index()) => K::ParenExpr,
            kind => kind,
        }
    }

    /// Whether the expression names a place.
    fn place_expr(&self, n: Node<'_>) -> bool {
        if self.body.handles.binary_search(&n.index()).is_ok() {
            return false;
        }
        match self.plain(n) {
            K::Splice => {
                self.variable_splice(n)
                    || self.splice_of(n, "macros.name")
                    || self.splice_of(n, "macros.payload")
            }
            K::Lit => {
                n.child(K::Str)
                    .is_some_and(|tok| crate::check::text_literal(tok.text(self.text)))
                    && !self.name_value(n)
            }
            K::PathExpr => {
                // a const parameter is a value, with no place
                matches!(self.def_of_path(n), Some(Def::Local(l)) if self.const_name(l.decl).is_none())
                    || matches!(self.variant_def(n), Some(Def::Item(id))
                    if self.resolved.world.item(id).kind == ItemKind::Static)
            }
            K::MethodCall if let Some(base) = self.element_base(n) => self.place_expr(base),
            K::FieldExpr
                if self.source_text(n)
                    || self.view_projection(n, "macros.struct", "macros.const_array")
                    || self.view_projection(n, "macros.enum", "macros.const_array")
                    || self.view_projection(n, "macros.field", "macros.attrs")
                    || self.view_projection(n, "macros.field", "macros.type")
                    || self.view_projection(n, "macros.struct", "macros.type")
                    || self.view_projection(n, "macros.binding", "macros.pattern")
                    || self.projected_name(n).is_some() =>
            {
                false
            }
            K::IndexExpr if self.guest_index(n) => false,
            // an element of a constant is read in place, and a whole
            // constant or a field of one is a value
            K::IndexExpr => self
                .base(n)
                .is_some_and(|base| self.place_expr(base) || self.part_of_constant(base)),
            K::FieldExpr | K::ParenExpr | K::ByExpr => {
                self.base(n).is_some_and(|base| self.place_expr(base))
            }
            // an accessor's result is a place (`fn.accessor`)
            _ => self.accessor_call(n),
        }
    }

    /// Whether `n` is an element of an array or slice that logical code
    /// names (`logic.index.list`). Run-time code indexes by a call.
    fn indexed_in_logic(&self, n: Node<'a>) -> bool {
        n.kind() == K::IndexExpr
            && !self.body.calls.contains_key(&n.index())
            && self
                .base(n)
                .and_then(|base| self.body.exprs.get(&base.index()))
                .is_some_and(|&ty| matches!(self.view.kind(ty), Kind::Array(..) | Kind::Slice(_)))
    }

    /// Whether `n` is a call of an accessor (`fn.accessor`).
    fn accessor_call(&self, n: Node<'_>) -> bool {
        // `f(..) # (h)`: the call, given its entries
        if n.kind() == K::WithPerms {
            return n
                .children()
                .find(|c| !c.is_token())
                .is_some_and(|c| self.accessor_call(c));
        }
        // and a step, written or left out before a dot or a bracket
        matches!(
            n.kind(),
            K::CallExpr | K::MethodCall | K::IndexExpr | K::DerefExpr | K::Dot | K::LBracket
        ) && self
            .body
            .calls
            .get(&n.index())
            .is_some_and(|c| self.sigs.fns[c.function.0 as usize].ret_mode != Mode::Val)
    }

    /// Whether `n` is a place reached through a call of an accessor that
    /// yields its result by `&mut` (`fn.accessor`), or a field or index
    /// of one.
    fn mutable_accessor_place(&self, n: Node<'_>) -> bool {
        match self.plain(n) {
            K::CallExpr | K::MethodCall | K::DerefExpr | K::Dot | K::LBracket => self
                .body
                .calls
                .get(&n.index())
                .is_some_and(|c| self.sigs.fns[c.function.0 as usize].ret_mode == Mode::Mut),
            K::FieldExpr | K::IndexExpr | K::ParenExpr | K::ByExpr => self
                .base(n)
                .is_some_and(|base| self.mutable_accessor_place(base)),
            _ => false,
        }
    }

    /// The self type `ty` of the implementation being emitted, when its
    /// header writes it as an indexed record (`impl<key: Key> Tr for
    /// Right(key)`): the record with those indices. Each index is one of
    /// the implementation's logical parameters, as for an opaque index.
    fn impl_self_ty(&mut self, at: Node<'_>, ty: Ty) -> R<Option<t::TyId>> {
        let Some(owner) = self.owner else {
            return Ok(None);
        };
        let (sigs, resolved) = (self.sigs, self.resolved);
        let imp = &sigs.impls[owner.0 as usize];
        let Kind::Adt(item, _) = self.view.kind(ty) else {
            return Ok(None);
        };
        if imp.self_ty != ty || sigs.adts.get(&item).is_none_or(|a| a.indices.is_empty()) {
            return Ok(None);
        }
        let header = resolved.world.file(imp.file).parsed.tree.node(imp.node);
        let Some(args) = header
            .children()
            .filter(|c| c.kind().is_type_node())
            .last()
            .and_then(|written| written.child(K::ValueArgs))
        else {
            return Ok(None);
        };
        let uses = &resolved.files[imp.file.0 as usize].uses;
        let mut locals = Vec::new();
        for arg in args.children().filter(|c| !c.is_token()) {
            let token = (arg.kind() == K::PathExpr)
                .then(|| self.def_of_path_in(arg, uses))
                .flatten();
            let Some(Def::Local(l)) = token else {
                return unsupported(at, "an implementation header index that is not a parameter");
            };
            let Some(&local) = self.local_index.get(&l.decl) else {
                return unsupported(at, "an index parameter out of place");
            };
            locals.push((arg.index(), local));
        }
        let id = self.ty(at, ty)?;
        let t::Ty::Adt {
            path,
            args,
            mut indices,
        } = self.tys[id.0 as usize].clone()
        else {
            return Ok(None);
        };
        for (node, local) in locals {
            indices.push(t::TermId(self.terms.len() as u32));
            self.terms.push(t::Expr {
                node: t::NodeId(node),
                ty: self.locals[local.0 as usize].ty,
                role: t::Role::Term,
                kind: t::ExprKind::Local(local),
            });
        }
        let id = self.intern(t::Ty::Adt {
            path,
            args,
            indices,
        });
        self.note_bounds(id, ty);
        Ok(Some(id))
    }

    fn def_of_path(&self, n: Node<'_>) -> Option<Def> {
        let uses = &self.resolved.files[self.file.0 as usize].uses;
        let binding = self.def_of_path_in(n, uses);
        if matches!(self.form, Some(macro_code::Form::Run(_))) {
            return crate::templates::operand(n, binding, |at| uses.def(at));
        }
        binding
    }

    /// What a one-segment path means, given its file's resolved names.
    fn def_of_path_in(&self, n: Node<'_>, uses: &proverb_resolve::Uses) -> Option<Def> {
        let segs: Vec<Node<'_>> = n.children().filter(|c| c.kind() == K::PathSeg).collect();
        if segs.len() != 1 {
            return None;
        }
        let tok = segs[0]
            .children()
            .find(|c| matches!(c.kind(), K::Ident | K::SelfLower | K::SelfUpper))?;
        uses.def(tok.index())
    }

    fn node_expr(&mut self, n: Node<'_>, ty: t::TyId, kind: t::ExprKind) -> t::Expr {
        t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Runtime,
            kind,
        }
    }

    /// The base of the field expression `n`, and the field it names.
    fn field_step(&self, n: Node<'a>) -> R<(Node<'a>, String)> {
        let base = self
            .base(n)
            .ok_or_else(|| Unsupported::new(n.index(), "a field of nothing"))?;
        if let Some((subject, index)) = self.projected_field.and_then(|p| p.at(n.index()))
            && n.child(K::Splice).is_some()
        {
            return Ok((base, self.sigs.adts[&subject].fields[index].name.clone()));
        }
        // A selector has no spelling until placement. Its result type
        // names the captured field parameter. Source fields are nonempty.
        if matches!(self.form, Some(macro_code::Form::Quote(_)))
            && n.children()
                .skip_while(|c| c.kind() != K::Dot)
                .any(|c| c.kind() == K::Splice)
        {
            if !self.place_expr(base) {
                return unsupported(n, "a field selector requires a place");
            }
            return Ok((base, String::new()));
        }
        let field = n
            .children()
            .filter(|c| matches!(c.kind(), K::Ident | K::Int))
            .last()
            .ok_or_else(|| Unsupported::new(n.index(), "a field with no name"))?;
        let field = field.text(self.text);
        let field = if self.is_merged(base) {
            t::merged_side(field)
        } else {
            field
        };
        Ok((base, field.to_string()))
    }

    /// `n`, the field `field` of `base`, which is not a place
    /// (`values.place.fresh`). A path of fields is one read, so what lies on
    /// the way to the last is not moved out; parentheses end the path.
    fn fresh_field(&mut self, n: Node<'a>, base: Node<'a>, field: String) -> R<t::ExprKind> {
        let mut path = vec![field];
        let mut value = base;
        while value.kind() == K::FieldExpr {
            let (base, field) = self.field_step(value)?;
            path.push(field);
            value = base;
        }
        path.reverse();
        let copy = self
            .body
            .exprs
            .get(&n.index())
            .is_some_and(|&ty| self.is_copy(self.source_type(n.index(), ty)));
        Ok(t::ExprKind::FreshField {
            mode: if copy {
                t::UseMode::Copy
            } else {
                t::UseMode::Move
            },
            value: Box::new(self.value(value)?),
            path,
        })
    }

    /// The checker's bare Proof kind omits the proposition. Follow a
    /// projection through the written tuple type to keep each component's
    /// own proof, including when the tuple is forwarded to another call.
    fn evidence_place(&self, n: Node<'_>) -> Option<t::Expr> {
        let (ty, kind) = match self.plain(n) {
            K::PathExpr => {
                let Def::Local(l) = self.def_of_path(n)? else {
                    return None;
                };
                let id = *self.local_index.get(&l.decl)?;
                let ty = self.locals[id.0 as usize].ty;
                if !matches!(self.tys[ty.0 as usize], t::Ty::Tuple(_))
                    || !t::is_evidence(&self.tys, ty)
                {
                    return None;
                }
                (ty, t::ExprKind::Local(id))
            }
            K::FieldExpr => {
                let field = n.child(K::Int)?.text(self.text);
                let base = self.evidence_place(self.base(n)?)?;
                let t::Ty::Tuple(parts) = &self.tys[base.ty.0 as usize] else {
                    return None;
                };
                let ty = *parts.get(field.parse::<usize>().ok()?)?;
                (
                    ty,
                    t::ExprKind::Field {
                        base: Box::new(base),
                        field: field.into(),
                    },
                )
            }
            K::ParenExpr => return self.evidence_place(n.children().find(|c| !c.is_token())?),
            _ => return None,
        };
        Some(t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Proof,
            kind,
        })
    }

    pub(super) fn expr(&mut self, n: Node<'a>) -> R<t::Expr> {
        if let Some(code) = Self::template_code(n) {
            if let Some(form) = self.form {
                return self.staged(n, form, false);
            }
            return self.expr(code);
        }
        if self.body.handles.binary_search(&n.index()).is_ok() {
            return self.static_handle(n);
        }
        if (n.kind() == K::ClosureExpr && self.is_proof(n))
            || n.kind() == K::WitnessExpr
            || self.matches_proof(n)
        {
            let was = std::mem::replace(&mut self.logic, true);
            let e = self.term(n);
            self.logic = was;
            return e;
        }
        if matches!(n.kind(), K::FieldExpr | K::PathExpr)
            && self
                .body
                .exprs
                .get(&n.index())
                .is_some_and(|&ty| matches!(self.view.kind(ty), Kind::Tuple(_) | Kind::Proof))
            && let Some(expr) = self.evidence_place(n)
        {
            return Ok(expr);
        }
        if self.logic && !matches!(n.kind(), K::MatchExpr | K::IfExpr | K::Block) {
            return self.term(n);
        }
        // Logical constants and arrow lambdas in a runtime body are
        // terms. A runtime closure with a function pointer type is not.
        if (n.kind() == K::PathExpr && self.calls_logic_fn(n))
            || (n.kind() == K::ClosureExpr
                && self
                    .body
                    .exprs
                    .get(&n.index())
                    .is_some_and(|&ty| matches!(self.view.kind(ty), Kind::Arrow(..))))
        {
            let was = std::mem::replace(&mut self.logic, true);
            let term = self.term(n);
            self.logic = was;
            return term;
        }
        // a numeral or an operator of a type of the logic (`Nat`, `Int`,
        // `Prop`) has no run-time form: it is a term (`logic.classify`)
        if matches!(n.kind(), K::Lit | K::BinExpr | K::PrefixExpr | K::ParenExpr)
            && self.body.exprs.get(&n.index()).is_some_and(|&ty| {
                matches!(self.view.kind(ty), Kind::Nat | Kind::LogicInt | Kind::Prop)
            })
        {
            return self.term(n);
        }
        if n.kind() == K::WithPerms {
            return self.with_givens(n);
        }
        if n.kind() == K::Hole {
            return self.hole(n);
        }
        // a proof in a runtime body: its type names its proposition
        if matches!(n.kind(), K::ProveExpr | K::AssumeExpr) {
            return self.prove(n);
        }
        if n.kind() == K::UnfoldExpr {
            return self.unfold(n);
        }
        if n.kind() == K::PathExpr
            && self
                .body
                .exprs
                .get(&n.index())
                .is_some_and(|&ty| self.view.kind(ty) == Kind::Proof)
        {
            return self.term(n);
        }
        self.expr_inner(n)
    }

    fn field_offset(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let Some(t) = n.children().find(|c| crate::items::is_type_node(c.kind())) else {
            return unsupported(n, "an offset without a type");
        };
        let Some(field) = n
            .children()
            .skip_while(|c| c.kind() != K::Comma)
            .find(|c| matches!(c.kind(), K::Ident | K::Int))
        else {
            return unsupported(n, "an offset without a field");
        };
        let record = self.expr_ty(t)?;
        Ok(t::ExprKind::Lit(t::Lit::Offset {
            record,
            field: field.text(self.text).to_string(),
        }))
    }
    fn element_splice(&self, n: Node<'_>) -> bool {
        n.kind() == K::Splice
            && crate::check::first_expr(n).is_some_and(|v| self.fragment_list(v, "macros.elem"))
    }

    fn expr_inner(&mut self, n: Node<'a>) -> R<t::Expr> {
        let kind = match self.plain(n) {
            K::ParenExpr => {
                let inner = n
                    .children()
                    .find(|c| !c.is_token())
                    .ok_or_else(|| Unsupported::new(n.index(), "empty parentheses"))?;
                if self.element_splice(inner) {
                    t::ExprKind::Tuple(vec![self.value(inner)?])
                } else {
                    return self.expr(inner);
                }
            }
            K::Lit if self.name_value(n) => {
                let t::Lit::Str(text) = self.lit(n)? else {
                    return unsupported(n, "a name needs a string literal");
                };
                self.name_op(n, macro_code::NameOp::Literal(text), &[])?
            }
            K::Lit => match n.child(K::Float) {
                Some(tok) => self.float_literal(n, tok, false)?,
                None => t::ExprKind::Lit(self.lit(n)?),
            },
            K::PathExpr | K::PathType => match self.def_of_path(n) {
                Some(Def::Local(l)) => match self.local_index.get(&l.decl) {
                    Some(&id) => t::ExprKind::Local(id),
                    None => match self.const_name(l.decl) {
                        Some(name) => t::ExprKind::ConstParam(name),
                        None => return unsupported(n, "a name bound outside this function"),
                    },
                },
                // a function's address (`fn.pointer.from`): the use was
                // recorded as a call is
                _ if self.body.calls.contains_key(&n.index())
                    && self
                        .body
                        .exprs
                        .get(&n.index())
                        .is_some_and(|&t| matches!(self.view.kind(t), Kind::FnPtr(..))) =>
                {
                    let (sig, callee) = self.any_callee(n)?;
                    if !self.addressable(sig) {
                        return unsupported(
                            n,
                            "the address of a function that names one entry of several permissions",
                        );
                    }
                    t::ExprKind::FnItem(callee)
                }
                _ => match self.variant_def(n) {
                    Some(Def::Item(id))
                        if self.resolved.world.item(id).kind == ItemKind::Static =>
                    {
                        let name = self.path(item_path(self.resolved, self.sigs, id));
                        self.static_use(n, name)?
                    }
                    Some(Def::Item(id)) if self.resolved.world.item(id).kind == ItemKind::Const => {
                        let reader = crate::items::Reader::new(self.resolved);
                        let value = crate::constants::const_value(&reader, self.sigs, id);
                        self.constant_use(n, value)?
                    }
                    // `Type::NAME`: an implementation's constant
                    Some(Def::Member) => {
                        let reader = crate::items::Reader::new(self.resolved);
                        let cx = crate::constants::ConstCx::of_body(&reader, self.sigs);
                        let Some(constant) = cx.member(self.file, n) else {
                            return unsupported(n, "this name as a value");
                        };
                        let value = crate::constants::associated_value(cx, &constant);
                        self.constant_use(n, value)?
                    }
                    Some(Def::Variant(id, v)) => {
                        let variant = self.enum_variant(n, id, v)?;
                        if !variant.payload.is_empty() {
                            return unsupported(n, "a variant that holds values, as a function");
                        }
                        t::ExprKind::Variant {
                            variant: variant.name.clone(),
                            fields: Vec::new(),
                        }
                    }
                    _ => return unsupported(n, "this name as a value"),
                },
            },
            K::IndexExpr => {
                let mut parts = n.children().filter(|c| !c.is_token());
                let (Some(base), Some(index)) = (parts.next(), parts.next()) else {
                    return unsupported(n, "an index with a missing part");
                };
                let base = self.led(n, base);
                if let Some(macro_code::Form::Run(run)) = self.form
                    && self.guest_index(n)
                {
                    let args = vec![self.value(base)?, self.value(index)?];
                    self.array_call(run, n, base, macro_code::ArrayMethod::Index, args)?
                } else if index.kind() == K::RangeExpr {
                    self.index_range(n, base, index)?
                } else if self.indexed_in_logic(n) {
                    // the index is a term, not run-time code: checking
                    // recorded no call of `Index` (`logic.index.list`)
                    let was = std::mem::replace(&mut self.logic, true);
                    let index = self.term(index);
                    self.logic = was;
                    t::ExprKind::Index {
                        base: Box::new(self.expr(base)?),
                        index: Box::new(index?),
                        via: None,
                        proof: None,
                    }
                } else if self.projects_element(n) {
                    let (_, callee) = self.callee(n)?;
                    // The private evaluation closure does not contain runtime
                    // trait implementations. Require the same checked loan
                    // projection here before using a direct Core element.
                    let via = if matches!(
                        self.form,
                        Some(macro_code::Form::Run(_) | macro_code::Form::Shared)
                    ) {
                        self.check_guest_projection(n)?;
                        None
                    } else {
                        Some(callee)
                    };
                    self.element_place(n, base, index, via)?
                } else {
                    self.operator_member_call(n, &[base, index])?
                }
            }
            K::DerefExpr | K::Dot | K::LBracket => self.step(n)?,
            K::MatchExpr => {
                let kind = self.match_expr(n)?;
                self.branches_pass_on(n.index(), &kind);
                kind
            }
            K::OffsetExpr => self.field_offset(n)?,
            K::MatchesExpr => self.matches_form(n)?,
            K::FieldExpr if self.view_projection(n, "macros.binding", "macros.pattern") => {
                let base = crate::check::first_expr(n)
                    .ok_or_else(|| Unsupported::new(n.index(), "missing variant binding"))?;
                return self.value(base);
            }
            K::FieldExpr if self.view_projection(n, "macros.field", "macros.type") => {
                // The field origin carries its type without exposing its layout.
                return self.value(
                    crate::check::first_expr(n)
                        .ok_or_else(|| Unsupported::new(n.index(), "missing field view"))?,
                );
            }
            K::FieldExpr if self.view_projection(n, "macros.struct", "macros.type") => {
                return self.subject_index(n);
            }
            K::FieldExpr if let Some(op) = self.projected_name(n) => {
                let base = crate::check::first_expr(n)
                    .ok_or_else(|| Unsupported::new(n.index(), "missing declaration input"))?;
                self.name_op(n, op, &[base])?
            }
            K::FieldExpr if self.source_text(n) => {
                let base = crate::check::first_expr(n)
                    .ok_or_else(|| Unsupported::new(n.index(), "missing source operand"))?;
                if !matches!(self.body.exprs.get(&base.index()).map(|&t| self.view.kind(t)),
                    Some(Kind::Adt(id,_)) if self.resolved.world.lang_item("macros.expr")==Some(id))
                {
                    return unsupported(n, "expected a macro expression argument");
                }
                self.name_op(n, macro_code::NameOp::Source, &[base])?
            }
            K::FieldExpr => {
                let (base, field) = self.field_step(n)?;
                if self.place_expr(base) {
                    t::ExprKind::Field {
                        base: Box::new(self.expr(base)?),
                        field,
                    }
                } else {
                    self.fresh_field(n, base, field)?
                }
            }
            K::TupleExpr => {
                let parts = n
                    .children()
                    .filter(|c| !c.is_token())
                    .map(|c| self.value(c))
                    .collect::<R<Vec<_>>>()?;
                t::ExprKind::Tuple(parts)
            }
            K::ArrayExpr => {
                let elems = n
                    .children()
                    .filter(|c| !c.is_token())
                    .map(|c| self.value(c))
                    .collect::<R<Vec<_>>>()?;
                t::ExprKind::Array(elems)
            }
            K::RepeatExpr => {
                let value = n.children().find(|c| !c.is_token()).unwrap();
                let value = Box::new(self.value(value)?);
                let ty = self.expr_ty(n)?;
                let t::Ty::Array { len, .. } = self.tys[ty.0 as usize].clone() else {
                    return unsupported(n, "a repeated value of another type than an array");
                };
                t::ExprKind::Repeat { value, len }
            }
            K::Block => t::ExprKind::Block(self.passing_block(n)?),
            K::IfExpr => {
                let kind = self.if_expr(n)?;
                self.branches_pass_on(n.index(), &kind);
                kind
            }
            K::WhileExpr => {
                let Some((cond, body, els)) = n.conditional_parts() else {
                    return unsupported(n, "a `while` with no body");
                };
                let gives = self.loop_gives(n)?;
                match self.condition_links(cond)? {
                    Some(links) => {
                        let name = self.named_links(n, &links)?;
                        let body = self.loop_block(n, body)?;
                        let (els, else_entries) = self.loop_else(n, els)?;
                        t::ExprKind::WhileLet {
                            label: None,
                            links,
                            body,
                            name,
                            gives,
                            els,
                            else_entries,
                        }
                    }
                    None => {
                        let cond = self.value(cond)?;
                        // `while h: c` (`ops.loop.named`)
                        let name = match n.child(K::Ident).filter(|_| n.child(K::Colon).is_some()) {
                            Some(h) => {
                                let prop = self.condition_prop(&cond)?;
                                Some(self.proof_local(h, prop))
                            }
                            None => None,
                        };
                        let body = self.loop_block(n, body)?;
                        let (els, else_entries) = self.loop_else(n, els)?;
                        t::ExprKind::While {
                            label: None,
                            cond: Box::new(cond),
                            body,
                            name,
                            gives,
                            els,
                            else_entries,
                        }
                    }
                }
            }
            K::ForExpr => self.for_expr(n)?,
            K::UsingExpr => self.using_expr(n)?,
            K::TryExpr => self.try_expr(n)?,
            K::TryBlockExpr => self.try_block(n)?,
            K::LoopExpr => {
                let gives = self.loop_gives(n)?;
                let body = n.child(K::Block).unwrap();
                t::ExprKind::Loop {
                    label: None,
                    body: self.loop_block(n, body)?,
                    gives,
                }
            }
            K::BreakExpr => {
                // `break v # (p)`: the value, and the loop's entries
                // (`ops.loop.gives`)
                let (value, entries) = match n.children().find(|c| !c.is_token()) {
                    Some(w) if w.kind() == K::WithPerms => {
                        let value = w.children().find(|c| {
                            !c.is_token() && !matches!(c.kind(), K::Args | K::NamedPerms)
                        });
                        let gives = self.loop_gives_nodes.last().copied().flatten();
                        (value, self.exit_entries(w, gives)?)
                    }
                    v => (v, vec![]),
                };
                let value = match value {
                    Some(v) => Some(Box::new(self.value(v)?)),
                    None => None,
                };
                t::ExprKind::Break {
                    label: None,
                    value,
                    entries,
                }
            }
            // a call of std's `abort`, as the checker recorded it
            K::AbortExpr if self.body.calls.contains_key(&n.index()) => {
                let (sig, callee) = self.callee(n)?;
                self.direct_call(n, sig, callee, Vec::new())?
            }
            K::AbortExpr => t::ExprKind::Abort,
            K::AssertExpr => self.assert_form(n)?,
            K::ContinueExpr => t::ExprKind::Continue { label: None },
            K::ReturnExpr => {
                let value = match n.children().find(|c| !c.is_token()) {
                    Some(v) => {
                        self.note_returns(v);
                        Some(Box::new(self.value(v)?))
                    }
                    None => None,
                };
                t::ExprKind::Return(value)
            }
            K::AssignExpr => self.assign(n)?,
            K::ByExpr => return self.by_expr(n),
            K::BinExpr => self.binary(n)?,
            K::ChainExpr => self.chain(n)?,
            K::PrefixExpr => match self.negative_lit(n) {
                Some(lit) => t::ExprKind::Lit(lit?),
                None => self.prefix(n)?,
            },
            K::MethodCall if let Some(base) = self.element_base(n) => {
                let indices = n
                    .child(K::Args)
                    .map(crate::check::exprs)
                    .unwrap_or_default();
                let [index] = indices.as_slice() else {
                    return unsupported(n, "an index with a missing part");
                };
                self.element_place(n, base, *index, None)?
            }
            K::MethodCall
                if matches!(
                    self.body.builtins.get(&n.index()),
                    Some((
                        crate::BuiltinOp::ArraySnapshots | crate::BuiltinOp::ArraySize,
                        _
                    ))
                ) =>
            {
                let was = std::mem::replace(&mut self.logic, true);
                let e = self.term(n);
                self.logic = was;
                return e;
            }
            K::CallExpr
                if matches!(
                    self.body.builtins.get(&n.index()),
                    Some((crate::BuiltinOp::Size(_), _))
                ) =>
            {
                let was = std::mem::replace(&mut self.logic, true);
                let e = self.term(n);
                self.logic = was;
                return e;
            }
            // a call of a logic function in run-time code, a lemma's
            // included, is logical code: its value is a term or a proof
            K::MethodCall
                if matches!(
                    self.body.builtins.get(&n.index()),
                    Some((crate::BuiltinOp::SnapshotValue, _))
                ) =>
            {
                let was = std::mem::replace(&mut self.logic, true);
                let e = self.term(n);
                self.logic = was;
                return e;
            }
            K::MethodCall
                if let Some(&(crate::BuiltinOp::GetAttribute(id), receiver)) =
                    self.body.builtins.get(&n.index()) =>
            {
                self.name_op(
                    n,
                    macro_code::NameOp::GetAttribute(id),
                    &[self.node(receiver)],
                )?
            }
            K::MethodCall
                if let Some(&(crate::BuiltinOp::HasAttribute(id), receiver)) =
                    self.body.builtins.get(&n.index()) =>
            {
                self.name_op(
                    n,
                    macro_code::NameOp::HasAttribute(id),
                    &[self.node(receiver)],
                )?
            }
            K::MethodCall
                if let Some(&(crate::BuiltinOp::RequireField, receiver)) =
                    self.body.builtins.get(&n.index()) =>
            {
                return self.require_field(n, receiver);
            }
            K::CallExpr | K::MethodCall if matches!(self.body.builtins.get(&n.index()), Some((op, _)) if *op != crate::BuiltinOp::Length) =>
            {
                let operand = self.node(self.body.builtins[&n.index()].1);
                t::ExprKind::Cast {
                    value: Box::new(self.value(operand)?),
                    proof: None,
                }
            }
            K::CallExpr
                if let Some(tag) = crate::check::first_expr(n)
                    && self.splice_of(tag, "macros.variant") =>
            {
                // An empty name marks an unresolved, identity-bearing
                // constructor. The selector is consumed before publication.
                let mut fields = vec![self.expr(tag)?];
                if let Some(args) = n.child(K::Args) {
                    for arg in args.children().filter(|a| !a.is_token()) {
                        fields.push(self.value(arg)?);
                    }
                }
                t::ExprKind::Variant {
                    variant: String::new(),
                    fields,
                }
            }
            K::CallExpr if self.applies_proof(n) => return self.apply_proof(n),
            // so is one of a parameter that is a function of the logic
            K::CallExpr | K::MethodCall if self.calls_logic_fn(n) || self.applies_function(n) => {
                let was = std::mem::replace(&mut self.logic, true);
                let e = self.term(n);
                self.logic = was;
                return e;
            }
            // `snap!(x)` and `model!(x)` in run-time code are logical: their
            // value is a term (`logic.capture`), as that of `names!` is
            K::SnapExpr | K::ModelExpr | K::NamesExpr => {
                let was = std::mem::replace(&mut self.logic, true);
                let e = self.term(n);
                self.logic = was;
                return e;
            }
            K::BangExpr => self.macro_use(n)?,
            K::CallExpr => self.call(n)?,
            K::MethodCall => self.method_call(n)?,
            K::StructExpr => self.struct_expr(n)?,
            // `a..b` is std's `Range { start: a, end: b }` (`ops.range`)
            K::RangeExpr => {
                if n.child(K::DotDotEq).is_some() {
                    return unsupported(n, "an inclusive range as a value");
                }
                let (Some(start), Some(end)) = range_ends(n)? else {
                    return unsupported(n, "a range with a missing end as a value");
                };
                t::ExprKind::Struct {
                    fields: vec![
                        ("start".to_string(), self.value(start)?),
                        ("end".to_string(), self.value(end)?),
                    ],
                    definition: None,
                    base: None,
                }
            }
            K::CastExpr => {
                let value = n.children().find(|c| !c.is_token()).unwrap();
                t::ExprKind::Cast {
                    value: Box::new(self.value(value)?),
                    proof: None,
                }
            }
            _ => return unsupported(n, format!("this expression ({:?})", n.kind())),
        };
        let ty = self.value_type(n, &kind)?;
        let ty = self.coerced_whole(ty, &kind);
        let mut expr = self.node_expr(n, ty, kind);
        if matches!(&expr.kind, t::ExprKind::Variant { variant, .. } if variant.is_empty())
            && self.constructor_term(ty)
        {
            expr.role = t::Role::Term;
        }
        Ok(expr)
    }

    fn constructor_term(&self, ty: t::TyId) -> bool {
        match &self.tys[ty.0 as usize] {
            t::Ty::Snap(_) => true,
            t::Ty::Assoc { r#trait, .. } => self.sigs.model_trait.is_some_and(|id| {
                self.paths[r#trait.0 as usize] == item_path(self.resolved, self.sigs, id).as_str()
            }),
            _ => false,
        }
    }

    /// A `bool` conditional or block whose every branch was coerced to a
    /// proposition is one (`types.logical.bool`).
    fn coerced_whole(&mut self, ty: t::TyId, kind: &t::ExprKind) -> t::TyId {
        if self.tys[ty.0 as usize] != t::Ty::Bool {
            return ty;
        }
        let prop = |s: &Self, t: t::TyId| s.tys[t.0 as usize] == t::Ty::Prop;
        let all = match kind {
            t::ExprKind::If {
                then,
                els: Some(els),
                ..
            } => prop(self, then.ty) && prop(self, els.ty),
            t::ExprKind::Match { arms, .. } => {
                !arms.is_empty() && arms.iter().all(|a| prop(self, a.body.ty))
            }
            t::ExprKind::Block(b) => prop(self, b.ty),
            _ => false,
        };
        if all { self.intern(t::Ty::Prop) } else { ty }
    }

    fn lit(&mut self, n: Node<'a>) -> R<t::Lit> {
        let tok = n
            .children()
            .next()
            .ok_or_else(|| Unsupported::new(n.index(), "an empty literal"))?;
        self.lit_token(n, tok, false)
    }

    /// The value of a literal token, negated when written after `-` in a
    /// pattern.
    fn lit_token(&mut self, at: Node<'a>, tok: Node<'a>, negated: bool) -> R<t::Lit> {
        let text = tok.text(self.text);
        let lit = match tok.kind() {
            K::True => t::Lit::Bool(true),
            K::False => t::Lit::Bool(false),
            K::Int => {
                let value = match crate::check::int_value(text) {
                    Some((value, _)) => value.to_string(),
                    // past `u128`: a numeral of logical code, which has no
                    // bound (the checker has refused such a literal of a
                    // runtime type); plain decimal digits only
                    None => {
                        let digits: String = text.chars().filter(|c| *c != '_').collect();
                        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                            return unsupported(at, "an integer literal out of range");
                        }
                        digits.trim_start_matches('0').to_string()
                    }
                };
                let sign = if negated && value != "0" { "-" } else { "" };
                return Ok(t::Lit::Int(format!("{sign}{value}")));
            }
            K::Char => {
                let Some(c) = proverb_syntax::lex::char_value(text) else {
                    return unsupported(at, "a character literal the compiler cannot read");
                };
                if text.starts_with('b') {
                    t::Lit::Int((c as u32).to_string())
                } else {
                    t::Lit::Char(c as u32)
                }
            }
            K::Str => match proverb_syntax::lex::string_value(text) {
                Some(s) => t::Lit::Str(s),
                None => return unsupported(at, "a string literal the compiler cannot read"),
            },
            _ => return unsupported(at, "this literal"),
        };
        if negated {
            return unsupported(at, "`-` before a literal that is not a number");
        }
        Ok(lit)
    }

    /// `f(..) # (..)`: the call, with the entries written for its `needs`
    /// (`fn.contract`).
    pub(super) fn with_givens(&mut self, n: Node<'a>) -> R<t::Expr> {
        let Some(call) = n.children().find(|c| !c.is_token()) else {
            return unsupported(n, "`#` with no call");
        };
        if !matches!(call.kind(), K::CallExpr | K::MethodCall) {
            return unsupported(n, "`#` after something that is not a call");
        }
        let slots = if self.pointer_callee(call).is_some() {
            let Some(list) = n.child(K::Args) else {
                return unsupported(n, "`#` entries with wrong labels");
            };
            crate::check::exprs(list).into_iter().map(Some).collect()
        } else {
            let Some(target) = self.body.calls.get(&call.index()).map(|c| c.function) else {
                return unsupported(call, "a call the compiler could not resolve");
            };
            let sig = &self.sigs.fns[target.0 as usize];
            match crate::check::contract_inputs(n, self.text, sig) {
                Ok(slots) => slots,
                Err(why) => return unsupported(n, why),
            }
        };
        let was = self.givens.replace((call.index(), slots));
        let e = self.expr(call);
        self.givens = was;
        e
    }

    /// `e by p` (RFC 0036): the operation with its proof; `by _` is the
    /// same as no `by`.
    fn by_expr(&mut self, n: Node<'a>) -> R<t::Expr> {
        let mut parts = n.children().filter(|c| !c.is_token());
        let (Some(e), Some(p)) = (parts.next(), parts.next()) else {
            return unsupported(n, "`by` with a missing part");
        };
        // a value that is no operation is moved to a type with equal
        // logical arguments (`logic.transport`)
        let through = {
            let mut t = e;
            while self.plain(t) == K::ParenExpr
                && let Some(inner) = t.children().find(|c| !c.is_token())
            {
                t = inner;
            }
            t
        };
        if !crate::check::operation(through) {
            let value = self.value(e)?;
            let written = if p.kind() == K::TupleExpr {
                p.children().filter(|c| !c.is_token()).collect()
            } else {
                vec![p]
            };
            let was = std::mem::replace(&mut self.logic, true);
            let proofs: R<Vec<t::Expr>> = written.into_iter().map(|h| self.term(h)).collect();
            self.logic = was;
            let ty = self.expr_ty(n)?;
            let kind = t::ExprKind::Transport {
                value: Box::new(value),
                proofs: proofs?,
            };
            return Ok(self.node_expr(n, ty, kind));
        }
        let mut target = self.expr(e)?;
        if p.kind() == K::Hole {
            return Ok(target);
        }
        let (t::ExprKind::Prim { proof, .. }
        | t::ExprKind::CompoundAssign { proof, .. }
        | t::ExprKind::Cast { proof, .. }
        | t::ExprKind::IndexRange { proof, .. }
        | t::ExprKind::Index { proof, .. }) = &mut target.kind
        else {
            return unsupported(n, "a proof given with `by` to this operation");
        };
        *proof = Some(match self.evidence(p)? {
            Evidence::Proof(term) => t::PrimProof::Term(term),
            Evidence::Strategy(strategy) => t::PrimProof::By(self.found_by(p, strategy)),
        });
        Ok(target)
    }

    /// `-N`, a negative literal: checking types it as one value.
    fn negative_lit(&mut self, n: Node<'a>) -> Option<R<t::Lit>> {
        if self.operator_token(n) != Some("-") {
            return None;
        }
        let operand = n.children().find(|c| !c.is_token())?;
        let tok = operand.children().next().filter(|t| t.kind() == K::Int)?;
        if operand.kind() != K::Lit || self.body.exprs.contains_key(&operand.index()) {
            return None;
        }
        Some(self.lit_token(operand, tok, true))
    }

    /// `assert!(c)` as `if c {} else { abort!() }` (`builtin.assert`).
    fn assert_form(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let [cond] = crate::check::exprs(n)[..] else {
            return unsupported(n, "an `assert!` with a message");
        };
        let cond = self.value(cond)?;
        let (sig, callee) = self.callee(n)?;
        let abort = self.direct_call(n, sig, callee, Vec::new())?;
        let (unit, never) = (self.intern(t::Ty::Tuple(vec![])), self.intern(t::Ty::Never));
        Ok(t::ExprKind::If {
            cond: Box::new(cond),
            then: t::Block {
                node: t::NodeId(n.index()),
                ty: unit,
                stmts: vec![],
                tail: None,
            },
            els: Some(Box::new(t::Expr {
                node: t::NodeId(n.index()),
                ty: never,
                role: t::Role::Runtime,
                kind: abort,
            })),
            name: None,
        })
    }

    fn if_expr(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let mut parts = n.children().filter(|c| !c.is_token());
        let cond = parts.next().unwrap();
        let then = parts.next().unwrap();
        let els = parts.next();
        if let Some(links) = self.condition_links(cond)? {
            let name = self.named_links(n, &links)?;
            let (then, els) = self.conditional_bodies(then, els)?;
            return Ok(t::ExprKind::IfLet {
                links,
                then,
                els,
                name,
            });
        }
        let cond_e = self.value(cond)?;
        // `if h: c`: `h` is a proof of `c` (`ops.match.named`)
        let name = match n.child(K::Ident).filter(|_| n.child(K::Colon).is_some()) {
            Some(h) => {
                let prop = self.condition_prop(&cond_e)?;
                Some(self.proof_local(h, prop))
            }
            None => None,
        };
        let (then, mut els) = self.conditional_bodies(then, els)?;
        if els.is_none() && self.form.is_some() && n.child(K::Dollar).is_some() {
            els = Some(Box::new(self.empty_fragments(n)?));
        }
        Ok(t::ExprKind::If {
            cond: Box::new(cond_e),
            then,
            els,
            name,
        })
    }

    /// Both alternatives start after the condition. Keep a quoted
    /// field unavailable if either path leaves it moved.
    fn conditional_bodies(
        &mut self,
        then: Node<'a>,
        els: Option<Node<'a>>,
    ) -> R<(t::Block, Option<Box<t::Expr>>)> {
        let before = self.opaque_moves.clone();
        let then = self.passing_block(then)?;
        let moved = std::mem::replace(&mut self.opaque_moves, before);
        let els = els.map(|e| self.expr(e).map(Box::new)).transpose()?;
        self.opaque_moves.extend(moved);
        Ok((then, els))
    }

    /// The key local of the `using` scope the typer names by node `id`,
    /// of the opaque key type `item`: declared where first needed.
    fn scope_key(&mut self, id: u32, item: ItemId) -> R<t::LocalId> {
        if let Some(&local) = self.scope_keys.get(&id) {
            return Ok(local);
        }
        let token = self.resolved.world.file(self.file).parsed.tree.node(id);
        let ty = self.opaque_ty(token, item)?;
        let local = self.declare(token, "key", ty, false);
        self.scope_keys.insert(id, local);
        Ok(local)
    }

    /// `using<K> H as P { body }` (RFC 0030): each place of the head, the
    /// key `K` names, the pattern and the body. Only the outer parentheses
    /// of the head make a tuple of places, as the typer reads it.
    fn using_expr(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let first = self.locals.len();
        let values = crate::check::exprs(n);
        let [head, body, ..] = values[..] else {
            return unsupported(n, "a `using` block with no head or body");
        };
        let components = match head.kind() {
            K::TupleExpr if crate::check::exprs(head).len() >= 2 => crate::check::exprs(head),
            _ => vec![head],
        };
        let ids: Vec<u32> = if components.len() == 1 {
            vec![n.index()]
        } else {
            components.iter().map(|c| c.index()).collect()
        };
        // scopes that share a `Period` have one key (`ops.using.period.key`)
        let mut keyed = Vec::with_capacity(ids.len());
        for &id in &ids {
            let at = self.body.scopes.get(&id).map_or(id, |entry| entry.at);
            if !keyed.contains(&at) {
                keyed.push(at);
            }
        }
        // `using<k>`, `using<(j, k)>`: each name is its scope's key
        let mut named = vec![];
        if let Some(pattern) = n
            .child(K::UsingKey)
            .and_then(|k| k.children().find(|c| is_pattern(c.kind())))
        {
            let mut p = pattern;
            while p.kind() == K::ParenPat {
                p = p.children().find(|c| is_pattern(c.kind())).unwrap_or(p);
                if p.kind() != K::ParenPat {
                    break;
                }
            }
            let names: Vec<Node<'a>> = match p.kind() {
                K::TuplePat if keyed.len() > 1 => {
                    p.children().filter(|c| is_pattern(c.kind())).collect()
                }
                _ => vec![p],
            };
            if names.len() != keyed.len() {
                return unsupported(pattern, "a key pattern of another shape than the head");
            }
            for (name, &id) in names.iter().zip(&keyed) {
                match name.kind() {
                    K::WildPat => {}
                    K::IdentPat => {
                        let Some(token) = name.child(K::Ident) else {
                            return unsupported(*name, "a key binding with no name");
                        };
                        let ty = match self.body.scopes.get(&id).map(|entry| entry.key) {
                            Some(key) => match self.view.kind(key) {
                                Kind::ScopedIndex(_, item) => self.opaque_ty(*name, item)?,
                                _ => self.ty(*name, key)?,
                            },
                            None => return unsupported(*name, "a key this stage did not type"),
                        };
                        let local = self.declare(token, token.text(self.text), ty, false);
                        self.scope_keys.insert(id, local);
                    }
                    // a key taken apart: each name is bound to its part
                    _ => {
                        let Some(entry) = self.body.scopes.get(&id) else {
                            return unsupported(*name, "a key this stage did not type");
                        };
                        let ty = self.ty(*name, entry.key)?;
                        let key = self.declare(*name, "key", ty, false);
                        self.scope_keys.insert(id, key);
                        let whole = t::Expr {
                            node: t::NodeId(name.index()),
                            ty,
                            role: t::Role::Term,
                            kind: t::ExprKind::Local(key),
                        };
                        self.name_parts(*name, whole, &mut named)?;
                    }
                }
            }
        }
        let mut places = Vec::with_capacity(components.len());
        for &c in &components {
            // `&p` and `&mut p` enter the place `p` (`ops.using`)
            let place = match c.kind() {
                K::RefExpr => match crate::check::first_expr(c) {
                    Some(p) => p,
                    None => return unsupported(c, "a borrow of nothing"),
                },
                _ => c,
            };
            places.push(self.expr(place)?);
        }
        // each scope's key and the deed held inside it are locals of the
        // block from its start (`ops.using.key`, `ops.using.deed`), and one
        // of each for the scopes that share a `Period`
        let mut periods: Vec<(u32, t::UsingPeriod)> = vec![];
        let mut scopes = Vec::with_capacity(places.len());
        for (&id, c) in ids.iter().zip(&components) {
            let Some(entry) = self.body.scopes.get(&id) else {
                return unsupported(*c, "a scope this stage did not type");
            };
            let Some(evidence) = &entry.evidence else {
                return unsupported(
                    *c,
                    "a scope whose implementation the compiler could not find",
                );
            };
            let key = match self.view.kind(entry.key) {
                Kind::ScopedIndex(scope, item) if scope == entry.at => {
                    self.scope_key(entry.at, item)?
                }
                // a key of another logical type, a parameter's projection
                // among them, is a local of that type no type names
                _ => match self.scope_keys.get(&entry.at) {
                    Some(&local) => local,
                    None => {
                        let ty = self.ty(*c, entry.key)?;
                        let local = self.declare(*c, "key", ty, false);
                        self.scope_keys.insert(entry.at, local);
                        local
                    }
                },
            };
            let period = if entry.during {
                let known = periods.iter().position(|(at, _)| *at == entry.at);
                let at = match known {
                    Some(i) => i,
                    None => {
                        let Some(period) = &entry.period else {
                            return unsupported(
                                *c,
                                "a scope whose `Period` the compiler could not find",
                            );
                        };
                        let held = self.ty(*c, entry.held)?;
                        let period = t::UsingPeriod {
                            node: t::NodeId(c.index()),
                            ty: self.locals[key.0 as usize].ty,
                            period: self.impl_ref(*c, period)?,
                            held,
                            key,
                            pin: self.declare(*c, "_", held, false),
                        };
                        periods.push((entry.at, period));
                        periods.len() - 1
                    }
                };
                Some((at as u32, periods[at].1.pin))
            } else {
                None
            };
            scopes.push((key, period, entry, evidence));
        }
        let mut heads = Vec::with_capacity(places.len());
        for ((place, c), (key, period, entry, evidence)) in
            places.into_iter().zip(&components).zip(scopes)
        {
            let types = (entry.key, entry.inside, entry.held);
            heads.push(self.using_head(
                *c,
                place,
                (key, period),
                types,
                evidence,
                entry.exclusive,
            )?);
        }
        let pat = match n.children().find(|c| is_pattern(c.kind())) {
            Some(p) => Some(self.pattern(p)?),
            None => None,
        };
        let mut body = self.passing_block(body)?;
        body.stmts.splice(0..0, named);
        let mut list = self.passing.remove(&body.node.0).unwrap_or_default();
        list.retain(|p| self.outlives(p.ty, first));
        self.pass_on(n.index(), list);
        Ok(t::ExprKind::Using {
            periods: periods.into_iter().map(|(_, period)| period).collect(),
            heads,
            pat,
            body,
        })
    }

    /// Bind each name of the pattern `p` to the part it names of the logical
    /// value `value` (`ops.using.key`).
    fn name_parts(&mut self, p: Node<'a>, value: t::Expr, out: &mut Vec<t::Stmt>) -> R<()> {
        match p.kind() {
            K::WildPat => {}
            K::ParenPat => {
                for p in p.children().filter(|c| is_pattern(c.kind())) {
                    self.name_parts(p, value.clone(), out)?;
                }
            }
            K::TuplePat => {
                let subs = p.children().filter(|c| is_pattern(c.kind()));
                let t::Ty::Tuple(parts) = self.tys[value.ty.0 as usize].clone() else {
                    return unsupported(p, "a key of this shape taken apart");
                };
                for (i, (p, ty)) in subs.zip(parts).enumerate() {
                    let part = t::Expr {
                        node: t::NodeId(p.index()),
                        ty,
                        role: t::Role::Term,
                        kind: t::ExprKind::Field {
                            base: Box::new(value.clone()),
                            field: i.to_string(),
                        },
                    };
                    self.name_parts(p, part, out)?;
                }
            }
            K::IdentPat => out.push(t::Stmt::Let {
                pat: self.pattern(p)?,
                init: Some(value),
                els: None,
                name: None,
            }),
            _ => return unsupported(p, "a key pattern other than names and tuples"),
        }
        Ok(())
    }

    /// The scope at `place`, entered with the key `key`: of `types`, its
    /// key's type, what is inside and what is held. A tuple of scopes is
    /// its components', each entered on its own (`gen.scope.tuple`). With
    /// `period`, which of the block's it is entered during and the local
    /// held for that, the key is the period's.
    fn using_head(
        &mut self,
        at: Node<'a>,
        place: t::Expr,
        (key, period): (t::LocalId, Option<(u32, t::LocalId)>),
        types: (Ty, Ty, Ty),
        evidence: &CallImpl,
        exclusive: bool,
    ) -> R<t::UsingHead> {
        let mut parts = Vec::new();
        if let CallImpl::Builtin { goal, nested } = evidence {
            let component = |ty: Ty, i: usize| match self.view.kind(ty) {
                Kind::Tuple(l) => self.view.list(l).get(i).copied(),
                _ => None,
            };
            // what scopes entered during one period share is each one's
            let shared = |ty: Ty, i: usize| match period {
                Some(_) => Some(ty),
                None => component(ty, i),
            };
            let mut each = Vec::with_capacity(nested.len());
            for (i, found) in nested.iter().enumerate() {
                let (Some(receiver), Some(key), Some(inside), Some(held)) = (
                    component(goal.receiver, i),
                    shared(types.0, i),
                    component(types.1, i),
                    shared(types.2, i),
                ) else {
                    return unsupported(at, "this tuple of scopes");
                };
                each.push((receiver, (key, inside, held), found));
            }
            for (i, (receiver, types, found)) in each.into_iter().enumerate() {
                let place = t::Expr {
                    ty: self.ty(at, receiver)?,
                    kind: t::ExprKind::Field {
                        base: Box::new(place.clone()),
                        field: i.to_string(),
                    },
                    ..place.clone()
                };
                let key = match period {
                    Some(_) => key,
                    None => {
                        let ty = self.ty(at, types.0)?;
                        self.declare(at, "key", ty, false)
                    }
                };
                let key = (key, period);
                parts.push(self.using_head(at, place, key, types, found, exclusive)?);
            }
        }
        let held = self.ty(at, types.2)?;
        Ok(t::UsingHead {
            place,
            scope: self.impl_ref(at, evidence)?,
            exclusive,
            period: period.map(|(i, _)| i),
            inside: self.ty(at, types.1)?,
            held,
            key,
            pin: match period {
                Some((_, pin)) => pin,
                None => self.declare(at, "_", held, false),
            },
            parts,
        })
    }

    /// A call of one of `Try`'s members, kept by the typer at `key`, of
    /// `args`, returning `ty`.
    fn try_member_call(&mut self, key: Node<'a>, ty: t::TyId, args: Vec<t::Expr>) -> R<t::Expr> {
        let (sig, callee) = self.callee(key)?;
        let needs = self.call_needs(key, sig, &callee.types)?;
        Ok(self.node_expr(
            key,
            ty,
            t::ExprKind::Call {
                callee,
                args,
                needs,
            },
        ))
    }

    /// `e?` (`ops.try`): `match Try::branch(e) { Continue(v) => v,
    /// Break(r) => exit }`, the exit a `break` to the innermost try block
    /// or else a `return`, of the destination's `Try::from_residual(r)`
    /// (`ops.try.control`).
    fn try_expr(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let (Some(operand), Some(q)) = (crate::check::first_expr(n), n.child(K::Question)) else {
            return unsupported(n, "a `?` with no operand");
        };
        // In the private program, the only admitted carrier is the
        // standard Result<_, Error>. The success payload passes through
        // unchanged, even when the enclosing function returns a different
        // kind of code. The ordinary checker already
        // established both Try calls and their residual equality. Match
        // the two variants directly so these calls never pull in std.
        let dest_code = if let Some(macro_code::Form::Run(run)) = self.form {
            if !self.code_result(run.ret)
                || !self
                    .body
                    .exprs
                    .get(&operand.index())
                    .is_some_and(|&ty| self.code_result(ty))
                || !self.try_labels.is_empty()
            {
                return unsupported(n, "expected `Result<_, Error>` in a macro");
            }
            Some(self.ty(q, run.ret)?)
        } else {
            None
        };
        let operand = self.value(operand)?;
        let branch_ty = if dest_code.is_some() {
            operand.ty
        } else {
            self.expr_ty(q)?
        };
        let t::Ty::Adt { args, .. } = self.tys[branch_ty.0 as usize].clone() else {
            return unsupported(n, "a `?` whose carrier this stage did not find");
        };
        let [out, residual] = args[..] else {
            return unsupported(n, "a `?` whose carrier this stage did not find");
        };
        let (branch, success, rejection) = if dest_code.is_some() {
            (operand, "Ok", "Err")
        } else {
            let mut branch = self.try_member_call(n, branch_ty, vec![operand])?;
            self.name_continuing(n, &mut branch);
            (branch, "Continue", "Break")
        };
        let v = self.declare(q, "v", out, false);
        let r = self.declare(q, "r", residual, false);
        let bind = |local, ty| t::Pat {
            node: t::NodeId(q.index()),
            ty,
            kind: t::PatKind::Bind {
                local,
                mode: t::BindMode::ByValue,
                sub: None,
            },
        };
        // whether each payload is `Copy`, by the typer's own types
        let copy = |s: &Self, ty: Option<Ty>| ty.is_some_and(|ty| s.is_copy(ty));
        let out_copy = copy(self, self.body.exprs.get(&n.index()).copied());
        let res_copy = match self.body.exprs.get(&q.index()).map(|&b| self.view.kind(b)) {
            Some(Kind::Adt(_, l)) => copy(self, self.view.list(l).get(1).copied()),
            _ => false,
        };
        let read = |s: &mut Self, local, ty, copy: bool| {
            let place = s.node_expr(q, ty, t::ExprKind::Local(local));
            s.node_expr(
                q,
                ty,
                t::ExprKind::Use {
                    mode: if copy {
                        t::UseMode::Copy
                    } else {
                        t::UseMode::Move
                    },
                    place: Box::new(place),
                },
            )
        };
        let failure = read(self, r, residual, dest_code.is_some() || res_copy);
        let rebuilt = if let Some(dest) = dest_code {
            self.node_expr(
                q,
                dest,
                t::ExprKind::Variant {
                    variant: rejection.into(),
                    fields: vec![failure],
                },
            )
        } else {
            let dest = match &self.body.calls.get(&q.index()) {
                Some(_) => {
                    let (_, callee) = self.callee(q)?;
                    callee.types[0]
                }
                None => return unsupported(n, "a `?` whose destination this stage did not find"),
            };
            self.try_member_call(q, dest, vec![failure])?
        };
        let exit = match self.try_labels.last() {
            Some(label) => t::ExprKind::Break {
                label: Some(label.clone()),
                value: Some(Box::new(rebuilt)),
                entries: vec![],
            },
            None => t::ExprKind::Return(Some(Box::new(rebuilt))),
        };
        let never = self.intern(t::Ty::Never);
        let exit = self.node_expr(q, never, exit);
        let value = read(self, v, out, out_copy);
        Ok(t::ExprKind::Match {
            scrutinee: Box::new(branch),
            arms: vec![
                t::Arm {
                    pat: t::Pat {
                        node: t::NodeId(q.index()),
                        ty: branch_ty,
                        kind: t::PatKind::Variant {
                            variant: success.into(),
                            fields: vec![bind(v, out)],
                        },
                    },
                    guard: None,
                    body: value,
                    name: None,
                },
                t::Arm {
                    pat: t::Pat {
                        node: t::NodeId(q.index()),
                        ty: branch_ty,
                        kind: t::PatKind::Variant {
                            variant: rejection.into(),
                            fields: vec![bind(r, residual)],
                        },
                    },
                    guard: None,
                    body: exit,
                    name: None,
                },
            ],
        })
    }

    /// `let x # known = e?;` (`ops.try.fact`): `known` is what `branch` gives
    /// read at `Continue(x)`, so the call binds its proof to a local of its
    /// own and `known` is bound from it after the `let`.
    fn name_continuing(&mut self, n: Node<'a>, branch: &mut t::Expr) {
        let t::ExprKind::Call { callee, .. } = &mut branch.kind else {
            return;
        };
        for (_, give) in &mut callee.outputs {
            let ty = self.proof_from_callee(n);
            let given = self.declare(n, "_", ty, false);
            let known = std::mem::replace(&mut give.local, given);
            let ty = std::mem::replace(&mut give.ty, ty);
            let node = self.locals[known.0 as usize].node;
            self.continued.push(t::Stmt::Let {
                pat: t::Pat {
                    node,
                    ty,
                    kind: t::PatKind::Bind {
                        local: known,
                        mode: t::BindMode::ByValue,
                        sub: None,
                    },
                },
                init: Some(t::Expr {
                    node,
                    ty,
                    role: t::Role::Proof,
                    kind: t::ExprKind::Continued(given),
                }),
                els: None,
                name: None,
            });
        }
    }

    /// `try { body }` (`ops.try.block`): its body, its tail wrapped by the
    /// carrier's `Try::from_output`, `()` where it has none.
    fn try_block(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let Some(body) = n.child(K::Block) else {
            return unsupported(n, "a try block with no body");
        };
        let label = format!("try {}", n.index());
        self.try_labels.push(label.clone());
        let body = self.block(body);
        self.try_labels.pop();
        let mut body = body?;
        let carrier = self.expr_ty(n)?;
        let tail = match body.tail.take() {
            Some(t) => *t,
            None => {
                let unit = self.intern(t::Ty::Tuple(vec![]));
                self.node_expr(n, unit, t::ExprKind::Lit(t::Lit::Unit))
            }
        };
        let wrapped = self.try_member_call(n, carrier, vec![tail])?;
        body.tail = Some(Box::new(wrapped));
        body.ty = carrier;
        Ok(t::ExprKind::TryBlock { label, body })
    }

    /// `for pat in head { .. }` (`ops.for.iter`, `ops.for.place`): the
    /// iterator, the loop's own local or the place of `&mut it`, stepped by
    /// `let Some(pat) = Iterator::next(&mut it)` before each pass.
    fn for_expr(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let Some(pat_node) = n.children().find(|c| is_pattern(c.kind())) else {
            return unsupported(n, "a `for` loop with no pattern");
        };
        let (Some(head_node), (_, Some(body), els)) =
            (crate::check::first_expr(n), crate::check::loop_parts(n))
        else {
            return unsupported(n, "a `for` loop with no head or body");
        };
        if body.kind() == K::TemplateExpr && n.child(K::Dollar).is_some() {
            return self.repeat_statements(n, pat_node, head_node, body);
        }
        self.for_loop(n, pat_node, head_node, ForBody::Written { body, els })
    }

    /// A `for` loop at `n`, whose children hold its `for` and `in` (by
    /// which the typer kept the loop's iterator calls), of the pattern
    /// `pat_node` and the head `head_node` (`ops.for.iter`); its body as
    /// written, or one the caller built (a template's `$for`, which has no
    /// `gives`, `else` or label).
    pub(crate) fn for_loop(
        &mut self,
        n: Node<'a>,
        pat_node: Node<'a>,
        head_node: Node<'a>,
        body: ForBody<'a>,
    ) -> R<t::ExprKind> {
        let (Some(for_tok), Some(in_tok)) = (n.child(K::For), n.child(K::In)) else {
            return unsupported(n, "a `for` loop with no `for` or `in`");
        };
        let in_place = head_node.kind() == K::RefExpr && head_node.child(K::Mut).is_some();
        let mut binding = None;
        let (head, iter) = if in_place {
            let Some(inner) = head_node.children().find(|c| !c.is_token()) else {
                return unsupported(head_node, "a borrow of nothing");
            };
            let place = self.expr(inner)?;
            if matches!(place.kind, t::ExprKind::Local(_)) {
                (place, None)
            } else {
                // Name a projected cursor once, just as in
                // { let it = &mut place; for x in &mut it { .. } }.
                let ty = place.ty;
                let local = self.declare(for_tok, "it", ty, true);
                binding = Some(t::Stmt::Let {
                    pat: t::Pat {
                        node: place.node,
                        ty,
                        kind: t::PatKind::Bind {
                            local,
                            mode: t::BindMode::ByRefMut,
                            sub: None,
                        },
                    },
                    init: Some(place),
                    els: None,
                    name: None,
                });
                (self.node_expr(inner, ty, t::ExprKind::Local(local)), None)
            }
        } else if head_node.kind() == K::RefExpr {
            return unsupported(head_node, "a `for` loop over a lent collection");
        } else {
            let head = self.value(head_node)?;
            let it = self.declare(for_tok, "it", head.ty, true);
            (head, Some(it))
        };
        let iter_ty = head.ty;
        let place = match iter {
            Some(it) => self.node_expr(for_tok, iter_ty, t::ExprKind::Local(it)),
            None => head.clone(),
        };
        let item_ty = self.expr_ty(in_tok)?;
        let next = if let Some(step) = self.collected_step(head_node, in_tok, &place)? {
            self.node_expr(in_tok, item_ty, step)
        } else {
            // the step: `Iterator::next(&mut it)`, which the typer kept by the loop
            let (sig, callee) = self.callee(n)?;
            let needs = self.call_needs(n, sig, &callee.types)?;
            let borrow = self.node_expr(
                for_tok,
                iter_ty,
                t::ExprKind::Borrow {
                    mode: mode(Mode::Mut),
                    place: Box::new(place),
                },
            );
            self.node_expr(
                in_tok,
                item_ty,
                t::ExprKind::Call {
                    callee,
                    args: vec![borrow],
                    needs,
                },
            )
        };
        let item = self.declare(in_tok, "item", item_ty, false);
        let item_read = t::Expr {
            node: t::NodeId(in_tok.index()),
            ty: item_ty,
            role: t::Role::Runtime,
            kind: t::ExprKind::Use {
                mode: t::UseMode::Move,
                place: Box::new(self.node_expr(in_tok, item_ty, t::ExprKind::Local(item))),
            },
        };
        let gives = match body {
            ForBody::Written { .. } => self.loop_gives(n)?,
            ForBody::Fill { .. } => vec![],
        };
        let pat = self.pattern(pat_node)?;
        // the variant of std's `Option` that holds a value
        let Some(some) = self
            .resolved
            .world
            .lang_item("option")
            .and_then(|id| self.sigs.adts.get(&id))
            .and_then(|o| o.variants.iter().find(|v| v.payload.len() == 1))
            .map(|v| v.name.clone())
        else {
            return unsupported(n, "a `for` loop without the standard `Option`");
        };
        let step = t::Link::Let {
            pat: t::Pat {
                node: t::NodeId(pat_node.index()),
                ty: item_ty,
                kind: t::PatKind::Variant {
                    variant: some,
                    fields: vec![pat],
                },
            },
            value: item_read,
        };
        let within = self.for_within(n, pat_node)?;
        let (body, els, else_entries) = match body {
            ForBody::Written { body, els } => {
                let body = self.loop_block(n, body)?;
                let (els, else_entries) = self.loop_else(n, els)?;
                (body, els, else_entries)
            }
            ForBody::Fill {
                template,
                local,
                ty,
            } => (self.append_statements(template, local, ty)?, None, vec![]),
        };
        let kind = t::ExprKind::For {
            label: None,
            head: Box::new(head),
            iter,
            item,
            next: Box::new(next),
            step: Box::new(step),
            gives,
            body,
            els,
            else_entries,
            within,
        };
        let Some(binding) = binding else {
            return Ok(kind);
        };
        let ty = self.expr_ty(n)?;
        Ok(t::ExprKind::Block(t::Block {
            node: t::NodeId(n.index()),
            ty,
            stmts: vec![binding],
            tail: Some(Box::new(self.node_expr(n, ty, kind))),
        }))
    }

    /// The `Iterator` members by which a `for` loop knows where its
    /// iterator has been (`gen.std.iter.within`), which the typer kept by
    /// the loop's pattern, `for` and `in`; and the names `# (st, w)`.
    fn for_within(&mut self, n: Node<'a>, pat_node: Node<'a>) -> R<Option<Box<t::ForWithin>>> {
        let (Some(for_tok), Some(in_tok)) = (n.child(K::For), n.child(K::In)) else {
            return Ok(None);
        };
        let keyed = |k: Node<'_>| self.body.calls.contains_key(&k.index());
        if !(keyed(pat_node) && keyed(for_tok) && keyed(in_tok)) {
            return Ok(None);
        }
        let (_, within) = self.any_callee(pat_node)?;
        let (_, start) = self.any_callee(for_tok)?;
        let (_, step) = self.any_callee(in_tok)?;
        // `# (st, w)`: proofs whose propositions the loop states
        let mut names = n
            .child(K::PermBinds)
            .into_iter()
            .flat_map(|b| b.children().filter(|t| t.kind() == K::Ident));
        let name = |this: &mut Self, h: Option<Node<'a>>| {
            h.map(|h| {
                let hole = this.prop_hole(h);
                this.proof_local(h, hole)
            })
        };
        let (st, w) = (names.next(), names.next());
        if let Some(extra) = names.next() {
            return unsupported(extra, "a third name for a `for` loop's step");
        }
        let st = name(self, st);
        let w = name(self, w);
        Ok(Some(Box::new(t::ForWithin {
            within,
            start,
            step,
            st,
            w,
        })))
    }

    /// A proposition left for elaboration to state, at `n`.
    fn prop_hole(&mut self, n: Node<'_>) -> t::Expr {
        let ty = self.intern(t::Ty::Prop);
        t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Prop,
            kind: t::ExprKind::Hole,
        }
    }

    /// A loop's body, where its `break`s pass the entries of its `gives`.
    fn loop_block(&mut self, n: Node<'a>, body: Node<'a>) -> R<t::Block> {
        self.loop_gives_nodes.push(n.child(K::Gives));
        let b = self.block(body);
        self.loop_gives_nodes.pop();
        b
    }

    /// The `else` block of `while` or `for`, and the entries its tail
    /// `v # (p)` passes at the condition-false exit (`ops.loop.gives`).
    fn loop_else(
        &mut self,
        n: Node<'a>,
        els: Option<Node<'a>>,
    ) -> R<(Option<t::Block>, Vec<t::Entry>)> {
        let Some(b) = els else {
            return Ok((None, vec![]));
        };
        let was = self.exit_tail.take();
        self.exit_tail = crate::check::exit_tail(b).map(|t| (t.index(), n.child(K::Gives)));
        let block = self.block(b);
        self.exit_tail = was;
        let entries = std::mem::take(&mut self.exit_entries);
        Ok((Some(block?), entries))
    }

    /// The entries `# (p, ..)` or `# {h: p}` pass at a loop's exit, in the
    /// order of its `gives`; one not passed is a hole (`ops.loop.gives`).
    fn exit_entries(&mut self, w: Node<'a>, gives: Option<Node<'a>>) -> R<Vec<t::Entry>> {
        let slots: Vec<Option<Node<'a>>> = if let Some(list) = w.child(K::Args) {
            list.children()
                .filter(|c| !c.is_token())
                .map(Some)
                .collect()
        } else if let Some(list) = w.child(K::NamedPerms) {
            let Some(g) = gives else {
                return unsupported(w, "entries passed to a loop with no `gives`");
            };
            let labels: Vec<Option<&str>> = g
                .children()
                .filter(|c| c.kind() == K::ContractItem)
                .map(|e| e.child(K::Ident).map(|l| l.text(self.text)))
                .collect();
            match crate::items::contract_labels(list, self.text, &labels) {
                Ok(slots) => slots
                    .into_iter()
                    .map(|s| s.and_then(|e| e.children().find(|c| !c.is_token())))
                    .collect(),
                Err(_) => return unsupported(w, "`#` entries with wrong labels"),
            }
        } else {
            vec![]
        };
        let mut entries = vec![];
        for a in slots {
            entries.push(match a {
                None => t::Entry::Hole,
                Some(a) if a.kind() == K::Hole => t::Entry::Hole,
                Some(a) => t::Entry::Given(Box::new(self.expr(a)?)),
            });
        }
        Ok(entries)
    }

    /// Note each `v # (..)` that returns from the function where `e` does
    /// (`fn.contract.return`). Where one stands inside `e`, each last
    /// expression of `e` returns by itself, as they may give the entries in
    /// different ways (`fn.contract.tail.branches`).
    fn note_returns(&mut self, e: Node<'a>) {
        let direct = if e.kind() == K::Block {
            crate::check::block_tail(e)
        } else {
            Some(e)
        };
        let direct = direct.map(|d| d.index());
        let mut last = Vec::new();
        let mut inside = false;
        crate::check::each_last(e, &mut |v| {
            last.push(v.index());
            if crate::check::is_entries_after_value(v) {
                inside |= direct != Some(v.index());
                self.return_tails.push(v.index());
            }
        });
        if inside {
            self.returns.extend(last);
        }
    }

    /// `v # (p, ..)` returning `v`: one entry for each of the function's
    /// `gives`, a hole where none is written (`fn.contract.return`).
    fn giving(&mut self, n: Node<'a>) -> R<t::Expr> {
        let decl = self.returning.expect("only a function returns");
        let entries: Vec<Node<'a>> = crate::items::contract_entries(decl, K::Gives).collect();
        let slots: Vec<Option<Node<'a>>> = if let Some(list) = n.child(K::Args) {
            list.children()
                .filter(|c| !c.is_token())
                .map(Some)
                .collect()
        } else if let Some(list) = n.child(K::NamedPerms) {
            let labels: Vec<Option<&str>> = entries
                .iter()
                .map(|e| e.child(K::Ident).map(|l| l.text(self.text)))
                .collect();
            match crate::items::contract_labels(list, self.text, &labels) {
                Ok(slots) => slots
                    .into_iter()
                    .map(|s| s.and_then(|e| e.children().find(|c| !c.is_token())))
                    .collect(),
                Err(_) => return unsupported(n, "`#` entries with wrong labels"),
            }
        } else {
            vec![]
        };
        let mut out = Vec::with_capacity(entries.len());
        for (i, entry) in entries.iter().enumerate() {
            out.push(match slots.get(i).copied().flatten() {
                None => t::Entry::Hole,
                Some(a) if a.kind() == K::Hole => t::Entry::Hole,
                Some(a) if entry.proof_annotation().is_some() => {
                    t::Entry::Given(Box::new(self.expr(a)?))
                }
                Some(a) => match self.permission_local(a) {
                    explicit @ Some(_) => t::Entry::Perm {
                        ty: self.given_tys[i],
                        mode: t::Mode::Val,
                        explicit,
                    },
                    None => t::Entry::Passed(Box::new(self.value(a)?)),
                },
            });
        }
        let Some(v) = n.children().find(|c| !c.is_token()) else {
            return unsupported(n, "`#` with no value");
        };
        // Evidence wraps the yielded place without reading it by value.
        if self.yields.contains(&n.index()) {
            yielded(v, true, &mut self.yields);
        }
        let value = self.value(v)?;
        let ty = value.ty;
        Ok(self.node_expr(
            n,
            ty,
            t::ExprKind::Giving {
                value: Box::new(value),
                entries: out,
            },
        ))
    }

    /// A local `h` proving `prop`.
    /// A loop's `gives` (`ops.loop.gives`): each entry's proof type, and
    /// the local the `let` around the loop binds it to.
    fn loop_gives(&mut self, n: Node<'a>) -> R<Vec<t::LoopGive>> {
        let Some(g) = n.child(K::Gives) else {
            return Ok(vec![]);
        };
        let binds: Vec<Option<Node<'a>>> = match self.loop_binds.take() {
            Some((at, list)) if at == n.index() => match list.child(K::NamedPerms) {
                // `let r # {h: e} = ..`: `e` bound to the entry named `h`
                Some(named) => {
                    let labels: Vec<Option<&str>> = g
                        .children()
                        .filter(|c| c.kind() == K::ContractItem)
                        .map(|e| e.child(K::Ident).map(|l| l.text(self.text)))
                        .collect();
                    match crate::items::contract_labels(named, self.text, &labels) {
                        Ok(slots) => slots
                            .into_iter()
                            .map(|s| {
                                s.and_then(|e| e.children().filter(|c| c.kind() == K::Ident).nth(1))
                            })
                            .collect(),
                        Err(_) => return unsupported(list, "`#` entries with wrong labels"),
                    }
                }
                None => list
                    .children()
                    .filter(|c| matches!(c.kind(), K::Ident | K::Underscore))
                    .map(|c| (c.kind() == K::Ident).then_some(c))
                    .collect(),
            },
            other => {
                self.loop_binds = other;
                vec![]
            }
        };
        let mut out = vec![];
        for (i, entry) in g
            .children()
            .filter(|c| c.kind() == K::ContractItem)
            .enumerate()
        {
            let Some(pt) = entry.proof_annotation() else {
                return unsupported(entry, "a loop that gives a permission");
            };
            let ty = self.proof_ty(pt)?;
            let local = match binds.get(i).copied().flatten() {
                Some(tok) => Some(self.declare(tok, tok.text(self.text), ty, false)),
                None => None,
            };
            out.push(t::LoopGive { ty, local });
        }
        Ok(out)
    }

    fn proof_local(&mut self, h: Node<'a>, prop: t::Expr) -> t::LocalId {
        let id = t::TermId(self.terms.len() as u32);
        self.terms.push(prop);
        let ty = self.intern(t::Ty::Proof(id));
        self.declare(h, h.text(self.text), ty, false)
    }

    /// `if h: let ..` and `while h: let ..` (`ops.match.named.let`): `h`
    /// proves the conjunction of the links' propositions, a `let` link's
    /// being what the arm `h: p =>` of a `match` on its value would prove.
    fn named_links(&mut self, n: Node<'a>, links: &[t::Link]) -> R<Option<t::LocalId>> {
        let Some(h) = n.child(K::Ident).filter(|_| n.child(K::Colon).is_some()) else {
            return Ok(None);
        };
        let node = t::NodeId(n.index());
        let mut props = Vec::with_capacity(links.len());
        for link in links {
            props.push(match link {
                t::Link::Test(c) | t::Link::Named { test: c, .. } => self.condition_prop(c)?,
                t::Link::Let { pat, value } => {
                    let m = self.model_of(value)?;
                    self.arm_prop(node, m, pat, None)?
                }
            });
        }
        let prop_ty = self.intern(t::Ty::Prop);
        let mut whole = props.pop().expect("a condition has a link");
        while let Some(p) = props.pop() {
            whole = t::Expr {
                node,
                ty: prop_ty,
                role: t::Role::Prop,
                kind: t::ExprKind::LogicOp {
                    op: t::LogicOp::And,
                    args: vec![p, whole],
                },
            };
        }
        Ok(Some(self.proof_local(h, whole)))
    }

    /// The proposition a run-time condition, as typed, states: what a
    /// named branch proves (`ops.match.named`). A comparison of integers
    /// or characters is the comparison of their models, `!` the
    /// negation, a `bool` place `b === true` (`logic.prop`), and what
    /// decides a proposition is that one (`logic.decide.facts`).
    fn condition_prop(&mut self, e: &t::Expr) -> R<t::Expr> {
        use t::{LogicOp as L, PrimOp as P};
        if let t::ExprKind::Decide(p) | t::ExprKind::Classical(p) = &e.kind
            && self.tys[p.ty.0 as usize] == t::Ty::Prop
        {
            return Ok((**p).clone());
        }
        let prop = self.intern(t::Ty::Prop);
        let node = e.node;
        let logic = |op, args| t::Expr {
            node,
            ty: prop,
            role: t::Role::Prop,
            kind: t::ExprKind::LogicOp { op, args },
        };
        if let t::ExprKind::Prim { op, args, .. } = &e.kind {
            let cmp = matches!(op, P::Eq | P::Ne | P::Lt | P::Le | P::Gt | P::Ge);
            let cmp = op.in_logic().filter(|_| cmp);
            if let (Some(cmp), [a, b]) = (cmp, &args[..])
                && !matches!(self.tys[a.ty.0 as usize], t::Ty::Bool)
            {
                let args = vec![self.model_of(a)?, self.model_of(b)?];
                return Ok(logic(cmp, args));
            }
            if let (P::Not, [a]) = (op, &args[..]) {
                let inner = self.condition_prop(a)?;
                return Ok(logic(L::Not, vec![inner]));
            }
        }
        // `a && b` and `a || b`, and a comparison chain, run as `if`s
        // (`ops.compare.chain.eval`)
        if let t::ExprKind::If {
            cond,
            then,
            els: Some(els),
            ..
        } = &e.kind
            && then.stmts.is_empty()
            && let Some(tail) = &then.tail
        {
            let joined = match (&tail.kind, &els.kind) {
                (_, t::ExprKind::Lit(t::Lit::Bool(false))) => Some((L::And, &**tail)),
                (t::ExprKind::Lit(t::Lit::Bool(true)), _) => Some((L::Or, &**els)),
                _ => None,
            };
            if let Some((op, rest)) = joined {
                let a = self.condition_prop(cond)?;
                let b = self.condition_prop(rest)?;
                return Ok(logic(op, vec![a, b]));
            }
        }
        // `matches!(s, p if g)` states itself over models (`logic.matches`),
        // with what `g` states inside it, where `p`'s bindings are in scope
        if let t::ExprKind::Matches {
            scrutinee,
            pat,
            guard,
        } = &e.kind
        {
            let scrutinee = Box::new(self.model_of(scrutinee)?);
            let mut ties = vec![];
            let pat = self.model_pattern(pat, &mut ties)?;
            let outer = self.stated_bindings.len();
            let bindings = ties
                .iter()
                .map(|&(logical, runtime, ..)| (runtime, logical));
            self.stated_bindings.extend(bindings);
            let guard = guard.as_ref().map(|g| self.condition_prop(g)).transpose();
            self.stated_bindings.truncate(outer);
            return Ok(t::Expr {
                node,
                ty: prop,
                role: t::Role::Prop,
                kind: t::ExprKind::Matches {
                    scrutinee,
                    pat,
                    guard: guard?.map(Box::new),
                },
            });
        }
        let truth = t::Expr {
            node,
            ty: e.ty,
            role: t::Role::Term,
            kind: t::ExprKind::Lit(t::Lit::Bool(true)),
        };
        let b = self.model_of(e)?;
        Ok(logic(L::StrictEq, vec![b, truth]))
    }

    /// The model of a run-time operand of a condition: a literal as the
    /// number it is, a place read as its `Model` (`logic.capture`), a length,
    /// and what an operator makes of such values, as logic writes it.
    fn model_of(&mut self, e: &t::Expr) -> R<t::Expr> {
        if let Some(binding) = self.stated_binding(e)? {
            return Ok(binding);
        }
        // a logical value, as logic reads it, is its own model
        if self.logic || e.role == t::Role::Term {
            return Ok(e.clone());
        }
        let not_read = || {
            Err(Unsupported::new(
                e.node.0,
                "a named branch whose condition reads a value that is not a place",
            ))
        };
        let mut ty = self.model_tid(e.node, e.ty)?;
        let kind = match &e.kind {
            t::ExprKind::Lit(t::Lit::Char(c)) => t::ExprKind::Lit(t::Lit::Int(c.to_string())),
            t::ExprKind::Lit(l) => t::ExprKind::Lit(l.clone()),
            t::ExprKind::Use { place, .. } | t::ExprKind::Borrow { place, .. } => {
                t::ExprKind::Model(place.clone())
            }
            t::ExprKind::Local(_) | t::ExprKind::Field { .. } => {
                t::ExprKind::Model(Box::new(e.clone()))
            }
            t::ExprKind::Len { base } => t::ExprKind::Len { base: base.clone() },
            t::ExprKind::Prim { op, args, .. } if self.number(ty) => {
                let Some(op) = op.in_logic() else {
                    return not_read();
                };
                let args = args
                    .iter()
                    .map(|a| self.model_of(a))
                    .collect::<R<Vec<_>>>()?;
                // `a - b` is an `Int` in logic, also of two `Nat`s, and so is
                // what an operator makes of it
                let shift = matches!(op, t::LogicOp::Shl | t::LogicOp::Shr);
                let of = if shift { &args[..1] } else { &args[..] };
                let int = |a: &t::Expr| self.tys[a.ty.0 as usize] == t::Ty::IntLogic;
                if op == t::LogicOp::Sub || of.iter().any(int) {
                    ty = self.intern(t::Ty::IntLogic);
                }
                t::ExprKind::LogicOp { op, args }
            }
            // A cast keeps the number. Logic has no term for a `Nat` as an
            // `Int`, or for the other way round.
            t::ExprKind::Cast { value, .. }
                if self.number(ty) && self.model_tid(value.node, value.ty)? == ty =>
            {
                return self.model_of(value);
            }
            _ => return not_read(),
        };
        Ok(t::Expr {
            node: e.node,
            ty,
            role: t::Role::Term,
            kind,
        })
    }

    /// Whether `ty` is a number of logic.
    fn number(&self, ty: t::TyId) -> bool {
        matches!(self.tys[ty.0 as usize], t::Ty::Nat | t::Ty::IntLogic)
    }

    /// The model of a run-time type (`types.logical.model.structural`):
    /// `Int` for a signed integer, `Nat` for an unsigned one and `char`,
    /// `bool` for `bool`, a struct or enum over its arguments' models.
    fn model_tid(&mut self, at: t::NodeId, ty: t::TyId) -> R<t::TyId> {
        let model = match self.tys[ty.0 as usize].clone() {
            t::Ty::Int(
                t::IntTy::I8
                | t::IntTy::I16
                | t::IntTy::I32
                | t::IntTy::I64
                | t::IntTy::I128
                | t::IntTy::Isize,
            ) => t::Ty::IntLogic,
            t::Ty::Int(_) | t::Ty::Char => t::Ty::Nat,
            t::Ty::Bool => t::Ty::Bool,
            // a type parameter in logic stands for its model, as in a
            // signature's `ModelOf<T>` (`types.logical.model`)
            t::Ty::Param(_) => return Ok(ty),
            // a struct or enum with type arguments: its model, the
            // projection `<S<A..> as Model>::M`, as the type checker keeps it
            // (RFC 0044 T6): that model takes each argument's snapshot type
            // as well as its model (`types.logical.model.structural`)
            t::Ty::Adt {
                ref args,
                ref indices,
                ..
            } if indices.is_empty() && !args.is_empty() => {
                let Some(model) = self.sigs.model_trait else {
                    return Err(Unsupported::new(
                        at.0,
                        "a named branch on a value whose model the compiler does not compute",
                    ));
                };
                t::Ty::Assoc {
                    r#trait: self.path(item_path(self.resolved, self.sigs, model)),
                    name: "M".into(),
                    args: vec![ty],
                    indices: Vec::new(),
                }
            }
            t::Ty::Adt {
                path,
                args,
                indices,
            } if indices.is_empty() => t::Ty::Adt {
                path,
                args,
                indices,
            },
            _ => {
                return Err(Unsupported::new(
                    at.0,
                    "a named branch on a value whose model the compiler does not compute",
                ));
            }
        };
        Ok(self.intern(model))
    }

    /// The place `e` in the guard of a run-time `matches!`, where it is one of
    /// the pattern's bindings or a part of one, as the proposition of that
    /// `matches!` names it.
    fn stated_binding(&mut self, e: &t::Expr) -> R<Option<t::Expr>> {
        let kind = match &e.kind {
            t::ExprKind::Use { place, .. } | t::ExprKind::Borrow { place, .. } => {
                return self.stated_binding(place);
            }
            t::ExprKind::Local(x) => {
                let mut bindings = self.stated_bindings.iter();
                let Some(&(_, logical)) = bindings.rfind(|(runtime, _)| runtime == x) else {
                    return Ok(None);
                };
                t::ExprKind::Local(logical)
            }
            t::ExprKind::Field { base, field } => match self.stated_binding(base)? {
                Some(base) => t::ExprKind::Field {
                    base: Box::new(base),
                    field: field.clone(),
                },
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        Ok(Some(t::Expr {
            node: e.node,
            ty: self.model_tid(e.node, e.ty)?,
            role: t::Role::Term,
            kind,
        }))
    }

    /// A place read as its model, for a named arm's proposition.
    fn place_model(&mut self, place: t::Expr) -> R<t::Expr> {
        let place = match place.kind {
            t::ExprKind::Use { place, .. } => *place,
            _ => place,
        };
        if !matches!(
            place.kind,
            t::ExprKind::Local(_) | t::ExprKind::Field { .. }
        ) {
            return Err(Unsupported::new(
                place.node.0,
                "a named arm of a `match` on a value that is not a place",
            ));
        }
        let ty = self.model_tid(place.node, place.ty)?;
        Ok(t::Expr {
            node: place.node,
            ty,
            role: t::Role::Term,
            kind: t::ExprKind::Model(Box::new(place)),
        })
    }

    /// A named arm's pattern read as a term (`ops.match.named`): each
    /// binding stands for the part of the scrutinee it names.
    /// What a named arm proves (`ops.match.named`): `s === p` when every
    /// part of `p` is named, else `matches!(s, q if x' === x && ..)`, `q`
    /// being `p` over models with each binding `x` tied to a fresh `x'`; a
    /// guard `g` adds `&& g`.
    fn arm_prop(
        &mut self,
        node: t::NodeId,
        s: t::Expr,
        pat: &t::Pat,
        guard: Option<&t::Expr>,
    ) -> R<t::Expr> {
        let prop = self.intern(t::Ty::Prop);
        let shape = if fully_named(pat) {
            let rhs = self.pattern_term(pat)?;
            t::Expr {
                node,
                ty: prop,
                role: t::Role::Prop,
                kind: t::ExprKind::LogicOp {
                    op: t::LogicOp::StrictEq,
                    args: vec![s, rhs],
                },
            }
        } else {
            self.shape_matches(node, s, pat)?
        };
        let Some(g) = guard else {
            return Ok(shape);
        };
        let g = self.condition_prop(g)?;
        Ok(t::Expr {
            node,
            ty: prop,
            role: t::Role::Prop,
            kind: t::ExprKind::LogicOp {
                op: t::LogicOp::And,
                args: vec![shape, g],
            },
        })
    }

    /// `matches!(s, q if x' === x && ..)` for a run-time pattern `p`.
    fn shape_matches(&mut self, node: t::NodeId, s: t::Expr, p: &t::Pat) -> R<t::Expr> {
        let mut ties = Vec::new();
        let q = self.model_pattern(p, &mut ties)?;
        let prop = self.intern(t::Ty::Prop);
        let mut guard: Option<t::Expr> = None;
        for (fresh, orig, ty, at) in ties.into_iter().rev() {
            let fresh_e = t::Expr {
                node: at,
                ty,
                role: t::Role::Term,
                kind: t::ExprKind::Local(fresh),
            };
            let orig_ty = self.locals[orig.0 as usize].ty;
            let orig_e = t::Expr {
                node: at,
                ty: orig_ty,
                role: t::Role::Runtime,
                kind: t::ExprKind::Local(orig),
            };
            let tie = t::Expr {
                node: at,
                ty: prop,
                role: t::Role::Prop,
                kind: t::ExprKind::LogicOp {
                    op: t::LogicOp::StrictEq,
                    args: vec![fresh_e, self.model_of(&orig_e)?],
                },
            };
            guard = Some(match guard {
                None => tie,
                Some(rest) => t::Expr {
                    node: at,
                    ty: prop,
                    role: t::Role::Prop,
                    kind: t::ExprKind::LogicOp {
                        op: t::LogicOp::And,
                        args: vec![tie, rest],
                    },
                },
            });
        }
        Ok(t::Expr {
            node,
            ty: prop,
            role: t::Role::Prop,
            kind: t::ExprKind::Matches {
                scrutinee: Box::new(s),
                pat: q,
                guard: guard.map(Box::new),
            },
        })
    }

    /// `p` over models (`types.logical.model.structural`): each binding a
    /// fresh logical local, recorded in `ties` with the run-time one, its
    /// model type and its node; `&` patterns dropped, as a model is not
    /// borrowed.
    fn model_pattern(
        &mut self,
        p: &t::Pat,
        ties: &mut Vec<(t::LocalId, t::LocalId, t::TyId, t::NodeId)>,
    ) -> R<t::Pat> {
        let ty = self.model_tid(p.node, p.ty)?;
        let lit = |l: &t::Lit| match l {
            t::Lit::Char(c) => t::Lit::Int(c.to_string()),
            l => l.clone(),
        };
        let kind = match &p.kind {
            t::PatKind::Wild => t::PatKind::Wild,
            t::PatKind::Deref(inner) => return self.model_pattern(inner, ties),
            t::PatKind::Bind { local, sub, .. } => {
                let fresh = match ties.iter().find(|t| t.1 == *local) {
                    Some(t) => t.0,
                    None => {
                        let decl = &self.locals[local.0 as usize];
                        let name = decl.name.clone();
                        let fresh = t::LocalId(self.locals.len() as u32);
                        self.locals.push(t::LocalDecl {
                            opaque_linear: false,
                            name,
                            ty,
                            mutable: false,
                            node: p.node,
                        });
                        ties.push((fresh, *local, ty, p.node));
                        fresh
                    }
                };
                t::PatKind::Bind {
                    local: fresh,
                    mode: t::BindMode::ByValue,
                    sub: match sub {
                        Some(sub) => Some(Box::new(self.model_pattern(sub, ties)?)),
                        None => None,
                    },
                }
            }
            t::PatKind::Lit(l) => t::PatKind::Lit(lit(l)),
            t::PatKind::Range { lo, hi, inclusive } => t::PatKind::Range {
                lo: lo.as_ref().map(lit),
                hi: hi.as_ref().map(lit),
                inclusive: *inclusive,
            },
            t::PatKind::Tuple(ps) => t::PatKind::Tuple(
                ps.iter()
                    .map(|q| self.model_pattern(q, ties))
                    .collect::<R<Vec<_>>>()?,
            ),
            t::PatKind::Struct { fields, rest } => t::PatKind::Struct {
                fields: fields
                    .iter()
                    .map(|(n, q)| Ok((n.clone(), self.model_pattern(q, ties)?)))
                    .collect::<R<Vec<_>>>()?,
                rest: *rest,
            },
            t::PatKind::Variant { variant, fields } => t::PatKind::Variant {
                variant: variant.clone(),
                fields: fields
                    .iter()
                    .map(|q| self.model_pattern(q, ties))
                    .collect::<R<Vec<_>>>()?,
            },
            t::PatKind::Or(ps) => t::PatKind::Or(
                ps.iter()
                    .map(|q| self.model_pattern(q, ties))
                    .collect::<R<Vec<_>>>()?,
            ),
            t::PatKind::Proof { .. } => {
                return Err(Unsupported::new(
                    p.node.0,
                    "a named arm with a pattern for a proof",
                ));
            }
            t::PatKind::Slice { .. } => {
                return Err(Unsupported::new(
                    p.node.0,
                    "a named arm with a slice pattern",
                ));
            }
            t::PatKind::Any { .. } => {
                return Err(Unsupported::new(
                    p.node.0,
                    "a named arm with a trait value pattern",
                ));
            }
        };
        Ok(t::Pat {
            node: p.node,
            ty,
            kind,
        })
    }

    fn pattern_term(&mut self, p: &t::Pat) -> R<t::Expr> {
        let unsupported = |what: &str| Err(Unsupported::new(p.node.0, what));
        // in logic the pattern is already over logical values
        let ty = if self.logic {
            p.ty
        } else {
            self.model_tid(p.node, p.ty)?
        };
        let kind = match &p.kind {
            t::PatKind::Bind { sub: Some(sub), .. } => return self.pattern_term(sub),
            t::PatKind::Bind {
                local, sub: None, ..
            } if self.logic => t::ExprKind::Local(*local),
            t::PatKind::Bind {
                local,
                mode: t::BindMode::ByValue | t::BindMode::ByRef,
                sub: None,
            } => {
                let place = t::Expr {
                    node: p.node,
                    ty: p.ty,
                    role: t::Role::Runtime,
                    kind: t::ExprKind::Local(*local),
                };
                t::ExprKind::Model(Box::new(place))
            }
            t::PatKind::Lit(t::Lit::Char(c)) => t::ExprKind::Lit(t::Lit::Int(c.to_string())),
            t::PatKind::Lit(l) => t::ExprKind::Lit(l.clone()),
            t::PatKind::Variant { variant, fields } => t::ExprKind::Variant {
                variant: variant.clone(),
                fields: fields
                    .iter()
                    .map(|f| self.pattern_term(f))
                    .collect::<R<Vec<_>>>()?,
            },
            t::PatKind::Struct {
                fields,
                rest: false,
            } => t::ExprKind::Struct {
                fields: fields
                    .iter()
                    .map(|(n, f)| Ok((n.clone(), self.pattern_term(f)?)))
                    .collect::<R<Vec<_>>>()?,
                definition: None,
                base: None,
            },
            t::PatKind::Wild | t::PatKind::Struct { rest: true, .. } => {
                return unsupported("a named arm whose pattern leaves a part unnamed");
            }
            _ => return unsupported("a named arm with this pattern"),
        };
        Ok(t::Expr {
            node: p.node,
            ty,
            role: t::Role::Term,
            kind,
        })
    }

    /// The operator of a binary or prefix expression, all its tokens
    /// (`==>` is more than one).
    fn operator_token(&self, n: Node<'a>) -> Option<&'a str> {
        let mut toks = n
            .children()
            .filter(|c| c.is_token() && !matches!(c.kind(), K::LParen | K::RParen));
        let first = toks.next()?;
        let last = toks.last().unwrap_or(first);
        Some(&self.text[first.span().start as usize..last.span().end as usize])
    }

    /// An operator on primitive operands: the operation the compiler
    /// provides (`ops.split`).
    fn operator_call(
        &mut self,
        at: Node<'a>,
        op: &str,
        lhs: t::Expr,
        rhs: t::Expr,
        lhs_ty: Ty,
    ) -> R<t::ExprKind> {
        let op = self.primitive_operator(at, op, lhs_ty)?;
        Ok(t::ExprKind::Prim {
            op,
            args: vec![lhs, rhs],
            proof: None,
        })
    }

    fn primitive_operator(&self, at: Node<'a>, op: &str, lhs_ty: Ty) -> R<t::PrimOp> {
        let Some(op) = prim_op(op) else {
            return unsupported(at, format!("the operator `{op}`"));
        };
        if !matches!(
            self.view.kind(lhs_ty),
            Kind::Int(_) | Kind::Bool | Kind::Char | Kind::Float(_)
        ) {
            return unsupported(at, "an operator on a type that is not primitive");
        }
        Ok(op)
    }

    fn binary(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let mut operands = n.children().filter(|c| !c.is_token());
        let (Some(a), Some(b)) = (operands.next(), operands.next()) else {
            return unsupported(n, "an operator with a missing operand");
        };
        let op = self.operator_token(n).unwrap_or("");
        if op == "+"
            && let Some(join) = self.fragment_operator(n, a, b, false)?
        {
            return Ok(join);
        }
        if matches!(op, "==" | "!=")
            && matches!(self.form, Some(macro_code::Form::Run(_)))
            && matches!(self.body.exprs.get(&a.index()).map(|&ty|self.view.kind(ty)),Some(Kind::Adt(id,_)) if self.resolved.world.is_lang(id,"macros.mode"))
        {
            return self.name_op(n, macro_code::NameOp::ModeEqual(op == "=="), &[a, b]);
        }
        if matches!(op, "==" | "!=") && self.name_value(a) {
            let op = if op == "==" {
                macro_code::NameOp::Equal
            } else {
                macro_code::NameOp::NotEqual
            };
            return self.name_op(n, op, &[a, b]);
        }
        if let Some(operands) = self.named_chain(n, op) {
            return self.runtime_named_chain(n, op, &operands);
        }
        match op {
            "&&" | "||" => {
                let lhs = self.value(a)?;
                let rhs = self.value(b)?;
                let bool_ty = self.bool();
                let constant = |value: bool| t::Expr {
                    node: t::NodeId(n.index()),
                    ty: bool_ty,
                    role: t::Role::Runtime,
                    kind: t::ExprKind::Lit(t::Lit::Bool(value)),
                };
                let block = |e: t::Expr| t::Block {
                    node: e.node,
                    ty: e.ty,
                    stmts: Vec::new(),
                    tail: Some(Box::new(e)),
                };
                let (then, els) = if op == "&&" {
                    (block(rhs), constant(false))
                } else {
                    (block(constant(true)), rhs)
                };
                Ok(t::ExprKind::If {
                    cond: Box::new(lhs),
                    then,
                    els: Some(Box::new(els)),
                    name: None,
                })
            }
            _ => self.comparison(n, n, op, Operand::Node(a), Operand::Node(b)),
        }
    }

    /// The operands of a chain of `&&`, `||` or `==>` at `n`, read without
    /// regard to associativity, when one of them is named
    /// (`logic.facts.flow.named`); a parenthesized operand is a chain of
    /// its own.
    fn named_chain(&self, n: Node<'a>, op: &str) -> Option<Vec<Node<'a>>> {
        if !matches!(op, "&&" | "||" | "==>") {
            return None;
        }
        fn walk<'a>(this: &Emit<'a>, n: Node<'a>, op: &str, into: &mut Vec<Node<'a>>) {
            for c in n.children().filter(|c| !c.is_token()) {
                if c.kind() == K::BinExpr && this.operator_token(c) == Some(op) {
                    walk(this, c, op, into);
                } else {
                    into.push(c);
                }
            }
        }
        let mut operands = Vec::new();
        walk(self, n, op, &mut operands);
        operands
            .iter()
            .any(|o| o.kind() == K::NamedCond)
            .then_some(operands)
    }

    /// A run-time chain of `&&` or `||` that names an operand, right-nested:
    /// `(h: a) && b` is `if h: a { b } else { false }`, `(h: a) || b` is
    /// `if h: a { true } else { b }`, `h` proving `!a` there
    /// (`logic.facts.flow.named`).
    fn runtime_named_chain(
        &mut self,
        n: Node<'a>,
        op: &str,
        operands: &[Node<'a>],
    ) -> R<t::ExprKind> {
        let node = t::NodeId(n.index());
        let bool_ty = self.bool();
        let mut firsts = Vec::with_capacity(operands.len());
        let (last, before) = operands.split_last().expect("a chain has operands");
        for &o in before {
            let (inner, h) = match o.kind() {
                K::NamedCond => (
                    o.children().find(|c| !c.is_token()).unwrap_or(o),
                    o.child(K::Ident),
                ),
                _ => (o, None),
            };
            let cond = self.value(inner)?;
            let name = match h {
                Some(h) => {
                    let prop = self.condition_prop(&cond)?;
                    Some(self.proof_local(h, prop))
                }
                None => None,
            };
            firsts.push((cond, name));
        }
        let constant = |value: bool| t::Expr {
            node,
            ty: bool_ty,
            role: t::Role::Runtime,
            kind: t::ExprKind::Lit(t::Lit::Bool(value)),
        };
        let block = |e: t::Expr| t::Block {
            node: e.node,
            ty: e.ty,
            stmts: Vec::new(),
            tail: Some(Box::new(e)),
        };
        let mut acc = self.value(*last)?;
        while let Some((cond, name)) = firsts.pop() {
            let (then, els) = if op == "&&" {
                (block(acc), constant(false))
            } else {
                (block(constant(true)), acc)
            };
            let kind = t::ExprKind::If {
                cond: Box::new(cond),
                then,
                els: Some(Box::new(els)),
                name,
            };
            if firsts.is_empty() {
                return Ok(kind);
            }
            acc = t::Expr {
                node,
                ty: bool_ty,
                role: t::Role::Runtime,
                kind,
            };
        }
        unsupported(n, "a chain with one operand")
    }

    /// A comparison, alone or as a link of a chain keyed by `key`: a call
    /// of the operand type's `eq` where checking found one, else the
    /// primitive operator.
    fn comparison(
        &mut self,
        at: Node<'a>,
        key: Node<'a>,
        op: &str,
        a: Operand<'a>,
        b: Operand<'a>,
    ) -> R<t::ExprKind> {
        if self.body.calls.contains_key(&key.index()) {
            // a comparison of a type with its own `eq`, `lt`, `le`, `gt`
            // or `ge` (`ops.trait.compare`)
            let (sig, callee) = self.callee(key)?;
            let modes = Self::modes(sig);
            if modes.len() != 2 {
                return unsupported(at, format!("`{op}` through a member with other arguments"));
            }
            let args = vec![self.operand(a, modes[0])?, self.operand(b, modes[1])?];
            let needs = self.call_needs(key, sig, &callee.types)?;
            let call = t::ExprKind::Call {
                callee,
                args,
                needs,
            };
            return match (op, sig.name.as_str()) {
                // an operator on a type that is not built in (`ops.trait`)
                (op, name)
                    if crate::check::operator_member(op, false)
                        .is_some_and(|(_, member)| member == name) =>
                {
                    Ok(call)
                }
                ("==", "eq")
                | ("!=", "ne")
                | ("<", "lt")
                | ("<=", "le")
                | (">", "gt")
                | (">=", "ge") => Ok(call),
                ("!=", "eq") => {
                    let bool_ty = self.bool();
                    let eq = self.node_expr(at, bool_ty, call);
                    Ok(t::ExprKind::Prim {
                        op: t::PrimOp::Not,
                        args: vec![eq],
                        proof: None,
                    })
                }
                _ => unsupported(at, format!("`{op}` through the member `{}`", sig.name)),
            };
        }
        let lhs_ty = match a {
            Operand::Node(a) => match self.body.exprs.get(&a.index()) {
                Some(&ty) => ty,
                None => return unsupported(a, "an operand the compiler could not type"),
            },
            Operand::Temp { ty, .. } => ty,
        };
        let lhs = self.operand(a, Mode::Val)?;
        let rhs = self.operand(b, Mode::Val)?;
        self.operator_call(at, op, lhs, rhs, lhs_ty)
    }

    /// An operand passed in mode `m`, as [`Self::argument`] passes one.
    fn operand(&mut self, o: Operand<'a>, m: Mode) -> R<t::Expr> {
        let Operand::Temp {
            local,
            ty,
            ty_id,
            at,
        } = o
        else {
            let Operand::Node(n) = o else { unreachable!() };
            return self.argument(n, m);
        };
        let place = self.node_expr(at, ty_id, t::ExprKind::Local(local));
        let kind = match m {
            Mode::Val => t::ExprKind::Use {
                mode: if self.is_copy(ty) {
                    t::UseMode::Copy
                } else {
                    t::UseMode::Move
                },
                place: Box::new(place),
            },
            m => t::ExprKind::Borrow {
                mode: mode(m),
                place: Box::new(place),
            },
        };
        Ok(self.node_expr(at, ty_id, kind))
    }

    /// Whether evaluating an operand twice is evaluating it once: a
    /// literal, or a place reached by fields and built-in indexing with
    /// such operands.
    fn pure(&self, n: Node<'_>) -> bool {
        let base = || self.base(n).is_some_and(|base| self.pure(base));
        match self.plain(n) {
            K::Lit => true,
            K::PathExpr => self.place_expr(n),
            K::ParenExpr | K::FieldExpr => base(),
            K::IndexExpr => {
                let index = n.children().filter(|c| !c.is_token()).nth(1);
                !self.body.calls.contains_key(&n.index())
                    && base()
                    && index.is_some_and(|i| i.kind() != K::RangeExpr && self.pure(i))
            }
            _ => false,
        }
    }

    /// A comparison chain (`ops.compare.chain.eval`), written out: each
    /// link is the comparison it is alone, joined as `&&` joins them, and
    /// each operand is evaluated at most once and in order. An operand
    /// that a later link reads again, and that evaluating twice would not
    /// leave the same, is first bound to a local, which is dropped where
    /// the chain ends.
    fn chain(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let (operands, links) = crate::check::chain::parts(n, self.text);
        if operands.len() != links.len() + 1 || links.is_empty() {
            return unsupported(n, "a chain with a missing operand");
        }
        let keys: Vec<Node<'a>> = links
            .iter()
            .map(|l| {
                n.children()
                    .find(|c| c.index() == l.key)
                    .expect("a link's key is a token of its chain")
            })
            .collect();
        let ops: Vec<String> = links.into_iter().map(|l| l.op).collect();
        let mut stmts = Vec::new();
        let first = if !self.pure(operands[0]) && !self.pure(operands[1]) {
            self.bind_operand(operands[0], &mut stmts)?
        } else {
            Operand::Node(operands[0])
        };
        let e = self.links(n, &operands, &keys, &ops, 0, first, stmts)?;
        Ok(e.kind)
    }

    /// The links from `i` on, with operand `i` evaluated as `lhs`, after
    /// the statements `stmts`.
    #[allow(clippy::too_many_arguments)]
    fn links(
        &mut self,
        n: Node<'a>,
        operands: &[Node<'a>],
        keys: &[Node<'a>],
        ops: &[String],
        i: usize,
        lhs: Operand<'a>,
        mut stmts: Vec<t::Stmt>,
    ) -> R<t::Expr> {
        let bool_ty = self.bool();
        let last = i + 1 == ops.len();
        let rhs = if last || self.pure(operands[i + 1]) {
            Operand::Node(operands[i + 1])
        } else {
            self.bind_operand(operands[i + 1], &mut stmts)?
        };
        let link = self.comparison(n, keys[i], &ops[i], lhs, rhs)?;
        let mut e = self.node_expr(n, bool_ty, link);
        if !last {
            let rest = self.links(n, operands, keys, ops, i + 1, rhs, Vec::new())?;
            let block = |e: t::Expr| t::Block {
                node: e.node,
                ty: e.ty,
                stmts: Vec::new(),
                tail: Some(Box::new(e)),
            };
            let no = self.node_expr(n, bool_ty, t::ExprKind::Lit(t::Lit::Bool(false)));
            e = self.node_expr(
                n,
                bool_ty,
                t::ExprKind::If {
                    cond: Box::new(e),
                    then: block(rest),
                    els: Some(Box::new(no)),
                    name: None,
                },
            );
        }
        if stmts.is_empty() {
            return Ok(e);
        }
        Ok(self.node_expr(
            n,
            bool_ty,
            t::ExprKind::Block(t::Block {
                node: t::NodeId(n.index()),
                ty: bool_ty,
                stmts,
                tail: Some(Box::new(e)),
            }),
        ))
    }

    /// Binds an operand's value to a new local, read in place of it.
    fn bind_operand(&mut self, o: Node<'a>, stmts: &mut Vec<t::Stmt>) -> R<Operand<'a>> {
        let Some(&ty) = self.body.exprs.get(&o.index()) else {
            return unsupported(o, "an operand the compiler could not type");
        };
        if self.place_expr(o) && !self.is_copy(ty) {
            // a place is borrowed by its links, never moved out
            return unsupported(
                o,
                "a chain operand that is a place reached through a call or an index computed in place",
            );
        }
        let ty_id = self.ty(o, ty)?;
        let init = self.value(o)?;
        let local = t::LocalId(self.locals.len() as u32);
        self.locals.push(t::LocalDecl {
            opaque_linear: false,
            name: "$chain".to_string(),
            ty: ty_id,
            mutable: false,
            node: t::NodeId(o.index()),
        });
        stmts.push(t::Stmt::Let {
            name: None,
            pat: t::Pat {
                node: t::NodeId(o.index()),
                ty: ty_id,
                kind: t::PatKind::Bind {
                    local,
                    mode: t::BindMode::ByValue,
                    sub: None,
                },
            },
            init: Some(init),
            els: None,
        });
        Ok(Operand::Temp {
            local,
            ty,
            ty_id,
            at: o,
        })
    }

    /// Round once at the inferred width. The existing bit conversion
    /// represents the exact result, including the sign of negative zero.
    fn float_literal(&mut self, n: Node<'a>, tok: Node<'a>, negative: bool) -> R<t::ExprKind> {
        let ty = self.expr_ty(n)?;
        let t::Ty::Float { width } = self.tys[ty.0 as usize] else {
            return unsupported(n, "a float literal without a float type");
        };
        let mut text = tok
            .text(self.text)
            .trim_end_matches(if width == 32 { "f32" } else { "f64" })
            .replace('_', "");
        if negative {
            text.insert(0, '-');
        }
        let (int, bits) = match width {
            32 => (
                t::IntTy::U32,
                text.parse::<f32>().map(|x| u64::from(x.to_bits())),
            ),
            64 => (t::IntTy::U64, text.parse::<f64>().map(f64::to_bits)),
            _ => return unsupported(n, "this float width"),
        };
        let Ok(bits) = bits else {
            return unsupported(n, "this float literal");
        };
        let ty = self.intern(t::Ty::Int(int));
        let value = self.node_expr(n, ty, t::ExprKind::Lit(t::Lit::Int(bits.to_string())));
        Ok(t::ExprKind::Cast {
            value: Box::new(value),
            proof: None,
        })
    }

    fn prefix(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let op = self.operator_token(n).unwrap_or("");
        let operand = n.children().find(|c| !c.is_token()).unwrap();
        if op == "-"
            && operand.kind() == K::Lit
            && let Some(tok) = operand.child(K::Float)
        {
            return self.float_literal(n, tok, true);
        }
        let ty = match self.body.exprs.get(&operand.index()) {
            Some(&ty) => ty,
            None => return unsupported(operand, "an operand the compiler could not type"),
        };
        if self.body.calls.contains_key(&n.index()) {
            // an operator on a type that is not built in (`ops.trait`)
            return self.operator_member_call(n, &[operand]);
        }
        let op = match op {
            "-" => t::PrimOp::Neg,
            "!" => t::PrimOp::Not,
            _ => return unsupported(n, format!("the prefix `{op}`")),
        };
        if !matches!(
            self.view.kind(ty),
            Kind::Int(_) | Kind::Bool | Kind::Float(_)
        ) {
            return unsupported(n, "an operator on a type that is not primitive");
        }
        let value = self.value(operand)?;
        Ok(t::ExprKind::Prim {
            op,
            args: vec![value],
            proof: None,
        })
    }

    /// The call of an operator trait's member that checking recorded at
    /// the operator's expression `n` (`ops.trait`): each operand passed in
    /// the member's mode, the receiver first, and its `needs` as any
    /// call's.
    fn operator_member_call(&mut self, n: Node<'a>, operands: &[Node<'a>]) -> R<t::ExprKind> {
        let (sig, callee) = self.callee(n)?;
        let modes = Self::modes(sig);
        if modes.len() != operands.len() {
            return unsupported(n, "an operator through a member with other arguments");
        }
        let args = operands
            .iter()
            .zip(modes)
            .map(|(&o, m)| self.argument(o, m))
            .collect::<R<Vec<_>>>()?;
        let needs = self.call_needs(n, sig, &callee.types)?;
        Ok(t::ExprKind::Call {
            callee,
            args,
            needs,
        })
    }

    /// The call `op_assign(&mut x, e)` of `x op= e`, with `e` bound to a
    /// local before `x` is reached (`ops.deref`), where reaching `x` takes
    /// more than naming a part of a local.
    fn right_side_first(
        &mut self,
        n: Node<'a>,
        value: Node<'a>,
        mut call: t::ExprKind,
    ) -> R<t::ExprKind> {
        let t::ExprKind::Call { args, .. } = &mut call else {
            return Ok(call);
        };
        let [place, rhs] = args.as_mut_slice() else {
            return Ok(call);
        };
        let mut at = &*place;
        while let t::ExprKind::Borrow { place: base, .. } | t::ExprKind::Field { base, .. } =
            &at.kind
        {
            at = base;
        }
        if matches!(at.kind, t::ExprKind::Local(_)) || matches!(rhs.kind, t::ExprKind::Lit(_)) {
            return Ok(call);
        }
        let Some(&ty) = self.body.exprs.get(&value.index()) else {
            return unsupported(value, "an operand the compiler could not type");
        };
        let node = t::NodeId(value.index());
        let local = t::LocalId(self.locals.len() as u32);
        self.locals.push(t::LocalDecl {
            opaque_linear: false,
            name: "$rhs".to_string(),
            ty: rhs.ty,
            mutable: false,
            node,
        });
        let place = Box::new(self.node_expr(value, rhs.ty, t::ExprKind::Local(local)));
        let mode = if self.is_copy(ty) {
            t::UseMode::Copy
        } else {
            t::UseMode::Move
        };
        let read = self.node_expr(value, rhs.ty, t::ExprKind::Use { mode, place });
        let pat = t::Pat {
            node,
            ty: rhs.ty,
            kind: t::PatKind::Bind {
                local,
                mode: t::BindMode::ByValue,
                sub: None,
            },
        };
        let bound = t::Stmt::Let {
            name: None,
            pat,
            init: Some(std::mem::replace(rhs, read)),
            els: None,
        };
        let ty = self.expr_ty(n)?;
        Ok(t::ExprKind::Block(t::Block {
            node: t::NodeId(n.index()),
            ty,
            stmts: vec![bound],
            tail: Some(Box::new(self.node_expr(n, ty, call))),
        }))
    }

    fn assign(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let mut sides = n.children().filter(|c| !c.is_token());
        let (Some(place), Some(value)) = (sides.next(), sides.next()) else {
            return unsupported(n, "an assignment with a missing side");
        };
        if !self.place_expr(place) && !self.mutable_accessor_place(place) {
            return unsupported(
                place,
                "an assignment to something that is not a local or field",
            );
        }
        let op = self.operator_token(n).unwrap_or("=");
        if op == "+="
            && let Some(join) = self.fragment_operator(n, place, value, true)?
        {
            return Ok(join);
        }
        if op != "=" && self.body.calls.contains_key(&n.index()) {
            // `x op= e` on a type that is not built in: its `OpAssign`
            // member, with `&mut x` (`ops.trait.assign`)
            let call = self.operator_member_call(n, &[place, value])?;
            return self.right_side_first(n, value, call);
        }
        let target = Box::new(self.expr(place)?);
        let rhs = Box::new(self.value(value)?);
        if !self.opaque_moves.is_empty() && op == "=" {
            self.restore_field(place);
        }
        if let Some(binary) = compound_operator(op) {
            let Some(&ty) = self.body.exprs.get(&place.index()) else {
                return unsupported(place, "a place the compiler could not type");
            };
            if matches!(self.view.kind(ty), Kind::Nat | Kind::LogicInt) {
                let value = self.logic_compound(n, binary, place, *rhs)?;
                return Ok(t::ExprKind::Assign {
                    place: target,
                    value: Box::new(value),
                });
            }
            let op = self.primitive_operator(n, binary, ty)?;
            return Ok(t::ExprKind::CompoundAssign {
                place: target,
                op,
                rhs,
                proof: None,
            });
        }
        Ok(t::ExprKind::Assign {
            place: target,
            value: rhs,
        })
    }

    /// The number of the logic that `n`, which is `place op= rhs`, assigns:
    /// `place op rhs`.
    fn logic_compound(
        &mut self,
        n: Node<'a>,
        op: &str,
        place: Node<'a>,
        rhs: t::Expr,
    ) -> R<t::Expr> {
        let op = match op {
            "+" => t::LogicOp::Add,
            "-" => t::LogicOp::Sub,
            "*" => t::LogicOp::Mul,
            _ => return unsupported(n, "this operator on a number of the logic"),
        };
        let place = self.term(place)?;
        let of_nats = self.tys[place.ty.0 as usize] == t::Ty::Nat;
        // the difference of two `Nat`s is an `Int`
        let difference = of_nats && op == t::LogicOp::Sub;
        let value = t::Expr {
            node: t::NodeId(n.index()),
            ty: if difference {
                self.intern(t::Ty::IntLogic)
            } else {
                place.ty
            },
            role: t::Role::Term,
            kind: t::ExprKind::LogicOp {
                op,
                args: vec![place, rhs],
            },
        };
        if !difference {
            return Ok(value);
        }
        if self.resolved.world.lang_item("int.to_nat").is_none() {
            return unsupported(n, "a difference as a `Nat` without std's `to_nat`");
        }
        Ok(self.convert_to_nat(n, value))
    }

    fn call(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        // `Any<..>(e)`: a trait value built (`gen.any.construct`)
        if let Ok(i) = self
            .body
            .constructions
            .binary_search_by_key(&n.index(), |c| c.node)
        {
            let c = &self.body.constructions[i];
            let witnesses = self.ty_list(n, &c.witnesses)?;
            let [value] = n
                .child(K::Args)
                .map(|l| l.children().filter(|c| !c.is_token()).collect::<Vec<_>>())
                .unwrap_or_default()[..]
            else {
                return unsupported(n, "a trait value built from other than one value");
            };
            return Ok(t::ExprKind::AnyMk {
                witnesses,
                impls: c
                    .impls
                    .iter()
                    .map(|i| self.impl_ref(n, i))
                    .collect::<R<_>>()?,
                value: Box::new(self.value(value)?),
            });
        }
        if let Some(f) = n.children().find(|c| !c.is_token())
            && f.kind() == K::PathExpr
            && let Some(Def::Item(id)) = self.variant_def(f)
            && let Some(adt) = self.sigs.adts.get(&id).filter(|a| a.tuple)
        {
            // `Name(e, ..)`: a struct literal by position
            let written: Vec<Node<'a>> = match n.child(K::Args) {
                Some(list) => list.children().filter(|c| !c.is_token()).collect(),
                None => Vec::new(),
            };
            if written.len() != adt.fields.len() {
                return unsupported(n, "a struct with a different number of fields");
            }
            let fields = written
                .into_iter()
                .enumerate()
                .map(|(i, a)| Ok((i.to_string(), self.value(a)?)))
                .collect::<R<Vec<_>>>()?;
            return Ok(t::ExprKind::Struct {
                fields,
                definition: None,
                base: None,
            });
        }
        if let Some(f) = n.children().find(|c| !c.is_token())
            && f.kind() == K::PathExpr
            && let Some(Def::Variant(id, v)) = self.variant_def(f)
        {
            let variant = self.enum_variant(n, id, v)?;
            let written: Vec<Node<'a>> = match n.child(K::Args) {
                Some(list) => list.children().filter(|c| !c.is_token()).collect(),
                None => Vec::new(),
            };
            if written.len() != variant.payload.len() {
                return unsupported(n, "a variant with a different number of values");
            }
            let fields = written
                .into_iter()
                .map(|a| self.value(a))
                .collect::<R<Vec<_>>>()?;
            return Ok(t::ExprKind::Variant {
                variant: variant.name.clone(),
                fields,
            });
        }
        // through a function pointer (`fn.pointer.call`)
        if let Some((f, params)) = self.pointer_callee(n) {
            return self.call_pointer(n, f, params);
        }
        let args_node = n
            .child(K::Args)
            .ok_or_else(|| Unsupported::new(n.index(), "a call with no arguments list"))?;
        let written: Vec<Node<'a>> = args_node.children().filter(|c| !c.is_token()).collect();

        // Source checking resolved the operation and unified its indices.
        // Inspect the selected declaration before lowering generic arguments:
        // e.g. Var<S>::receiver constructs a handle and never materializes S.
        if matches!(self.form, Some(macro_code::Form::Run(_)))
            && let Some(call) = self.body.calls.get(&n.index())
            && call.impls.as_ref().is_some_and(|v| v.is_empty())
            && let sig = &self.sigs.fns[call.function.0 as usize]
            && !sig.logic
        {
            if let Some(id) = self.sigs.identities.item_at(sig.file, sig.node)
                && self.resolved.world.lang_item("macros.concat") == Some(id)
            {
                return self.name_op(n, macro_code::NameOp::Concat, &written);
            }
            if let Some(Kind::Adt(id, _)) = sig.self_ty.map(|t| self.view.kind(t))
                && self.resolved.world.lang_item("macros.var") == Some(id)
            {
                let file = self.resolved.world.file(sig.file);
                let language_item =
                    proverb_resolve::lang_attr(file.parsed.tree.node(sig.node), &file.text);
                if self.resolved.world.in_std(file.module)
                    && language_item.as_deref() == Some("macros.var.receiver")
                    && written.is_empty()
                {
                    return self
                        .declaration_op(n, macro_code::DeclarationOp::Receiver, vec![])
                        .map(|e| e.kind);
                }
                if !self.resolved.world.in_std(file.module)
                    || language_item.as_deref() != Some("macros.var.new")
                    || written.len() != 1
                {
                    return unsupported(n, "expected `Var::new(name)`");
                }
                return self.name_op(n, macro_code::NameOp::Variable, &written);
            }
            if let Some(Kind::Adt(id, _)) = sig.self_ty.map(|t| self.view.kind(t))
                && self.resolved.world.lang_item("macros.fragments") == Some(id)
            {
                let file = self.resolved.world.file(sig.file);
                if !self.resolved.world.in_std(file.module)
                    || proverb_resolve::lang_attr(file.parsed.tree.node(sig.node), &file.text)
                        .as_deref()
                        != Some("macros.fragments.new")
                    || !written.is_empty()
                {
                    return unsupported(n, "expected a standard fragment constructor");
                }
                return Ok(self.empty_fragments(n)?.kind);
            }
            if let Some(Kind::Adt(id, _)) = sig.self_ty.map(|t| self.view.kind(t))
                && self.resolved.world.lang_item("macros.name") == Some(id)
            {
                let file = self.resolved.world.file(sig.file);
                if !self.resolved.world.in_std(file.module)
                    || proverb_resolve::lang_attr(file.parsed.tree.node(sig.node), &file.text)
                        .as_deref()
                        != Some("macros.name.of")
                    || written.len() != 1
                {
                    return unsupported(n, "expected `Name::of` applied to text");
                }
                // A shared text argument can also be written with an
                // explicit borrow. The guest carries the immutable value.
                let text = if written[0].kind() == K::RefExpr && written[0].child(K::Mut).is_none()
                {
                    crate::check::first_expr(written[0])
                } else {
                    Some(written[0])
                };
                let Some(text) = text.filter(|s| self.source_text(*s)) else {
                    return unsupported(n, "expected `Name::of` applied to text");
                };
                return Ok(self.value(text)?.kind);
            }
            if let Some(Kind::Adt(id, _)) = sig.self_ty.map(|t| self.view.kind(t))
                && self.resolved.world.lang_item("macros.error") == Some(id)
            {
                let file = self.resolved.world.file(sig.file);
                if !self.resolved.world.in_std(file.module)
                    || proverb_resolve::lang_attr(file.parsed.tree.node(sig.node), &file.text)
                        .as_deref()
                        != Some("macros.error.at")
                {
                    return unsupported(n, "expected the standard `Error::at`");
                }
                let subject = written.first().and_then(|arg| self.body.exprs.get(&arg.index()))
                    .is_some_and(|&ty| matches!(self.view.kind(ty), Kind::Adt(id, _) if self.resolved.world.is_lang(id, "macros.struct")));
                let op = if subject {
                    macro_code::NameOp::ErrorAtSubject
                } else {
                    macro_code::NameOp::ErrorAt
                };
                return self.name_op(n, op, &written);
            }
        }
        let (sig, callee) = self.callee(n)?;
        self.direct_call(n, sig, callee, written)
    }

    /// A by-value parameter of a logical type of a run-time function, as
    /// `place: Asset<C>` or `stake: C` with `C: Charter`: a logical value
    /// (`types.logical`), which holds nothing at run time. The typed tree
    /// lists it with the generic logical parameters, and a call passes its
    /// argument as a term, as it passes a written logical argument. A
    /// trait's member and its implementations keep the trait's signature.
    fn logical_parameter(&self, sig: &FnSig, m: Mode, ty: Ty) -> bool {
        let in_trait = sig.trait_owner.is_some()
            || sig
                .owner
                .is_some_and(|id| self.sigs.impls[id.0 as usize].interface.is_some());
        if sig.logic || in_trait || m != Mode::Val {
            return false;
        }
        match self.view.kind(ty) {
            Kind::Proof => false,
            Kind::Param(i) => sig.generics.get(i as usize).is_some_and(|g| g.logical),
            // A value that grants something is no logical value of this
            // kind: a permission record (`perm R(i..) { .. }`), or a
            // logical struct declared `!Discard` or holding a permission,
            // which is passed and consumed as a value is.
            Kind::Adt(id, _)
                if self
                    .sigs
                    .adts
                    .get(&id)
                    .is_some_and(|a| !a.indices.is_empty() || a.not_discard) =>
            {
                false
            }
            k => self.sigs.logical_value(k),
        }
    }

    fn direct_call(
        &mut self,
        n: Node<'a>,
        sig: &'a FnSig,
        callee: t::Callee,
        written: Vec<Node<'a>>,
    ) -> R<t::ExprKind> {
        let offset = usize::from(sig.receiver.is_some());
        if written.len() != offset + sig.params.len() {
            return unsupported(n, "a call with a different number of arguments");
        }
        let mut callee = callee;
        let mut args = Vec::with_capacity(written.len());
        let mut record_indices = Vec::new();
        for (i, (a, m)) in written.into_iter().zip(Self::modes(sig)).enumerate() {
            let logical = i >= offset && {
                let p = &sig.params[i - offset];
                self.logical_parameter(sig, p.mode, p.ty)
            };
            if logical {
                callee.logical.push(self.logic_number(a)?);
            } else {
                let mut arg = self.argument(a, m)?;
                if matches!(self.form, Some(macro_code::Form::Run(_)))
                    && i >= offset
                    && let Kind::Adt(id, params) = self.view.kind(sig.params[i - offset].ty)
                    && self.resolved.world.is_lang(id, "macros.struct")
                    && let [index] = self.view.list(params)
                    && let Kind::Param(slot) = self.view.kind(*index)
                    && matches!(self.body.exprs.get(&a.index()).map(|&ty|self.view.kind(ty)), Some(Kind::Adt(id,_)) if self.resolved.world.is_lang(id,"macros.record"))
                {
                    // The source checker only opens bound local descriptors.
                    // Forward the same immutable handle as the type capture.
                    if a.kind() != K::PathExpr {
                        return unsupported(a, "expected a bound record descriptor");
                    }
                    record_indices.push((slot as usize, arg.clone()));
                    let shape = self.struct_view_type(a)?;
                    let ty = self.intern(shape);
                    let call = self.name_call(
                        a,
                        macro_code::NameOp::RecordFields(!sig.generics[slot as usize].maybe_linear),
                        vec![arg],
                    )?;
                    arg = self.node_expr(a, ty, call);
                }
                args.push(arg);
            }
        }
        if self.form.is_some()
            && !sig.generics.is_empty()
            && matches!(
                self.sigs.macro_code.get(&(sig.file.0, sig.node)),
                Some(crate::templates::Code::Helper)
            )
        {
            self.helper_indices(n, &mut args, record_indices)?;
        }
        let needs = self.call_needs(n, sig, &callee.types)?;
        Ok(t::ExprKind::Call {
            callee,
            args,
            needs,
        })
    }

    /// Specialize only a selected sequence implementation with unit
    /// permission. IndexMut inherits Needs from the matching Index head.
    /// Abstract witnesses and permission-bearing calls keep the ordinary
    /// call path. Elaboration separately verifies the selected body.
    fn projects_element(&self, n: Node<'a>) -> bool {
        let Some(CallImpl::Impl { id, .. }) = self
            .body
            .calls
            .get(&n.index())
            .and_then(|call| call.impls.as_deref()?.first())
        else {
            return false;
        };
        let imp = &self.sigs.impls[id.0 as usize];
        if !matches!(
            self.view.kind(imp.self_ty),
            Kind::Array(..) | Kind::Slice(_)
        ) {
            return false;
        }
        let Some(heads) = self
            .resolved
            .world
            .std_item("ops", "Index")
            .and_then(|tr| self.sigs.impls_of_trait.get(&tr))
        else {
            return false;
        };
        let mut matching = heads
            .iter()
            .map(|i| &self.sigs.impls[i.0 as usize])
            .filter(|other| {
                other.self_ty == imp.self_ty && other.interface_args == imp.interface_args
            });
        let (Some(shared), None) = (matching.next(), matching.next()) else {
            return false;
        };
        shared.associated_value("Needs").is_some_and(|ty|
            matches!(self.view.kind(ty), Kind::Tuple(parts) if self.view.list(parts).is_empty()))
    }

    fn element_place(
        &mut self,
        n: Node<'a>,
        base: Node<'a>,
        index: Node<'a>,
        via: Option<t::Callee>,
    ) -> R<t::ExprKind> {
        let base_ty = self.body.exprs.get(&base.index()).copied();
        if !base_ty.is_some_and(|t| matches!(self.view.kind(t), Kind::Array(..) | Kind::Slice(_))) {
            return unsupported(n, "an index of a value that is not an array or slice");
        }
        let Some(base) = self.read_place(base)? else {
            return unsupported(n, "an index of a value that is not a place");
        };
        Ok(t::ExprKind::Index {
            base: Box::new(base),
            index: Box::new(self.value(index)?),
            via,
            proof: None,
        })
    }

    /// Built-in ranges are half-open in Core. Lower an inclusive upper
    /// endpoint to checked usize addition. This evaluates the endpoint
    /// once and keeps the overflow obligation before the range proof.
    fn index_range(&mut self, n: Node<'a>, base: Node<'a>, range: Node<'a>) -> R<t::ExprKind> {
        let base_ty = self.body.exprs.get(&base.index()).copied();
        if !base_ty.is_some_and(|t| matches!(self.view.kind(t), Kind::Array(..) | Kind::Slice(_))) {
            return unsupported(n, "a range of a value that is not an array or slice");
        }
        let (start, end) = range_ends(range)?;
        let Some(base) = self.read_place(base)? else {
            return unsupported(n, "a range of a value that is not a place");
        };
        let base = Box::new(base);
        let start = start.map(|e| self.value(e).map(Box::new)).transpose()?;
        let mut end = end.map(|e| self.value(e)).transpose()?;
        if range.child(K::DotDotEq).is_some() {
            let Some(last) = end else {
                return unsupported(range, "an inclusive range without an end");
            };
            let ty = last.ty;
            let one = self.node_expr(range, ty, t::ExprKind::Lit(t::Lit::Int("1".into())));
            end = Some(self.node_expr(
                range,
                ty,
                t::ExprKind::Prim {
                    op: t::PrimOp::Add,
                    args: vec![last, one],
                    proof: None,
                },
            ));
        }
        Ok(t::ExprKind::IndexRange {
            base,
            start,
            end: end.map(Box::new),
            proof: None,
        })
    }

    pub(super) fn builtin_len(&self, n: Node<'a>) -> Option<Node<'a>> {
        let &(crate::BuiltinOp::Length, receiver) = self.body.builtins.get(&n.index())? else {
            return None;
        };
        Some(self.led(n, self.node(receiver)))
    }

    fn method_call(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        if let Some(recv) = self.builtin_len(n) {
            // Static text is carried by value. Read its bytes without
            // synthesizing the pointer dereference of a runtime handle.
            let raw = self.node(self.body.builtins[&n.index()].1);
            if self.static_text(raw) || self.source_text(raw) {
                return self.name_op(n, macro_code::NameOp::ByteLen, &[raw]);
            }
            let Some(base) = self.read_place(recv)? else {
                return unsupported(n, "the length of a value that is not a place");
            };
            return Ok(t::ExprKind::Len {
                base: Box::new(base),
            });
        }
        let recv = n
            .children()
            .find(|c| is_expr(c.kind()))
            .ok_or_else(|| Unsupported::new(n.index(), "a method call with no receiver"))?;
        // Resolve private operations before emitting a runtime callee.
        // Its type arguments can include the caller's abstract subject,
        // which is erased from the guest program.
        if self.form.is_some()
            && let Some(checked) = self.body.calls.get(&n.index())
            && checked.impls.is_some()
            && let sig = &self.sigs.fns[checked.function.0 as usize]
            && !sig.logic
            && let Some(call) = self.collected_method(n, recv, sig)?
        {
            return Ok(call);
        }
        let (sig, callee) = self.callee(n)?;
        if sig.receiver.is_none() {
            return unsupported(n, "a method call of a function with no `self`");
        }
        let mut written = vec![self.led(n, recv)];
        if let Some(list) = n.child(K::Args) {
            written.extend(list.children().filter(|c| !c.is_token()));
        }
        self.direct_call(n, sig, callee, written)
    }

    /// `match`: the arms first, so that the scrutinee is read by a move
    /// only when an arm binds a part that is not `Copy` by value;
    /// otherwise a place is matched where it is.
    /// `matches!(e, p if g)` (`logic.matches`, `ops.matches`): in logic the
    /// scrutinee is read as its model; at run time a place is matched
    /// where it is.
    pub(crate) fn matches_form(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let mut parts = n.children().filter(|c| !c.is_token());
        let (Some(e), Some(p)) = (parts.next(), parts.next()) else {
            return unsupported(n, "a `matches!` with no pattern");
        };
        if !is_pattern(p.kind()) {
            return unsupported(n, "a `matches!` with no pattern");
        }
        let scrutinee = if self.logic {
            self.term(e)?
        } else {
            self.scrutinee(e, false)?
        };
        let pat = self.pattern(p)?;
        let guard = match parts.next() {
            Some(g) if self.logic => Some(Box::new(self.term(g)?)),
            Some(g) => Some(Box::new(self.value(g)?)),
            None => None,
        };
        Ok(t::ExprKind::Matches {
            scrutinee: Box::new(scrutinee),
            pat,
            guard,
        })
    }

    fn match_expr(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let scrut = n
            .children()
            .find(|c| is_expr(c.kind()))
            .ok_or_else(|| Unsupported::new(n.index(), "a `match` with nothing to match"))?;
        // a named arm's proposition reads the scrutinee, a place, where it is
        let named = n
            .children()
            .any(|c| c.kind() == K::MatchArm && c.child(K::Ident).is_some());
        let scrut_model = if named {
            let place = match scrut.kind() {
                K::RefExpr => scrut.children().find(|c| !c.is_token()).unwrap_or(scrut),
                _ => scrut,
            };
            if self.logic {
                // in logic the scrutinee is already a logical value
                Some(self.term(place)?)
            } else {
                let place = self.expr(place)?;
                Some(self.place_model(place)?)
            }
        } else {
            None
        };
        let outer = std::mem::replace(&mut self.moves, false);
        let mut arms = self.typed_arms(n, scrut_model.as_ref())?;
        let moves = std::mem::replace(&mut self.moves, outer);
        // RFC 0239. A complete set of unguarded tags moves the token
        // even though there is no payload binding to set `moves`.
        let ends_token = self.body.exprs.get(&scrut.index()).is_some_and(|&ty| {
            let Kind::Adt(id, _) = self.view.kind(ty) else {
                return false;
            };
            self.sigs.adts.get(&id).is_some_and(|adt| {
                adt.not_discard
                    && !adt.variants.is_empty()
                    && adt.variants.iter().all(|v| {
                        v.payload.is_empty()
                            && arms
                                .iter()
                                .any(|a| a.guard.is_none() && a.pat.names_variant(&v.name))
                    })
            })
        });
        let scrutinee = self.scrutinee(scrut, moves || ends_token)?;
        if matches!(self.form, Some(macro_code::Form::Run(_)))
            && let Some(at) = n.child(K::Dollar)
            && let Some(&raw) = self.body.pats.get(&at.index())
        {
            arms.push(t::Arm {
                pat: t::Pat {
                    node: t::NodeId(at.index()),
                    ty: self.ty(at, raw)?,
                    kind: t::PatKind::Wild,
                },
                guard: None,
                body: self.empty_fragments(n)?,
                name: None,
            });
        }
        Ok(t::ExprKind::Match {
            scrutinee: Box::new(scrutinee),
            arms,
        })
    }

    fn arm_value(&mut self, body: Node<'a>) -> R<t::Expr> {
        if !crate::check::is_entries_after_value(body) {
            return self.value(body);
        }
        let operand = crate::check::first_expr(body)
            .ok_or_else(|| Unsupported::new(body.index(), "missing arm value"))?;
        let value = self.value(operand)?;
        let entries = self.exit_entries(body, None)?;
        Ok(self.node_expr(
            body,
            value.ty,
            t::ExprKind::Giving {
                value: Box::new(value),
                entries,
            },
        ))
    }

    fn typed_arms(&mut self, n: Node<'a>, scrut_model: Option<&t::Expr>) -> R<Vec<t::Arm>> {
        let before = self.opaque_moves.clone();
        let mut joined = std::collections::BTreeSet::new();
        let mut arms = Vec::new();
        for arm in n.children().filter(|c| c.kind() == K::MatchArm) {
            self.opaque_moves.clone_from(&before);
            let p = arm
                .children()
                .find(|c| is_pattern(c.kind()))
                .ok_or_else(|| Unsupported::new(arm.index(), "an arm with no pattern"))?;
            let pat = if n.kind() == K::TemplateExpr
                && p.kind() == K::MacroPat
                && let Some(site) = p.child(K::Splice)
                && let Some(macro_code::Form::Quote(q)) = self.form
                && q.splices.contains(&site.index())
            {
                t::Pat {
                    node: t::NodeId(p.index()),
                    ty: self.expr_ty(site)?,
                    kind: t::PatKind::Wild,
                }
            } else {
                self.pattern(p)?
            };
            // Use the same arm grammar as checking. In particular a proof
            // hole is an expression here even without parentheses.
            let mut es = arm.children().filter(|c| is_expr(c.kind()));
            let guard = if arm.child(K::If).is_some() {
                match es.next() {
                    Some(g) => Some(self.value(g)?),
                    None => return unsupported(arm, "a guard with no condition"),
                }
            } else {
                None
            };
            // `h: p if g =>`: `h` proves the arm's proposition
            // (`ops.match.named`)
            let name = match (arm.child(K::Ident), scrut_model) {
                (Some(h), Some(s)) => {
                    let prop =
                        self.arm_prop(t::NodeId(arm.index()), s.clone(), &pat, guard.as_ref())?;
                    let id = t::TermId(self.terms.len() as u32);
                    self.terms.push(prop);
                    let ty = self.intern(t::Ty::Proof(id));
                    Some(self.declare(h, h.text(self.text), ty, false))
                }
                _ => None,
            };
            let body = es
                .next()
                .ok_or_else(|| Unsupported::new(arm.index(), "an arm with no body"))?;
            let body = if n.kind() == K::TemplateExpr {
                self.arm_value(body)?
            } else {
                self.value(body)?
            };
            joined.append(&mut self.opaque_moves);
            arms.push(t::Arm {
                pat,
                guard,
                body,
                name,
            });
        }
        self.opaque_moves = joined;
        Ok(arms)
    }

    fn borrowed_place(&mut self, scrut: Node<'a>) -> R<t::Expr> {
        let inner = scrut
            .children()
            .find(|c| !c.is_token())
            .ok_or_else(|| Unsupported::new(scrut.index(), "a borrow of nothing"))?;
        // the places an accessor call yields, which a pattern names
        // (`values.alias.tuple`)
        if !self.place_expr(inner) && !self.accessor_call(inner) {
            return unsupported(scrut, "a borrow of a value that is not a place");
        }
        self.expr(inner)
    }

    /// Keep the requested access even when no arm binds a name. The pattern
    /// modes alone cannot distinguish a shared test from an exclusive one.
    fn scrutinee(&mut self, scrut: Node<'a>, moves: bool) -> R<t::Expr> {
        if scrut.kind() == K::RefExpr {
            let place = self.borrowed_place(scrut)?;
            if self.logic {
                return Ok(place);
            }
            let mode = if scrut.child(K::Mut).is_some() {
                t::Mode::Mut
            } else {
                t::Mode::Shr
            };
            Ok(self.node_expr(
                scrut,
                place.ty,
                t::ExprKind::Borrow {
                    mode,
                    place: Box::new(place),
                },
            ))
        } else if self.place_expr(scrut) && !moves {
            self.expr(scrut)
        } else {
            self.value(scrut)
        }
    }

    /// A refutable let takes a place just as a match does. Only a
    /// by-value binding of a non-Copy payload needs the whole value.
    fn let_scrutinee(&mut self, pattern: Node<'a>, value: Node<'a>) -> R<(t::Pat, t::Expr)> {
        let outer = std::mem::take(&mut self.moves);
        let pat = self.pattern(pattern)?;
        let moves = std::mem::replace(&mut self.moves, outer);
        Ok((pat, self.scrutinee(value, moves)?))
    }

    /// The links of an `if` or `while` condition joined by `&&`, when one
    /// is `let p = e` (`ops.match.if-let`); `None` for a plain condition.
    fn condition_links(&mut self, cond: Node<'a>) -> R<Option<Vec<t::Link>>> {
        let mut parts = Vec::new();
        let mut work = vec![cond];
        while let Some(n) = work.pop() {
            // a bracketed `&&` is one Boolean link
            if n.kind() == K::BinExpr && self.operator_token(n) == Some("&&") {
                let sides: Vec<Node<'a>> = n.children().filter(|c| is_expr(c.kind())).collect();
                work.extend(sides.into_iter().rev());
            } else {
                parts.push(n);
            }
        }
        if !parts.iter().any(|p| p.kind() == K::LetExpr) {
            return Ok(None);
        }
        let mut links = Vec::with_capacity(parts.len());
        for part in parts {
            if part.kind() == K::NamedCond
                && let Some(h) = part.child(K::Ident)
                && let Some(inner) = part.children().find(|c| !c.is_token())
            {
                let test = self.value(inner)?;
                let prop = self.condition_prop(&test)?;
                let local = self.proof_local(h, prop);
                links.push(t::Link::Named { local, test });
                continue;
            }
            if part.kind() != K::LetExpr {
                links.push(t::Link::Test(self.value(part)?));
                continue;
            }
            let (Some(p), Some(value)) = (
                part.children().find(|c| is_pattern(c.kind())),
                part.children()
                    .skip_while(|c| c.kind() != K::Eq)
                    .find(|c| is_expr(c.kind())),
            ) else {
                return unsupported(part, "a `let` link with no pattern or value");
            };
            let (pat, value) = self.let_scrutinee(p, value)?;
            links.push(t::Link::Let { pat, value });
        }
        Ok(Some(links))
    }

    fn field_initializers(
        &mut self,
        at: Node<'a>,
        receiver: u32,
        producer: FnId,
    ) -> R<t::ExprKind> {
        let Some(owner) = self.owner else {
            return unsupported(at, "a field initializer without an implementation");
        };
        let sigs = self.sigs;
        let Some(subject) = sigs.generated_subject(Some(owner)) else {
            return unsupported(at, "an initializer outside its declaring method");
        };
        let ty = self.ty(at, sigs.impls[owner.0 as usize].self_ty)?;
        let Some(&local) = self.local_index.get(&receiver) else {
            return unsupported(at, "an initializer without a receiver");
        };
        let data = &sigs.adts[&subject].fields;
        let problem = |node, what| Unsupported {
            node,
            what,
            problem: Some(SourceProblem::MacroExpansion),
        };
        // The signature contributes the receiver local. Operands and their
        // source locations belong to the selected constructor, even on error.
        let (site, result) = self.selected_implementation(at, producer, subject)?;
        let at = self.node(site);
        let problem = |reason| problem(site, reason);
        // Consume the receiver as a whole, exactly as in
        // `let Row { a, b } = self; Self { a, b }`. Separate reads of
        // self.a and self.b leave a non-Discard receiver behind.
        self.initializer_site = Some(self.resolved.world.item(subject).file);
        let node = t::NodeId(at.index());
        let place = Box::new(self.node_expr(at, ty, t::ExprKind::Local(local)));
        let init = self.node_expr(
            at,
            ty,
            t::ExprKind::Use {
                mode: t::UseMode::Move,
                place,
            },
        );
        let selected = {
            let macro_code::EvaluatedBody::Initializers(entries) = &result.body else {
                return unsupported(at, "expected an initializer list");
            };
            let list = entries.as_ref().map_err(|e| problem(e.reason.clone()))?;
            let mut seen = vec![false; data.len()];
            for entry in list.iter() {
                let destination = entry.destination as usize;
                let source = entry.source as usize;
                let (Some(to), Some(from)) = (data.get(destination), data.get(source)) else {
                    return Err(problem(
                        "initializer refers to a field outside this struct".into(),
                    ));
                };
                if std::mem::replace(&mut seen[destination], true) {
                    return Err(problem(format!("the field `{}` is given twice", to.name)));
                }
                if to.ty != from.ty {
                    return Err(problem(format!(
                        "the field `{}` has a different type from `{}`",
                        from.name, to.name
                    )));
                }
            }
            if let Some(i) = seen.iter().position(|&x| !x) {
                return Err(problem(format!(
                    "the initializer list is missing the field `{}`",
                    data[i].name
                )));
            }
            list
        };
        let mut bindings = Vec::with_capacity(data.len());
        let mut fields = Vec::with_capacity(data.len());
        let base = self.locals.len();
        for field in data {
            let value_ty = self.ty(at, field.ty)?;
            let local = t::LocalId(self.locals.len() as u32);
            self.locals.push(t::LocalDecl {
                opaque_linear: false,
                name: field.name.clone(),
                ty: value_ty,
                mutable: false,
                node,
            });
            bindings.push((
                field.name.clone(),
                t::Pat {
                    node,
                    ty: value_ty,
                    kind: t::PatKind::Bind {
                        local,
                        mode: t::BindMode::ByValue,
                        sub: None,
                    },
                },
            ));
        }
        // Bind the receiver once in declaration order. Construct the
        // result in the producer's order using the selected source locals.
        for entry in selected.iter() {
            let (to, from) = (entry.destination as usize, entry.source as usize);
            let field = &data[from];
            let local = t::LocalId((base + from) as u32);
            let value_ty = bindings[from].1.ty;
            let place = Box::new(self.node_expr(at, value_ty, t::ExprKind::Local(local)));
            let mode = if self.is_copy(field.ty) {
                t::UseMode::Copy
            } else {
                t::UseMode::Move
            };
            let value = self.node_expr(at, value_ty, t::ExprKind::Use { mode, place });
            fields.push((data[to].name.clone(), value));
        }
        let pat = t::Pat {
            node,
            ty,
            kind: t::PatKind::Struct {
                fields: bindings,
                rest: false,
            },
        };
        let tail = self.node_expr(
            at,
            ty,
            t::ExprKind::Struct {
                fields,
                definition: None,
                base: None,
            },
        );
        Ok(t::ExprKind::Block(t::Block {
            node,
            ty,
            stmts: vec![t::Stmt::Let {
                name: None,
                pat,
                init: Some(init),
                els: None,
            }],
            tail: Some(Box::new(tail)),
        }))
    }

    fn struct_expr(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        if let Some((
            crate::items::generated::MethodBody::Initializers { receiver, .. },
            producer,
        )) = self.sigs.method_body(self.file, n.index(), self.owner)
        {
            return self.field_initializers(n, *receiver, producer);
        }
        // Empty labels are private template markers like field selectors.
        // Only the resolved subject literal can carry an Inits operand.
        if matches!(self.form, Some(macro_code::Form::Quote(_)))
            && let Some(hole) = crate::templates::initializers::sequence(n)
        {
            return Ok(t::ExprKind::Struct {
                fields: vec![(String::new(), self.value(hole)?)],
                definition: None,
                base: None,
            });
        }
        let mut fields = Vec::new();
        for init in n.children().filter(|c| c.kind() == K::FieldInit) {
            let name = init
                .child(K::Ident)
                .ok_or_else(|| Unsupported::new(init.index(), "a field with no name"))?;
            let value = match init.children().filter(|c| !c.is_token()).last() {
                Some(v) => self.value(v)?,
                None => {
                    // `P { x }` reads the local `x`
                    let Some(Def::Local(l)) = self.def_at(name) else {
                        return unsupported(init, "a field written by its name alone");
                    };
                    let (Some(&id), Some(local)) = (
                        self.local_index.get(&l.decl),
                        self.body.locals.get(&l.decl).copied(),
                    ) else {
                        return unsupported(init, "a name bound outside this function");
                    };
                    let ty = self.ty(init, local.ty)?;
                    let place = self.node_expr(name, ty, t::ExprKind::Local(id));
                    let mode = if self.is_copy(local.ty) {
                        t::UseMode::Copy
                    } else {
                        t::UseMode::Move
                    };
                    self.node_expr(
                        name,
                        ty,
                        t::ExprKind::Use {
                            mode,
                            place: Box::new(place),
                        },
                    )
                }
            };
            fields.push((name.text(self.text).to_string(), value));
        }
        if n.children().any(|c| c.kind() == K::DotDot) {
            return unsupported(n, "a struct literal with `..`");
        }
        Ok(t::ExprKind::Struct {
            fields,
            definition: None,
            base: None,
        })
    }
}

/// The written ends on either side of the range operator.
fn range_ends<'a>(range: Node<'a>) -> R<(Option<Node<'a>>, Option<Node<'a>>)> {
    let Some(dots) = range.child(K::DotDot).or_else(|| range.child(K::DotDotEq)) else {
        return unsupported(range, "a range with no `..`");
    };
    let mut start = None;
    let mut end = None;
    for part in range.children().filter(|c| !c.is_token()) {
        if part.span().start < dots.span().start {
            start = Some(part);
        } else {
            end = Some(part);
        }
    }
    Ok((start, end))
}

use crate::check::{is_expr, is_pattern};

/// The typed tree of a struct or enum declaration.
///
/// `fields` is what checking found in the logical code of a struct's field
/// types, if it has any.
/// The typed tree of a declared proposition (`logic.prop.decl`): its
/// parameters, each at its type, and the condition of each of its arms.
///
/// `body` is what checking found in the arms.
pub fn emit_prop(
    resolved: &Resolved,
    sigs: &Sigs,
    body: Option<&Body>,
    item: ItemId,
) -> R<t::TypedDecl> {
    let it = resolved.world.item(item);
    let decl = resolved.world.file(it.file).parsed.tree.node(it.node);
    let sig = &sigs.props[&item];
    let empty = Body::default();
    let mut e = Emit::new(
        resolved,
        sigs,
        body.unwrap_or(&empty),
        &sig.generics,
        it.file,
    );
    e.logic = true;
    let path = e.path(item_path(resolved, sigs, item));
    if sig.generics.iter().any(|g| g.kind != GenericKind::Type) {
        return unsupported(decl, "a proposition with a logical parameter in `<..>`");
    }
    let (type_params, wheres) = e.type_params(decl, &sig.generics, &sig.bounds, None, true)?;
    if !wheres.is_empty() {
        return unsupported(
            decl,
            "a proposition whose `where` bounds are on other types",
        );
    }
    let mut params = Vec::new();
    for p in &sig.params {
        let token = e.node(p.decl);
        let ty = e.ty(token, p.ty)?;
        if sig.arms.is_some() {
            e.declare(token, &p.name, ty, false);
        }
        params.push(t::LogicalParam {
            name: p.name.clone(),
            ty,
            default: None,
            // a proposition is not represented: its parameters only type
            // its arguments
            opaque: false,
        });
    }
    let arms = match &sig.arms {
        Some(arms) => Some(
            crate::items::written_arms(decl)
                .zip(arms)
                .map(|(node, arm)| e.prop_arm(node, arm))
                .collect::<R<Vec<_>>>()?,
        ),
        None => None,
    };
    let kind = t::DeclKind::Prop(t::PropDecl {
        type_params,
        params,
        locals: std::mem::take(&mut e.locals),
        arms,
    });
    Ok(e.finish(path, it.file, it.node, kind))
}

/// An opaque permission, `perm Alive(k: Lifetime);` (`perm.record`
/// without fields): its index parameters, each at its type.
pub fn emit_perm(resolved: &Resolved, sigs: &Sigs, item: ItemId) -> R<t::TypedDecl> {
    let it = resolved.world.item(item);
    let decl = resolved.world.file(it.file).parsed.tree.node(it.node);
    let sig = &sigs.props[&item];
    if !sig.generics.is_empty() {
        return unsupported(decl, "a permission with type parameters");
    }
    let empty = Body::default();
    let mut e = Emit::new(resolved, sigs, &empty, &[], it.file);
    let path = e.path(item_path(resolved, sigs, item));
    let mut indices = Vec::new();
    for p in &sig.params {
        indices.push(t::LogicalParam {
            name: p.name.clone(),
            ty: e.ty(e.node(p.decl), p.ty)?,
            default: None,
            opaque: false,
        });
    }
    let reader = crate::items::Reader::new(resolved);
    let linear = crate::items::declared_class(&reader, item).not_discard;
    let kind = t::DeclKind::Perm(t::PermDecl {
        type_params: vec![],
        indices,
        fields: vec![],
        linear,
    });
    Ok(e.finish(path, it.file, it.node, kind))
}

/// Compiler classes are already checked on the type. The explicit
/// structural model also requires no additional implementation
/// (`gen.derive.model`). Every other trait request needs its own checked
/// implementation (`gen.derive.impl`). Resolution records the exact
/// source bounds it expanded. The generated impls go through normal checking.
pub(crate) fn require_expanded_derives(
    resolved: &Resolved,
    sigs: &Sigs,
    item: ItemId,
    decl: Node<'_>,
) -> R<()> {
    let (file, node) = resolved.world.attributed(item);
    let reader = crate::items::Reader::new(resolved);
    let Some(list) = reader.node(file, node).child(K::Bounds) else {
        return Ok(());
    };
    for bound in list.children().filter(|b| b.kind() == K::Bound) {
        let Some(path) = bound.child(K::PathType) else {
            continue;
        };
        let Some(token) = crate::items::last_segment(path) else {
            continue;
        };
        let request = reader.def(file, token.index());
        let missing = match request {
            Some(Def::Item(id)) => {
                resolved.world.item(id).kind == ItemKind::Interface
                    && !reader.represented_derive(sigs, file, bound, id)
            }
            // a trait that std doesn't declare yet, such as `Debug`
            Some(Def::Planned(_)) => true,
            _ => false,
        };
        if missing {
            // An open type may have its derive on the spec in another file.
            let at = if file == resolved.world.item(item).file {
                bound
            } else {
                decl
            };
            // A blanket implementation does not register a derive.
            // Planned library names have no item identity yet.
            if let Some(Def::Item(id)) = request
                && !resolved.world.in_std(reader.module(reader.item(id).file))
                && !sigs.registered_derives.contains_key(&id)
            {
                let mut what = format!(
                    "{} cannot be derived for `{}`",
                    token.text(reader.text(file)),
                    resolved.world.item(item).name
                );
                let mut node = at.index();
                if file == resolved.world.item(item).file
                    && let Some((span, origin)) = resolved.world.chosen_derive(file, bound.span())
                    && let Some(chosen) = resolved
                        .world
                        .file(file)
                        .parsed
                        .tree
                        .all()
                        .find(|n| n.kind() == K::Bound && n.span() == span)
                {
                    node = chosen.index();
                    what.push_str(&format!(" ({origin})"));
                }
                return Err(Unsupported {
                    node,
                    what,
                    problem: Some(SourceProblem::MissingDerive),
                });
            }
            return unsupported(
                at,
                format!(
                    "deriving `{}` for `{}`",
                    bound.text(reader.text(file)),
                    resolved.world.item(item).name
                ),
            );
        }
    }
    Ok(())
}

pub fn emit_adt(
    resolved: &Resolved,
    sigs: &Sigs,
    fields: Option<&Body>,
    item: ItemId,
) -> R<t::TypedDecl> {
    let it = resolved.world.item(item);
    let decl = resolved.world.file(it.file).parsed.tree.node(it.node);
    require_expanded_derives(resolved, sigs, item, decl)?;
    emit_adt_layout(resolved, sigs, fields, item, false)
}

// A declaration producer reads the fields of its input before the batch
// publishes implementations. A layout supplies no evidence for a derive.
// Export always checks the completed declaration through emit_adt above.
fn emit_adt_layout(
    resolved: &Resolved,
    sigs: &Sigs,
    fields: Option<&Body>,
    item: ItemId,
    guest: bool,
) -> R<t::TypedDecl> {
    let adt = &sigs.adts[&item];
    let world = &resolved.world;
    let it = world.item(item);
    let file = world.file(it.file);
    let decl = file.parsed.tree.node(it.node);
    let empty = Body::default();
    let extra = Extra::default();
    let mut e = Emit::new(
        resolved,
        sigs,
        fields.unwrap_or(&empty),
        &adt.generics,
        adt.file,
    );
    e.extra = Some(&extra);
    e.assumed = &adt.bounds;
    let path = e.path(item_path(resolved, sigs, item));
    // its logical parameters, opaque keys (`types.logical.opaque`) and
    // others (`types.param.index`): locals first, which the field types
    // may name
    e.guest_header = guest || crate::templates::guest_record(resolved, item);
    let mut indices = e.logical_indices(decl, &adt.generics, &adt.logical_tys)?;
    for index in &adt.indices {
        let token = file.parsed.tree.node(index.decl);
        let ty = e.ty(token, index.ty)?;
        e.declare(token, &index.name, ty, false);
        indices.push(t::LogicalParam {
            name: index.name.clone(),
            ty,
            default: None,
            opaque: false,
        });
    }
    // each parameter with the bounds whose receiver it is (`Asset<C:
    // Charter>`); a bound on another type has no place in a type's tree
    let (mut type_params, wheres) = e.type_params(decl, &adt.generics, &adt.bounds, None, true)?;
    if Some(adt.item) == sigs.foreign_adt {
        type_params.iter_mut().for_each(|p| p.maybe_foreign = true);
    }
    if !wheres.is_empty() {
        return unsupported(decl, "a type whose `where` bounds are on other types");
    }
    let kind = match adt.kind {
        crate::items::AdtKind::Struct => {
            // a field's type may name the fields: each is a local, in order
            let named = crate::check::named_fields(decl);
            e.field_params = named.iter().map(|(name, _)| name.index()).collect();
            let dependent = fields.is_some()
                || adt
                    .fields
                    .iter()
                    .any(|f| mentioned_field(&e.view, f.ty).is_some());
            if dependent {
                if named.len() != adt.fields.len() {
                    return unsupported(decl, "a tuple struct with logical code in its fields");
                }
                for (&(name, written), f) in named.iter().zip(&adt.fields) {
                    // a field's type as written, which may name the fields
                    // before it (`t: Token<k>`, `types.param.index`)
                    let ty = if f.proof {
                        e.intern(t::Ty::Prop)
                    } else {
                        e.written_ty(written, f.ty)?
                    };
                    // a proof field's local is never read; its type is
                    // given below
                    e.declare(name, &f.name, ty, false);
                }
            }
            let merged = adt.merged;
            let mut out = Vec::new();
            for (i, f) in adt.fields.iter().enumerate() {
                let written = named.get(i).map(|&(_, ty)| ty);
                let value = sigs.logical_value(e.view.kind(f.ty))
                    || matches!(e.view.kind(f.ty), Kind::Param(j) if adt.generics.get(j as usize).is_some_and(|g|g.logical));
                let permission = f.logical && !f.proof && !value;
                if permission && (!dependent || written.is_none()) {
                    return unsupported(
                        written.unwrap_or(decl),
                        "a permission field without checked indices",
                    );
                }
                let ty = match written {
                    Some(w) if dependent => e.written_ty(w, f.ty)?,
                    _ if f.proof => return unsupported(decl, "a proof field of a tuple struct"),
                    _ => e.ty(decl, f.ty)?,
                };
                out.push(t::FieldDecl {
                    name: if merged {
                        t::merged_side(&f.name).to_string()
                    } else {
                        f.name.clone()
                    },
                    ty,
                    public: matches!(f.vis, proverb_resolve::Vis::Public),
                });
            }
            if dependent {
                for (i, f) in adt.fields.iter().enumerate() {
                    if f.logical {
                        e.locals[indices.len() + i].ty = out[i].ty;
                    }
                }
            }
            let mut fields = out;
            // what a cell holds is written as a field, which no code reaches
            // (`cell.primitive`)
            let cell = match e.lang_item(decl).as_deref() {
                Some("cell.content") => fields.pop().map(|f| f.ty),
                _ => None,
            };
            let at_integers = e.at_integers(decl, item, adt)?;
            e.type_impls(decl)?;
            let locals = std::mem::take(&mut e.locals);
            let align = adt
                .align
                .map(|n| {
                    e.len_key(n, None)
                        .ok_or_else(|| Unsupported::new(decl.index(), "this alignment expression"))
                })
                .transpose()?;
            // coerce.match uses the declaration, even when substituting a
            // type with no bytes for a parameter. A phantom, logical
            // value or empty record is not an ignorable proof or unit.
            let drops = implements_drop(sigs, adt.item);
            let coerce_field = (|| {
                if !adt.fixed_repr?.2 || adt.not_discard || drops || adt.logical {
                    return None;
                }
                let mut field = None;
                for (i, f) in adt.fields.iter().enumerate() {
                    if f.proof
                        || matches!(e.view.kind(f.ty), Kind::Tuple(xs) if e.view.list(xs).is_empty())
                    {
                        continue;
                    }
                    if f.logical
                        || field.is_some()
                        || !crate::repr_bytes(sigs, f.ty, &mut FastMap::default())
                    {
                        return None;
                    }
                    field = Some(i);
                }
                field
            })();
            t::DeclKind::Struct(t::StructDecl {
                fixed_layout: adt.fixed_repr.is_some() || adt.foreign,
                coerce_field,
                ambient: adt.ambient,
                align,
                c_abi: decl.child(K::Extern).is_some(),
                foreign_object: adt.foreign_object,
                merged,
                cell,
                type_params,
                indices,
                fields,
                at_integers,
                tuple: adt.tuple,
                locals,
                // A record holding a share needs a place for ownership and
                // borrowing even though all its fields erase. A logical
                // inductive would allow unrestricted projection and copying.
                logical: adt.logical,
                copy: adt.copy,
                linear: adt.not_discard,
                drops,
                drop: drop_method(sigs, adt.item).map(|id| e.path(fn_path(resolved, sigs, id))),
                derived_drop: adt.derives_drop,
                phantom: adt.phantom,
                sealed: sealed_scope(resolved, adt).map(|path| path.join("::")),
            })
        }
        crate::items::AdtKind::Enum | crate::items::AdtKind::Union => {
            let mut variants = Vec::new();
            for v in &adt.variants {
                let mut fields = Vec::new();
                for (i, ty) in v.payload.iter().enumerate() {
                    fields.push(t::FieldDecl {
                        name: i.to_string(),
                        ty: e.ty(decl, *ty)?,
                        public: true,
                    });
                }
                variants.push((v.name.clone(), fields));
            }
            let mut byte_fields = vec![];
            let byte_writers =
                if adt.kind == crate::items::AdtKind::Union && adt.fixed_repr.is_some() {
                    let mut payloads = Vec::new();
                    for ty in adt.variants.iter().flat_map(|v| &v.payload) {
                        if !payloads.contains(ty) {
                            payloads.push(*ty);
                        }
                    }
                    e.byte_writers(decl, &payloads, &mut byte_fields)?
                } else {
                    vec![]
                };
            e.type_impls(decl)?;
            t::DeclKind::Enum(t::EnumDecl {
                byte_writers,
                byte_fields,
                fixed_layout: adt.fixed_repr.is_some() || adt.foreign,
                type_params,
                variants,
                tag: adt.tag.map(int_ty),
                tag_values: adt.tag_values.clone(),
                logical: adt.logical,
                copy: adt.copy,
                linear: adt.not_discard,
                drops: implements_drop(sigs, adt.item),
                drop: drop_method(sigs, adt.item).map(|id| e.path(fn_path(resolved, sigs, id))),
                derived_drop: adt.derives_drop,
                union: adt.kind == crate::items::AdtKind::Union,
                phantom: adt.phantom,
            })
        }
    };
    Ok(e.finish(path, adt.file, it.node, kind))
}

/// The module whose code sees the type and every field, when either is
/// not visible everywhere (`mod.vis`): the narrowest reach among the
/// type and its fields, as a module path; the package's root module for a field
/// visible in its package. A field with no visibility is visible in its
/// module here: the core checks modules, and the file rule stays with
/// type checking (`perm.struct`).
pub(crate) fn sealed_scope<'r>(
    resolved: &'r Resolved,
    adt: &crate::items::AdtSig,
) -> Option<&'r [String]> {
    use proverb_resolve::Vis;
    let world = &resolved.world;
    let path = &world.module(world.file(adt.file).module).path;
    let depth = adt
        .fields
        .iter()
        .map(|f| f.vis)
        .chain(std::iter::once(world.item(adt.item).vis))
        .filter_map(|vis| match vis {
            Vis::Public => None,
            Vis::File | Vis::Module => Some(path.len()),
            Vis::Ancestor(up) => Some(path.len().saturating_sub(up)),
            Vis::Package => Some(path.len().min(1)),
        })
        .max()?;
    Some(&path[..depth.min(path.len())])
}

/// Whether a declaration implements `Drop`.
/// The `drop` method of a type's `Drop` implementation.
fn drop_method(sigs: &Sigs, item: ItemId) -> Option<FnId> {
    // `drop` is the trait's one member
    sigs.drop_impl(item)?.methods.first().copied()
}

fn implements_drop(sigs: &Sigs, item: ItemId) -> bool {
    sigs.drop_impl(item).is_some()
}

pub type Export = (u32, Result<t::TypedDecl, Unsupported>);
pub type SharedTree = Result<std::sync::Arc<t::TypedDecl>, Unsupported>;
pub type SharedExport = (u32, SharedTree);

/// Transfer the worker output without deep-copying a retained tree.
pub fn into_shared(resolved: &Resolved, checked: crate::Checked) -> Vec<SharedExport> {
    into_shared_using(resolved, checked, None)
}

/// Like [`into_shared`], with a compiler for code builders when the
/// client retained bodies instead of exporting them on the workers.
pub fn into_shared_using(
    resolved: &Resolved,
    mut checked: crate::Checked,
    prepare: Option<macro_code::Prepare>,
) -> Vec<SharedExport> {
    checked
        .exported
        .take()
        .map(|trees| {
            trees
                .iter()
                .filter(|e| crate::templates::visible(resolved, &checked.sigs, e))
                .cloned()
                .collect()
        })
        .unwrap_or_else(|| {
            emit_all_using(resolved, &checked, prepare)
                .into_iter()
                .map(|(file, tree)| (file, tree.map(std::sync::Arc::new)))
                .collect()
        })
}

/// Take the ordered trees without visiting the declarations again.
pub fn into_trees(resolved: &Resolved, mut checked: crate::Checked) -> Vec<Export> {
    checked
        .exported
        .take()
        .map(|trees| {
            trees
                .iter()
                .filter(|e| crate::templates::visible(resolved, &checked.sigs, e))
                .cloned()
                .map(|(f, t)| (f, t.map(std::sync::Arc::unwrap_or_clone)))
                .collect()
        })
        .unwrap_or_else(|| emit_all(resolved, &checked))
}

/// The typed trees of every declaration of the packages that are not the
/// standard library: structs and enums, then traits, by item; then `impl`
/// blocks, then functions, in the order of the signatures. Each is a tree
/// or why there is none.
pub fn emit_all(resolved: &Resolved, checked: &crate::Checked) -> Vec<(u32, R<t::TypedDecl>)> {
    emit_all_using(resolved, checked, None)
}

/// When the source trees were retained, rebuild the private program
/// from those bodies. Verification must not read worker exports, resident
/// templates or a previous revision's results.
pub fn emit_all_using(
    resolved: &Resolved,
    checked: &crate::Checked,
    prepare: Option<macro_code::Prepare>,
) -> Vec<(u32, R<t::TypedDecl>)> {
    if let Some(trees) = &checked.exported {
        return trees
            .iter()
            .filter(|e| crate::templates::visible(resolved, &checked.sigs, e))
            .map(|(f, t)| (*f, t.as_deref().cloned().map_err(Clone::clone)))
            .collect();
    }
    emit_where(resolved, checked, 1, prepare, |file| {
        !resolved.world.beside_std(file)
    })
    .into_iter()
    .map(|(file, _, tree)| (file, tree))
    .collect()
}

/// The typed trees of the standard library's declarations, in the order
/// of [`emit_all`]. The standard library is checked once, as a package of
/// its own, and joined with each program after.
pub fn emit_std(resolved: &Resolved, checked: &crate::Checked) -> Vec<(u32, R<t::TypedDecl>)> {
    emit_std_named(resolved, checked, 1)
        .into_iter()
        .map(|(file, _, tree)| (file, tree))
        .collect()
}

/// [`emit_std`], with each declaration's name, which a declaration that
/// has no tree also has: its kind (`type`, `trait`, `impl` or `fn`) and
/// its canonical path. The kind tells an inherent `impl` from its type,
/// which share a path. `threads` is a worker count (0 uses every core).
pub fn emit_std_named(
    resolved: &Resolved,
    checked: &crate::Checked,
    threads: usize,
) -> Vec<(u32, String, R<t::TypedDecl>)> {
    emit_std_named_using(resolved, checked, threads, None)
}

/// Export a source library with the same checked macro backend as the client.
pub fn emit_std_named_using(
    resolved: &Resolved,
    checked: &crate::Checked,
    threads: usize,
    prepare: Option<macro_code::Prepare>,
) -> Vec<(u32, String, R<t::TypedDecl>)> {
    emit_where(resolved, checked, threads, prepare, |file| {
        resolved.world.beside_std(file)
    })
}

/// The type arguments a struct or an enum is applied to, where the types
/// of its parts name its parameters.
struct Application<'s> {
    args: Vec<Ty>,
    known: Vec<t::TyId>,
    /// what the parameters in `args` stand for
    outer: Option<&'s Application<'s>>,
}

/// A value that one literal writes.
fn literal(value: &ConstValue) -> Option<t::Lit> {
    match value {
        ConstValue::Int(v) => Some(t::Lit::Int(v.to_string())),
        ConstValue::Char(c) => Some(t::Lit::Char(*c as u32)),
        ConstValue::Bool(b) => Some(t::Lit::Bool(*b)),
        _ => None,
    }
}

fn emit_static(
    resolved: &Resolved,
    sigs: &Sigs,
    types: Option<&Body>,
    id: ItemId,
) -> R<t::TypedDecl> {
    let item = resolved.world.item(id);
    let reader = crate::items::Reader::new(resolved);
    let decl = reader.node(item.file, item.node);
    let Ok(value) = crate::constants::item_value(&reader, sigs, id) else {
        return unsupported(decl, "this static initializer");
    };
    let empty = Body::default();
    let extra = Extra::default();
    let mut e = Emit::new(resolved, sigs, types.unwrap_or(&empty), &[], item.file);
    e.extra = Some(&extra);
    let path = e.path(item_path(resolved, sigs, id));
    let named = sigs.values[&id];
    let declared = sigs.declared(&reader, id).unwrap_or(named);
    let value_ty = match decl
        .children()
        .find(|c| crate::items::is_type_node(c.kind()))
    {
        Some(written) => e.written_ty(written, declared)?,
        None => e.ty(decl, declared)?,
    };
    let ty = match e.view.kind(named) {
        // the type of the name of a `static mut` (`static.mut.handle`)
        Kind::Adt(handle, _) if named != declared => {
            let path = e.path(item_path(resolved, sigs, handle));
            let ty = e.intern(t::Ty::Adt {
                path,
                args: vec![value_ty],
                indices: vec![],
            });
            e.note_bounds(ty, named);
            ty
        }
        _ => value_ty,
    };
    let at = crate::constants::initializer(decl).unwrap_or(decl);
    let mut init = e.constant_expr(at, &value, declared, None)?;
    // the type as it is written, which may hold logical arguments
    init.ty = value_ty;
    e.type_impls(decl)?;
    Ok(e.finish(
        path,
        item.file,
        item.node,
        t::DeclKind::Static {
            ty,
            mutable: decl.child(K::Mut).is_some(),
            shared: crate::statics::is_shared(
                &reader,
                sigs,
                &crate::check::item_scope(item, declared),
                id,
            ),
            init,
        },
    ))
}

/// A declaration whose tree can be completed without any function
/// body. Variant order is the publication order shared with batch export.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Header {
    Adt(ItemId),
    Static(ItemId),
    Trait(ItemId),
    Impl(usize),
    Prop(ItemId),
    Perm(ItemId),
}

impl Header {
    pub(super) fn item(resolved: &Resolved, sigs: &Sigs, id: ItemId) -> Option<Self> {
        Some(match resolved.world.item(id).kind {
            ItemKind::Struct | ItemKind::Enum | ItemKind::Union if sigs.adts.get(&id).is_some() => {
                Self::Adt(id)
            }
            ItemKind::Interface if sigs.traits.get(&id).is_some() => Self::Trait(id),
            ItemKind::Static if sigs.values.get(&id).is_some() => Self::Static(id),
            ItemKind::Prop => Self::Prop(id),
            // Only opaque permissions. The prelude supplies std's Share.
            ItemKind::Perm if sigs.props.get(&id).is_some() => Self::Perm(id),
            _ => return None,
        })
    }

    pub(super) fn source(self, resolved: &Resolved, sigs: &Sigs) -> (FileId, u32) {
        match self {
            Self::Impl(i) => (sigs.impls[i].file, sigs.impls[i].node),
            Self::Adt(id)
            | Self::Static(id)
            | Self::Trait(id)
            | Self::Prop(id)
            | Self::Perm(id) => {
                let item = resolved.world.item(id);
                (item.file, item.node)
            }
        }
    }

    fn label(self, resolved: &Resolved, sigs: &Sigs) -> String {
        match self {
            Self::Adt(id) => format!("type {}", item_path(resolved, sigs, id)),
            Self::Static(id) => format!("static {}", item_path(resolved, sigs, id)),
            Self::Trait(id) => format!("trait {}", item_path(resolved, sigs, id)),
            Self::Impl(i) => format!(
                "impl {}",
                impl_path(resolved, sigs, crate::items::ImplId(i as u32))
            ),
            Self::Prop(id) => format!("prop {}", item_path(resolved, sigs, id)),
            Self::Perm(id) => format!("perm {}", item_path(resolved, sigs, id)),
        }
    }

    pub(super) fn emit(
        self,
        resolved: &Resolved,
        sigs: &Sigs,
        fields: Option<&Body>,
        associated: &[Option<Body>],
    ) -> R<t::TypedDecl> {
        match self {
            Self::Adt(id) => emit_adt(resolved, sigs, fields, id),
            Self::Static(id) => emit_static(resolved, sigs, fields, id),
            Self::Trait(id) => emit_trait(resolved, sigs, id),
            Self::Impl(i) => emit_impl(
                resolved,
                sigs,
                fields,
                associated,
                crate::items::ImplId(i as u32),
            ),
            Self::Prop(id) => emit_prop(resolved, sigs, fields, id),
            Self::Perm(id) => emit_perm(resolved, sigs, id),
        }
    }
}

pub(super) fn headers(
    resolved: &Resolved,
    sigs: &Sigs,
    start: crate::DeclStart,
    wanted: impl Fn(FileId) -> bool,
) -> Vec<Header> {
    let world = &resolved.world;
    let mut out = Vec::new();
    for (i, imp) in sigs.impls.iter().enumerate().skip(start.impls) {
        if wanted(sigs.publication_file(world, Some(crate::items::ImplId(i as u32)), imp.file)) {
            out.push(Header::Impl(i));
        }
    }
    for (id, item) in world.items.iter_from(start.items) {
        if !wanted(item.file) {
            continue;
        }
        if let Some(header) = Header::item(resolved, sigs, id) {
            out.push(header);
        }
    }
    out.sort_unstable();
    out
}

fn non_functions(
    resolved: &Resolved,
    checked: &crate::Checked,
    wanted: impl Fn(FileId) -> bool,
) -> Vec<(u32, String, R<t::TypedDecl>)> {
    let sigs = &checked.sigs;
    headers(resolved, sigs, crate::DeclStart::default(), wanted)
        .into_iter()
        .filter(|header| {
            let (file, at) = header.source(resolved, sigs);
            !crate::templates::guest_header(resolved, file, at)
        })
        .map(|header| {
            let fields = match header {
                Header::Adt(id) | Header::Static(id) | Header::Prop(id) => {
                    checked.written_types.get(&id)
                }
                Header::Impl(i) => checked.impl_headers.get(&i),
                _ => None,
            };
            let associated = match header {
                Header::Impl(i) => checked.associated.get(i).map_or(&[][..], Vec::as_slice),
                _ => &[],
            };
            (
                header.source(resolved, sigs).0.0,
                header.label(resolved, sigs),
                header.emit(resolved, sigs, fields, associated),
            )
        })
        .collect()
}

pub(super) fn function_using(
    resolved: &Resolved,
    sigs: &Sigs,
    id: FnId,
    body: Option<&Body>,
    context: Placement<'_>,
) -> R<(t::TypedDecl, SignatureEnd)> {
    let f = &sigs.fns[id.0 as usize];
    if f.owner.is_some()
        && sigs.generated_fn(id).is_some()
        && let Some(body) = body
    {
        return emit_with_form(resolved, sigs, body, id, f, None, Some(context));
    }
    if let Some(body) = body {
        return emit_function(resolved, sigs, body, id, Some(context));
    }
    function(resolved, sigs, id, body)
}

pub(super) fn function(
    resolved: &Resolved,
    sigs: &Sigs,
    id: FnId,
    body: Option<&Body>,
) -> R<(t::TypedDecl, SignatureEnd)> {
    if let Some(body) = body {
        return emit_function(resolved, sigs, body, id, None);
    }
    let f = &sigs.fns[id.0 as usize];
    let has_body = resolved
        .world
        .file(f.file)
        .parsed
        .tree
        .node(f.node)
        .child(K::Block)
        .is_some_and(|b| !crate::check::elided(b));
    if has_body {
        return Err(Unsupported::new(
            f.node,
            "a function whose body was not checked",
        ));
    }
    emit_function(resolved, sigs, &Body::default(), id, None)
}

/// The declarations of the files `wanted`, in source order. `threads`
/// workers write the functions (0 uses every core); the result does not
/// depend on how many.
fn emit_where(
    resolved: &Resolved,
    checked: &crate::Checked,
    threads: usize,
    prepare: Option<macro_code::Prepare>,
    wanted: impl Fn(FileId) -> bool,
) -> Vec<(u32, String, R<t::TypedDecl>)> {
    let sigs = &checked.sigs;
    let mut out = non_functions(resolved, checked, &wanted);
    let mut templates = crate::templates::Templates::default();
    if let Err((file, node, what, reason)) =
        templates.include_library(resolved, sigs, prepare, &wanted, None)
    {
        out.push((
            file.0,
            what.into(),
            Err(Unsupported {
                node,
                what: reason,
                problem: Some(SourceProblem::MacroExpansion),
            }),
        ));
        return out;
    }
    let mut program = macro_code::Program::default();
    for &i in &sigs.macro_fns {
        let f = &sigs.fns[i];
        if !wanted(f.file) {
            continue;
        }
        let id = FnId(i as u32);
        let body = checked.bodies.get(i).and_then(Option::as_ref);
        let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
        if sigs.computation(f, decl).is_some() {
            // A tree-only export has no guest backend. Library producers
            // are not runtime declarations. Leave them unbound so that a
            // use still fails at placement, without suppressing unrelated
            // trees merely because the library defines a derive.
            if prepare.is_none() && resolved.world.beside_std(f.file) {
                continue;
            }
            let built = body
                .ok_or_else(|| Unsupported::new(f.node, "missing checked macro body"))
                .and_then(|body| program.add(resolved, sigs, body, id));
            if let Err(error) = built {
                out.push((f.file.0, fn_path(resolved, sigs, id), Err(error)));
                return out;
            }
            continue;
        }
        let tree = function(resolved, sigs, id, body).map(|(tree, _)| std::sync::Arc::new(tree));
        if let Err(err) = &tree {
            out.push((
                f.file.0,
                format!("macro {}", fn_path(resolved, sigs, id)),
                Err(err.clone()),
            ));
        }
        templates.insert(resolved, sigs, i, Some(&tree), None);
    }
    if let Some(id) = program
        .entries
        .first()
        .map(|(id, _)| *id)
        .or_else(|| program.producers.first().copied())
    {
        let expand = prepare
            .ok_or_else(|| "this export has no macro evaluator".to_string())
            .and_then(|run| {
                let roots = sigs.macro_fns.iter().copied().filter(|&i| {
                    let f = &sigs.fns[i];
                    wanted(f.file)
                        && sigs
                            .computation(f, resolved.world.file(f.file).parsed.tree.node(f.node))
                            .is_some()
                });
                let graph = crate::templates::ordinary::Ordinary::collect(
                    resolved,
                    sigs,
                    roots.map(|i| (i, checked.bodies.get(i).and_then(Option::as_ref))),
                )
                .map_err(|rejection| rejection.reason)?;
                for i in graph.functions() {
                    program
                        .include_result(resolved, sigs, i)
                        .map_err(|e| e.what)?;
                    let body = checked.bodies.get(i).and_then(Option::as_ref);
                    let id = FnId(i as u32);
                    let tree = shared_tree(resolved, sigs, id, body, || {
                        function(resolved, sigs, id, body).map(|(tree, _)| tree)
                    })
                    .map_err(|err| err.what)?;
                    if let Some(body) = body {
                        program.include_calls(
                            resolved,
                            sigs,
                            body.calls.values().map(|c| c.function),
                        );
                    }
                    program.runs.push(tree);
                }
                program
                    .prepare_with(resolved, sigs, run)
                    .map_err(|err| err.reason)
            });
        let expand = match expand {
            Ok(expand) => expand,
            Err(reason) => {
                let f = &sigs.fns[id.0 as usize];
                out.push((
                    f.file.0,
                    fn_path(resolved, sigs, id),
                    Err(Unsupported::new(f.node, reason)),
                ));
                return out;
            }
        };
        for id in program.producers {
            templates.insert(resolved, sigs, id.0 as usize, None, Some(&expand));
        }
        for (id, signature) in program.entries {
            let tree = Ok(std::sync::Arc::new(signature));
            templates.insert(resolved, sigs, id.0 as usize, Some(&tree), Some(&expand));
        }
    }
    // ConstArray and all its methods are private to macro evaluation.
    // Export checked array bodies on demand with their host operations.
    // Other defined methods (including fragment proofs) remain public.
    let array = resolved.world.lang_item("macros.const_array");
    let error = resolved.world.lang_item("macros.error");
    let name = resolved.world.lang_item("macros.name");
    let stmts = resolved.world.lang_item("macros.fragments");
    let var = resolved.world.lang_item("macros.var");
    let variant = resolved.world.lang_item("macros.variant");
    let declaration = resolved.world.lang_item("macros.decl");
    let concat = resolved
        .world
        .lang_item("macros.concat")
        .and_then(|id| sigs.fn_of_item.get(&id));
    let fns: Vec<_> = (sigs.fns.numbered())
        .filter(|(id, f)| {
            f.restated_by.is_none()
                && wanted(sigs.publication_file(&resolved.world, f.owner, f.file))
                && !sigs.is_template(id.0 as usize)
                && Some(id) != concat
                && !(resolved.world.beside_std(f.file)
                    && f.self_ty.is_some_and(|ty| {
                        let Kind::Adt(item, _) = sigs.interner.global_kind(ty) else {
                            return false;
                        };
                        if Some(item) == array {
                            return true;
                        }
                        if ![error, name, stmts, var, variant, declaration].contains(&Some(item)) {
                            return false;
                        }
                        let file = resolved.world.file(f.file);
                        let decl = file.parsed.tree.node(f.node);
                        decl.child(K::Block).is_none()
                            && proverb_resolve::lang_attr(decl, &file.text)
                                .is_some_and(|attr| attr.starts_with("macros."))
                    }))
        })
        .collect();
    out.extend(proverb_work::map_items(fns.len(), threads, |k| {
        let (id, f) = fns[k];
        let i = id.0 as usize;
        let body = checked
            .bodies
            .get(i)
            .and_then(Option::as_ref)
            .or_else(|| checked.logical.get(i).and_then(Option::as_ref));
        (
            f.file.0,
            format!("fn {}", fn_path(resolved, sigs, id)),
            function_using(
                resolved,
                sigs,
                id,
                body,
                (&templates, &crate::templates::Counts::default()),
            )
            .and_then(|(mut tree, _)| {
                templates.place(resolved, &mut tree, &crate::templates::Counts::default())?;
                Ok(tree)
            }),
        )
    }));
    out
}

/// Whether every part of `p` is named or a literal, so that it reads as a
/// term (`ops.match.named`).
fn fully_named(p: &t::Pat) -> bool {
    match &p.kind {
        // a binding by value or by `&` names the part (`ops.match.named`)
        t::PatKind::Bind {
            mode: t::BindMode::ByValue | t::BindMode::ByRef,
            sub: None,
            ..
        }
        | t::PatKind::Lit(_) => true,
        t::PatKind::Bind { sub: Some(sub), .. } => fully_named(sub),
        t::PatKind::Variant { fields, .. } => fields.iter().all(fully_named),
        t::PatKind::Struct {
            fields,
            rest: false,
        } => fields.iter().all(|(_, q)| fully_named(q)),
        _ => false,
    }
}

/// The expressions whose value is the value of `n`: through blocks'
/// tails, parentheses and the branches of `if` and `match`.
/// The places an accessor's body yields; `places` where its result is a
/// tuple of places, whose components a tuple expression yields one by one
/// (`fn.accessor.one`).
fn yielded<'a>(n: Node<'a>, places: bool, out: &mut HashSet<u32>) {
    fn inner<'a>(n: Node<'a>) -> Option<Node<'a>> {
        n.children().find(|c| !c.is_token())
    }
    match n.kind() {
        K::Block => {
            let Some(last) = n.children().filter(|c| !c.is_token()).last() else {
                return;
            };
            match last.kind() {
                K::ExprStmt if last.child(K::Semi).is_none() => {
                    if let Some(e) = inner(last) {
                        yielded(e, places, out);
                    }
                }
                k if is_expr(k) => yielded(last, places, out),
                _ => {}
            }
        }
        K::ParenExpr => {
            if let Some(e) = inner(n) {
                yielded(e, places, out);
            }
        }
        K::IfExpr => {
            for c in n.children() {
                if matches!(c.kind(), K::Block | K::IfExpr) {
                    yielded(c, places, out);
                }
            }
        }
        K::MatchExpr => {
            for arm in n.children().filter(|c| c.kind() == K::MatchArm) {
                if let Some(body) = arm.children().filter(|c| is_expr(c.kind())).last() {
                    yielded(body, places, out);
                }
            }
        }
        K::TupleExpr if places => {
            out.insert(n.index());
            for c in n.children().filter(|c| is_expr(c.kind())) {
                out.insert(c.index());
            }
        }
        _ => {
            out.insert(n.index());
        }
    }
}

/// The value of each `return` in `n`, outside closures: what it yields.
fn returned(n: Node<'_>, places: bool, out: &mut HashSet<u32>) {
    for c in n.children() {
        match c.kind() {
            K::ClosureExpr => {}
            K::ReturnExpr => {
                if let Some(v) = c.children().find(|c| !c.is_token()) {
                    yielded(v, places, out);
                }
            }
            _ => returned(c, places, out),
        }
    }
}

/// A function's results as typed trees declare them: its logical results
/// (`-> (key: Lifetime, ..)`), the run-time result type, and the named
/// result or its named parts.
/// Whether `t` names the named result `r` as a logical type argument.
/// The field of its struct that `t` takes as a logical argument, if it does.
pub(crate) fn mentioned_field(view: &View<'_>, t: Ty) -> Option<u32> {
    match view.kind(t) {
        Kind::FieldParam(i) => Some(i),
        Kind::Tuple(l) | Kind::Adt(_, l) | Kind::Std(_, l) => {
            view.list(l).iter().find_map(|&t| mentioned_field(view, t))
        }
        Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) | Kind::Entry(e, _) => {
            mentioned_field(view, e)
        }
        _ => None,
    }
}

/// Whether a name in `n` refers to the declaration `decl`.
fn names_decl(reader: &crate::items::Reader<'_>, file: FileId, n: Node<'_>, decl: u32) -> bool {
    n.children().any(|c| {
        if c.is_token() {
            matches!(reader.def(file, c.index()), Some(Def::Local(l)) if l.decl == decl)
        } else {
            names_decl(reader, file, c, decl)
        }
    })
}

/// Whether `t`, `depth` tuple types inside the parts of a tuple, names its
/// component `r` as a logical type argument.
fn mentions_component(view: &View<'_>, t: Ty, depth: u32, r: u32) -> bool {
    match view.kind(t) {
        Kind::Component(d, i) => d == depth && i == r,
        Kind::Tuple(l) => view
            .list(l)
            .iter()
            .any(|&t| mentions_component(view, t, depth + 1, r)),
        Kind::Adt(_, l) | Kind::Std(_, l) => view
            .list(l)
            .iter()
            .any(|&t| mentions_component(view, t, depth, r)),
        // the member's own arguments, `Inside<k>`, are part of the type
        Kind::Associated(_, _, args, own) => [args, own]
            .into_iter()
            .flat_map(|l| view.list(l))
            .any(|&t| mentions_component(view, t, depth, r)),
        Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) | Kind::Entry(e, _) => {
            mentions_component(view, e, depth, r)
        }
        _ => false,
    }
}

/// A part of a written result list: the part, its name and its type.
type ResultPart<'a> = (Node<'a>, Option<Node<'a>>, Option<Node<'a>>);

struct Results {
    logical: Vec<t::LocalId>,
    ret: t::TyId,
    result: Option<t::LocalId>,
    parts: Vec<t::LocalId>,
}

/// The body of a `for` loop: as written, with its `else` block, or one the
/// caller built (`for_loop`).
pub(crate) enum ForBody<'a> {
    Written {
        body: Node<'a>,
        els: Option<Node<'a>>,
    },
    /// The quote to append on each pass through a template's `$for`.
    Fill {
        template: Node<'a>,
        local: t::LocalId,
        ty: t::TyId,
    },
}
