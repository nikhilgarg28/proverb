//! Elaboration of typed declarations into chapter 13 Core
//! (`core.syntax.*`): the stage that reads the typed tree of one
//! declaration and the frozen view of the others ([`Env`]) and writes its
//! Core, so that a declaration elaborates the same whatever the number of
//! threads.
//!
//! A Core statement holds the rest of its block, so a body is built as a
//! stack of frames, each a statement waiting for its rest, closed by the
//! statement that ends the chain (`return`, `jump`, `continue`, `break`,
//! `abort`, or a `case` whose arms all end). An `if` becomes a join point
//! whose body is the code after it and whose rest is the `case`; a loop
//! becomes `loop` with its exit as the code after it.
//!
//! Join points and loops list the locals an arm writes and that are whole
//! at every arrival: those carry their new value past the join. A local an
//! arm moves, or that is whole on one path only, is unavailable after it.
//!
//! What this stage does not cover yet is reported, by the source node, as
//! [`Unsupported`]; nothing is guessed.

use std::collections::{BTreeMap, BTreeSet};

use proverb_core::layered::{LayeredMap, LayeredSet, LayeredVec};
use std::fmt;
use std::mem;
use std::sync::Arc;

use proverb_core::chapter13 as c;
use proverb_store::terms::Store;
use proverb_typed as t;

mod arrays;
mod contracts;
mod fuel;
mod holes;
mod linear;
mod logic;
mod opening;
mod ranges;
mod repair;
mod search;
mod steps;
pub use steps::PermStep;
mod unused;

use ranges::Values;
pub use search::FactSearch;
pub use unused::{UNUSED_NEED, unused_entries};
#[cfg(test)]
mod tests;

/// A runtime member of a trait, by the path of its declaration.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Member {
    pub r#trait: String,
    pub name: String,
    /// The number of the trait's type arguments, the receiver first: the
    /// first so many of a call's types are the trait's, the rest the
    /// member's own.
    pub trait_arity: usize,
    /// The number of the trait's index parameters (`types.logical.opaque`):
    /// the first so many of a call's logical arguments are the trait's.
    #[serde(default)]
    pub trait_indices: usize,
}

/// A struct's fields in declaration order, with whether each is logical.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct StructFields {
    pub fields: Vec<(String, bool)>,
}

/// What elaborating one declaration may know of the others: built once
/// from their headers before any body is elaborated, and frozen.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Env {
    /// The width of `usize` and `isize` on the target.
    pub pointer_width: u32,
    pub members: LayeredMap<String, Member>,
    pub structs: LayeredMap<String, StructFields>,
    /// Permission types, by path: values of these types are logical.
    pub perms: LayeredSet<String>,
    /// Per-parameter choice of a checked charter witness (true) or a
    /// payload snapshot (false), followed by the number of written indices.
    pub record_indices: LayeredMap<String, (Vec<bool>, usize)>,
    /// The same nominal indices on a sealed permission. Never add
    /// such a permission to the tables for packing or projection.
    #[serde(default)]
    sealed_indices: LayeredMap<String, (Vec<bool>, usize)>,
    /// The same state and authority fields the kernel uses to
    /// generate checked constructors and destructors.
    pub records: LayeredMap<String, c::PermRecord>,
    /// The public snapshot type with free index names. Logical terms
    /// are elaborated before they have a term store.
    record_snapshots: LayeredMap<String, c::TmTree>,
    /// Records with a uniform agreement step covering every instance.
    record_laws: LayeredSet<String>,
    record_requests: LayeredMap<String, contracts::Requests>,
    /// Each enum's variants in declaration order, with the number of
    /// runtime fields of each.
    pub enums: LayeredMap<String, Vec<(String, usize)>>,
    /// The structs and enums as Core declares them, for deciding which
    /// values need a drop (`core.ctx.drop`).
    pub adts: (LayeredVec<c::StructDecl>, LayeredVec<c::EnumDecl>),
    /// The `drop` function of each `Drop` implementation, by path
    /// (`core.check.drop-def`).
    pub drop_fns: LayeredSet<String>,
    /// The logical structs and enums, by path (`core.decl.inductive`).
    pub logical_adts: LayeredMap<String, LogicalAdt>,
    /// The models of runtime structs and enums, by the declaration's path:
    /// an inductive type over the models of the type parameters, with the
    /// declaration's variants (`mk` for a struct), each field's model in
    /// place of the field (`logic.model`). A recursive declaration, or one
    /// with a field whose model is not represented, has none.
    pub models: LayeredMap<String, LogicalAdt>,
    pub model_inductives: LayeredVec<proverb_core::proof_kernel::Inductive>,
    /// Each logic fn's type and value as Core terms, by path, lowered once:
    /// its definition, and what `unfold!` of a call of it unfolds to
    /// (`logic.unfold`).
    pub logic_fns: LayeredMap<String, LogicDef>,
    /// Each logic fn's type, lowered before any body.
    pub logic_types: LayeredMap<String, c::TmTree>,
    /// How many entries each function's `gives` has, by path: a call binds
    /// a name for each (`core.check.call`).
    pub gives: LayeredMap<String, usize>,
    /// Guarantees mentioning a final value are bound at release.
    #[serde(default)]
    pub accessor_finals: LayeredMap<String, usize>,
    /// The functions that are the language item "abort", by path.
    pub abort_fns: LayeredSet<String>,
    /// Only the standard slot has the empty-constructor repetition rule.
    #[serde(default)]
    pub slot_type: Option<String>,
    /// The standard same-mode slot accessors.
    #[serde(default)]
    pub slot_views: LayeredSet<String>,
    /// The accessors, by path: a call of one is a hold
    /// (`elab.accessor-extent`).
    #[serde(default)]
    pub accessors: LayeredSet<String>,
    /// The accessors that yield a tuple of places (`fn.accessor.one`): a
    /// call of one holds a tuple whose components are the places.
    #[serde(default)]
    pub tuple_accessors: LayeredSet<String>,
    /// The language item "unreachable": a call of it is Core's `absurd`.
    pub unreachable_fns: LayeredSet<String>,
    /// The logic fn that is the language item "logic.pow": the power Core
    /// states shifts with (`Lang.pow`).
    pub pow_fn: Option<String>,
    /// The interface of each trait with logical members, by the trait's
    /// path (`core.check.trait`).
    pub interfaces: LayeredMap<String, Interface>,
    /// The paths of the logic fns, a trait's logical members included.
    pub logic_decls: LayeredSet<String>,
    /// Each implementation's members, by its path: member name to the
    /// path of the item that implements it.
    pub impl_members: LayeredMap<String, BTreeMap<String, String>>,
    /// Each implementation's witness and its associated types' snapshot
    /// types, by its path, where its trait has logical members.
    pub witnesses: LayeredMap<String, (c::TmTree, Vec<c::TmTree>)>,
    /// Each run-time fn with generic logical parameters and proof
    /// parameters, by its path: those parameters' names and the proof
    /// parameters' propositions over them, from which a call finds the
    /// arguments it leaves out.
    pub fn_proofs: LayeredMap<String, (Vec<String>, Vec<c::TmTree>)>,
    /// Each logic fn's type parameters with their bounds' traits and the
    /// associated types each bound fixes (`T: Tr<N = U>`), in order, by its
    /// path: what a call passes before its arguments.
    pub logic_generics: LayeredMap<String, Vec<LogicGeneric>>,
    /// How each pure function receives the snapshots in its signature.
    #[serde(default)]
    pub logic_snapshots: LayeredMap<String, LogicSnapshots>,
    /// Each trait's associated types, by its path: what a `where` bound
    /// naming it hides (`gen.trait.where`).
    pub trait_assocs: LayeredMap<String, Vec<String>>,
    /// The std declarations bound to the prelude's by language item, by
    /// path: the prelude's name for each (`Charter`, `Asset`, `Deed`,
    /// `Deed::split`). Core checks each equals the prelude's
    /// (`core.check.bound`).
    #[serde(default)]
    pub bound: LayeredMap<String, String>,
    /// Each permission step, by its path: what a call of it passes
    /// (`fn.erase`).
    #[serde(default)]
    pub steps: LayeredMap<String, PermStep>,
    /// Each run-time struct's logical fields' types as trees, by its path:
    /// what its snapshot's shape reads them at, a type parameter `a`'s
    /// model type the variable `a::model` (`types.logical.model`).
    #[serde(default)]
    pub logical_fields: LayeredMap<String, Vec<(String, c::TmTree)>>,
    /// Each struct with its own model, by its path: the model type over its
    /// type parameters' variables and the definition that reads a snapshot
    /// into it (`types.logical.model.replace`).
    #[serde(default)]
    pub own_models: LayeredMap<String, OwnModel>,
    /// The `model` functions of the `Model` implementations that give
    /// structs their own models: definitions over their type parameters'
    /// snapshot types, model types and model functions.
    #[serde(default)]
    pub own_model_fns: LayeredSet<String>,
}

/// A struct's own model, as [`Env::own_models`] holds it.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct OwnModel {
    pub ty: c::TmTree,
    pub r#fn: String,
}

impl Env {
    /// The theorem `forall n, pow(2, n) = pow2(n)` ([`pow2_lemma`]), where
    /// the standard library's power is known.
    pub fn pow2_lemma(&self) -> Option<String> {
        self.pow_fn.as_deref().map(pow2_lemma)
    }

    /// The same view, all of it shared by its clones: a build extends a
    /// clone of the library's view with its own declarations, copying
    /// none of the library's ([`crate::layered`]).
    pub fn freeze(&mut self) {
        self.adts.0.freeze();
        self.adts.1.freeze();
        self.model_inductives.freeze();
        self.members.freeze();
        self.structs.freeze();
        self.perms.freeze();
        self.record_indices.freeze();
        self.sealed_indices.freeze();
        self.records.freeze();
        self.record_snapshots.freeze();
        self.record_laws.freeze();
        self.record_requests.freeze();
        self.enums.freeze();
        self.drop_fns.freeze();
        self.logical_adts.freeze();
        self.models.freeze();
        self.logic_fns.freeze();
        self.logic_types.freeze();
        self.gives.freeze();
        self.accessor_finals.freeze();
        self.abort_fns.freeze();
        self.slot_views.freeze();
        self.accessors.freeze();
        self.tuple_accessors.freeze();
        self.unreachable_fns.freeze();
        self.interfaces.freeze();
        self.logic_decls.freeze();
        self.impl_members.freeze();
        self.witnesses.freeze();
        self.fn_proofs.freeze();
        self.logic_generics.freeze();
        self.logic_snapshots.freeze();
        self.trait_assocs.freeze();
        self.bound.freeze();
        self.steps.freeze();
        self.logical_fields.freeze();
        self.own_models.freeze();
        self.own_model_fns.freeze();
    }

    /// Every term and shape id it holds, replaced as `m` says; the rest of
    /// what it knows is trees.
    pub fn ids(&mut self, m: &mut dyn c::ids::Ids) {
        self.adts.0.iter_mut().for_each(|d| d.ids(m));
        self.adts.1.iter_mut().for_each(|d| d.ids(m));
        self.records.values_mut().for_each(|r| r.ids(m));
        self.steps.values_mut().for_each(|s| s.sig.ids(m));
    }
}

/// The prelude declaration a std language item names, if it binds one
/// (`core.check.bound`): Core checks std's declaration is the prelude's.
pub(crate) fn bound_name(lang: &str) -> Option<String> {
    let name = match lang {
        "charter" => "Charter",
        "asset" => "Asset",
        "mem.addr" => "Addr",
        "mem.cell_id" => "CellId",
        "deed" => "Deed",
        // the logical twin of array and slice contents (RFC 0031)
        "list" => "List",
        _ => return lang.strip_prefix("deed.").map(|r| format!("Deed::{r}")),
    };
    Some(name.to_string())
}

/// A logic fn's type parameter: its name and each bound's trait with the
/// associated types that bound fixes.
pub type LogicGeneric = (String, Vec<(String, Vec<String>)>);

/// A snapshot-only payload needs no model. Its existing type binder
/// denotes the exact snapshot, including when a record cannot supply a
/// model at all. Pointees and parameters used both ways have a separate
/// snapshot binder so the model and snapshot can differ.
#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LogicSnapshots {
    direct: Vec<usize>,
    extra: Vec<usize>,
}

fn logic_snapshots(d: &t::TypedDecl, f: &t::FnDecl) -> LogicSnapshots {
    #[derive(Default)]
    struct Uses<'a> {
        snapshots: BTreeSet<&'a str>,
        models: BTreeSet<&'a str>,
        pointees: BTreeSet<&'a str>,
    }
    fn visit<'a>(d: &'a t::TypedDecl, ty: t::TyId, snap: bool, ptr: bool, used: &mut Uses<'a>) {
        let mut child = |ty| visit(d, ty, snap, ptr, used);
        match d.ty(ty) {
            t::Ty::Param(name) => {
                if ptr {
                    used.pointees.insert(name);
                } else if snap {
                    used.snapshots.insert(name);
                } else {
                    used.models.insert(name);
                }
            }
            t::Ty::Ptr(target) => visit(d, *target, true, true, used),
            t::Ty::Snap(elem) => visit(d, *elem, true, ptr, used),
            t::Ty::Array { elem, .. } | t::Ty::Slice(elem) => child(*elem),
            t::Ty::Arrow { param, ret } => {
                child(*param);
                child(*ret);
            }
            t::Ty::Tuple(args) | t::Ty::Adt { args, .. } | t::Ty::Assoc { args, .. } => {
                for arg in args {
                    child(*arg);
                }
            }
            _ => {}
        }
    }
    let mut used = Uses::default();
    for p in &f.params {
        visit(d, p.ty, false, false, &mut used);
    }
    visit(d, f.ret, false, false, &mut used);
    let mut out = LogicSnapshots::default();
    for (i, q) in f.type_params.iter().enumerate() {
        let name = q.name.as_str();
        if used.pointees.contains(name) {
            out.extra.push(i);
        } else if used.snapshots.contains(name) {
            if used.models.contains(name) || !q.bounds.is_empty() {
                out.extra.push(i);
            } else {
                out.direct.push(i);
            }
        }
    }
    out
}

/// A trait's logical members as Core's interface (`TraitDecl.dictTy`): a
/// logical structure `name` over the receiver `Self`, the trait's
/// parameters and its associated types (named as Core names a bound's,
/// `Self::I::N`), with one field per member, its type a function type
/// over those.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Interface {
    pub name: String,
    pub params: Vec<String>,
    /// The trait's associated types, by their own names: the last
    /// parameters.
    pub assocs: Vec<String>,
    pub members: Vec<(String, c::TmTree)>,
    /// The members that are laws, whose values are proofs: their fields
    /// are eliminated into `Prop` (`core.check.trait`).
    pub laws: BTreeSet<String>,
    /// The trait's `where` bounds, in order (`gen.trait.where`): the
    /// fields [`where_field`] lead `members`, and their traits' associated
    /// types are the last of `assocs`.
    pub wheres: Vec<Where>,
}

/// A trait's bound `where X: J<..>` on a type that is not one of its
/// parameters, in its interface: an implementation meets it at its own
/// receiver and arguments, and its witness carries the witness that meets
/// it, so a bound `T: I` carries it too (logged design, agent 3).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Where {
    /// The model of `X` and of `J`'s arguments, over the interface's
    /// parameters.
    pub at: c::TmTree,
    pub r#trait: String,
    pub args: Vec<c::TmTree>,
    /// `J`'s associated types, each the hidden associated type
    /// [`where_assoc`] of the trait.
    pub assocs: Vec<String>,
    /// Whether `J` has an interface: then [`where_field`] is a field.
    pub field: bool,
}

/// The field of a trait's interface holding the witness of its `k`th
/// `where` bound.
pub fn where_field(k: usize) -> String {
    format!("$where{k}")
}

/// The hidden associated type of a trait standing for the associated type
/// `n` of its `k`th `where` bound's trait.
pub fn where_assoc(k: usize, n: &str) -> String {
    format!("$where{k}::{n}")
}

impl Interface {
    /// The interface as Core's family of types: a function of its
    /// parameters, each in `Type`, to the structure at them.
    fn family(&self) -> c::TmTree {
        let n = self.params.len() as u32;
        let whole = c::tree::apps(
            c::tree::c(&self.name, &[]),
            (0..n).map(|j| c::TmTree::Bound { i: n - 1 - j }),
        );
        (0..n).fold(whole, |body, _| c::TmTree::Lam {
            domain: Box::new(c::TmTree::Sort { u: 1 }),
            body: Box::new(body),
        })
    }
}

/// A logical struct or enum (`core.decl.inductive`): its type parameters
/// and, per constructor (`mk` for a struct, else each variant), its fields
/// in order with their types, which name the parameters as variables.
#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LogicalAdt {
    /// The inductive type's name: the declaration's path for a logical
    /// struct or enum, `T.model` for the model of a runtime one
    /// (`logic.model`).
    pub name: String,
    pub params: Vec<String>,
    pub ctors: Vec<LogicalCtor>,
}

/// A constructor's name and its fields with their types.
pub type LogicalCtor = (String, Vec<(String, c::TmTree)>);

/// The trait `Model` (`types.logical.model`). Every type has a model,
/// its structural one unless it implements `Model`, so a `Model` bound or
/// supertrait asks nothing of a type, and the trait and its
/// implementations have only logical members: none of them reaches Core
/// as a trait. Named by its path until language items (RFC 0018) name it.
pub const MODEL: &str = "std::logical::Model";

/// The name of the drop primitive in an elaborated program
/// (`core.ctx.drop`); `$` keeps it apart from every source name.
pub const DROP: &str = "$drop";

/// `drop<T>(x: T)`, the primitive that ends a value of a type parameter by
/// the drop its class provides.
pub fn drop_sig() -> c::FnSig {
    c::FnSig {
        type_params: vec![c::TyParam {
            length_param: false,
            name: "T".into(),
            bounds: vec![],
            maybe_linear: false,
            copy: false,
        }],
        generic: vec![],
        params: vec![(
            "x".into(),
            (c::Mode::Val, c::Ty::Param { name: "T".into() }),
        )],
        needs: vec![],
        ret: c::FnResult::Owned {
            ty: c::Ty::Tuple { elems: vec![] },
        },
        result: "result".into(),
        gives: vec![],
        results: 0,
        scope_enter: false,
        scope_exit: false,
        c_abi: false,
        drop_def: false,
        erased: false,
        intrinsic: Some(c::Intrinsic::Drop),
        closed: vec![],
        held: vec![],
    }
}

impl Env {
    /// The view of a set of declarations, its terms in `st`.
    pub fn of(st: &mut Store, pointer_width: u32, decls: &[t::TypedDecl]) -> Env {
        Env::empty(pointer_width).with(st, decls)
    }

    /// The view of no declarations.
    pub fn empty(pointer_width: u32) -> Env {
        Env {
            pointer_width,
            members: LayeredMap::new(),
            structs: LayeredMap::new(),
            perms: LayeredSet::new(),
            record_indices: LayeredMap::new(),
            sealed_indices: LayeredMap::new(),
            records: LayeredMap::new(),
            record_snapshots: LayeredMap::new(),
            record_laws: LayeredSet::new(),
            record_requests: LayeredMap::new(),
            enums: LayeredMap::new(),
            adts: (LayeredVec::new(), LayeredVec::new()),
            drop_fns: LayeredSet::new(),
            logical_adts: LayeredMap::new(),
            models: LayeredMap::new(),
            model_inductives: LayeredVec::new(),
            logic_fns: LayeredMap::new(),
            logic_types: LayeredMap::new(),
            gives: LayeredMap::new(),
            accessor_finals: LayeredMap::new(),
            abort_fns: LayeredSet::new(),
            slot_type: None,
            slot_views: LayeredSet::new(),
            accessors: LayeredSet::new(),
            tuple_accessors: LayeredSet::new(),
            unreachable_fns: LayeredSet::new(),
            pow_fn: None,
            interfaces: LayeredMap::new(),
            bound: LayeredMap::new(),
            steps: LayeredMap::new(),
            logic_decls: LayeredSet::new(),
            impl_members: LayeredMap::new(),
            witnesses: LayeredMap::new(),
            fn_proofs: LayeredMap::new(),
            logic_generics: LayeredMap::new(),
            logic_snapshots: LayeredMap::new(),
            trait_assocs: LayeredMap::new(),
            logical_fields: LayeredMap::new(),
            own_models: LayeredMap::new(),
            own_model_fns: LayeredSet::new(),
        }
    }

    /// This view with `decls` added: the view of this one's declarations
    /// and `decls` together, where none of this one's names one of
    /// `decls` (a library's view, extended with a program's own
    /// declarations). Only `decls` are visited, so a program does not
    /// rebuild its library's view.
    /// The Core terms the view holds (signatures, declarations) are in
    /// `st`, the store of the programs elaborated with it.
    pub fn with(self, st: &mut Store, decls: &[t::TypedDecl]) -> Env {
        let mut env = self;
        for d in decls {
            let path = d.path_of(d.path).to_string();
            if d.lang.as_deref() == Some("slot") {
                env.slot_type = Some(path.clone());
            }
            if let Some(core) = d.lang.as_deref().and_then(bound_name) {
                env.bound.insert(path.clone(), core);
            }
            // a language item the tree names with no tree of its own
            // (`Deed`)
            for (p, lang) in &d.langs {
                if let Some(core) = bound_name(lang) {
                    env.bound.insert(d.path_of(*p).to_string(), core);
                }
            }
            if let t::DeclKind::Fn(f) = &d.kind
                && f.attrs.lang.as_deref() == Some(ABORT)
            {
                env.abort_fns.insert(path.clone());
            }
            if let t::DeclKind::Fn(f) = &d.kind
                && f.ret_mode != t::Mode::Val
            {
                if matches!(
                    f.attrs.lang.as_deref(),
                    Some("partial.get" | "partial.get_mut")
                ) {
                    env.slot_views.insert(path.clone());
                }
                env.accessors.insert(path.clone());
                if !f.ret_places.is_empty() {
                    env.tuple_accessors.insert(path.clone());
                }
            }
            if let t::DeclKind::Fn(f) = &d.kind
                && f.attrs.lang.as_deref() == Some(UNREACHABLE)
            {
                env.unreachable_fns.insert(path.clone());
            }
            // a permission step's type parameters and bounds, which a call
            // passes as a logic fn's
            if let t::DeclKind::Fn(f) = &d.kind
                && f.attrs.erased
            {
                let generics = f
                    .type_params
                    .iter()
                    .map(|q| {
                        let bounds = q.bounds.iter().map(|b| {
                            let fixed = b.bindings.iter().map(|(n, _)| n.clone());
                            (d.path_of(b.r#trait).to_string(), fixed.collect())
                        });
                        (q.name.clone(), bounds.collect())
                    })
                    .collect();
                env.logic_generics.insert(path.clone(), generics);
            }
            match &d.kind {
                t::DeclKind::Fn(f) if !f.gives.is_empty() => {
                    env.gives.insert(path, f.gives.len());
                }
                t::DeclKind::LogicFn(f) => {
                    if f.attrs.lang.as_deref() == Some(POW) {
                        env.pow_fn = Some(path.clone());
                    }
                    let generics = f
                        .type_params
                        .iter()
                        .map(|q| {
                            let bounds = q.bounds.iter().map(|b| {
                                let fixed = b.bindings.iter().map(|(n, _)| n.clone());
                                (d.path_of(b.r#trait).to_string(), fixed.collect())
                            });
                            (q.name.clone(), bounds.collect())
                        })
                        .collect();
                    env.logic_generics.insert(path.clone(), generics);
                    if !f.type_params.is_empty() {
                        let indices = logic_snapshots(d, f);
                        if !indices.extra.is_empty() || !indices.direct.is_empty() {
                            env.logic_snapshots.insert(path.clone(), indices);
                        }
                    }
                    env.logic_decls.insert(path);
                }
                t::DeclKind::Impl(i) => {
                    let members = i
                        .members
                        .iter()
                        .map(|(m, f)| (m.clone(), d.path_of(*f).to_string()))
                        .collect();
                    // a generic implementation's parameters and bounds,
                    // which its witness is open over (`core.check.trait`)
                    if !i.type_params.is_empty() {
                        let generics = i
                            .type_params
                            .iter()
                            .map(|q| {
                                let bounds = q.bounds.iter().map(|b| {
                                    let fixed = b.bindings.iter().map(|(n, _)| n.clone());
                                    (d.path_of(b.r#trait).to_string(), fixed.collect())
                                });
                                (q.name.clone(), bounds.collect())
                            })
                            .collect();
                        env.logic_generics.insert(path.clone(), generics);
                    }
                    env.impl_members.insert(path, members);
                }
                t::DeclKind::Perm(p) => {
                    if !p.fields.is_empty() || !p.type_params.is_empty() {
                        let carriers = p.type_params.iter().map(|q| !q.bounds.is_empty()).collect();
                        let table = if p.fields.is_empty() {
                            &mut env.sealed_indices
                        } else {
                            &mut env.record_indices
                        };
                        table.insert(path.clone(), (carriers, p.indices.len()));
                    }
                    env.perms.insert(path);
                }
                t::DeclKind::Trait(tr) => {
                    env.trait_assocs.insert(path, tr.assocs.clone());
                }
                t::DeclKind::Struct(s) if s.logical => {
                    env.logical_adts
                        .insert(path.clone(), LogicalAdt::of(&path, &s.type_params));
                }
                t::DeclKind::Enum(e) if e.logical => {
                    // a type bound to Core's own is Core's inductive
                    let name = env
                        .bound
                        .get(&path)
                        .cloned()
                        .unwrap_or_else(|| path.clone());
                    env.logical_adts
                        .insert(path.clone(), LogicalAdt::of(&name, &e.type_params));
                }
                t::DeclKind::Struct(s) if s.indices.iter().all(|i| i.opaque) => {
                    let name = format!("{path}.model");
                    env.models
                        .insert(path, LogicalAdt::of(&name, &s.type_params));
                }
                t::DeclKind::Enum(e) => {
                    let name = format!("{path}.model");
                    env.models
                        .insert(path, LogicalAdt::of(&name, &e.type_params));
                }
                _ => {}
            }
        }
        // The fields' types name other logical types, so all are known
        // first; a declaration whose fields do not lower keeps none, and
        // its own elaboration reports why.
        let mut ctors = vec![];
        for d in decls {
            let tys = Types { env: &env, d };
            if let Some(Ok(cs)) = tys.logical_ctors() {
                ctors.push((d.path_of(d.path).to_string(), cs));
            }
        }
        for (path, cs) in ctors {
            if let Some(a) = env.logical_adts.get_mut(&path) {
                a.ctors = cs;
            }
        }
        // A struct's own model, from its `Model` implementation, replaces
        // its structural one (`types.logical.model.replace`).
        for d in decls {
            let t::DeclKind::Impl(i) = &d.kind else {
                continue;
            };
            let Some(tr) = &i.r#trait else { continue };
            if d.path_of(tr.r#trait) != MODEL {
                continue;
            }
            let tys = Types { env: &env, d };
            let params_of = |path: &str| {
                decls
                    .iter()
                    .find(|e| e.path_of(e.path) == path)
                    .and_then(|e| match &e.kind {
                        t::DeclKind::Struct(s) if !s.logical => Some(&s.type_params),
                        t::DeclKind::LogicFn(f) => Some(&f.type_params),
                        _ => None,
                    })
                    .map(|ps| ps.iter().map(|q| q.name.clone()).collect::<Vec<_>>())
            };
            if let Some((target, own)) = tys.own_model(i, &params_of) {
                env.models.remove(&target);
                // Custom Model definitions already bind the snapshot, model
                // and model function for each payload.
                env.logic_snapshots
                    .insert(own.r#fn.clone(), LogicSnapshots::default());
                env.own_model_fns.insert(own.r#fn.clone());
                env.own_models.insert(target, own);
            }
        }
        env.declare_models(decls);
        // Each trait member, by its path: its type parameters start with
        // the trait's.
        for d in decls {
            if let t::DeclKind::Trait(tr) = &d.kind {
                for (name, m) in &tr.members {
                    env.members.insert(
                        d.path_of(*m).to_string(),
                        Member {
                            r#trait: d.path_of(d.path).to_string(),
                            name: name.clone(),
                            trait_arity: 1 + tr.type_params.len(),
                            trait_indices: tr.indices.len(),
                        },
                    );
                }
            }
        }
        // A trait's logical members, from their declarations; a trait one
        // of whose members does not lower has no interface, and the member
        // reports why.
        let by_path: BTreeMap<&str, &t::TypedDecl> =
            decls.iter().map(|d| (d.path_of(d.path), d)).collect();
        // A trait is built after the traits of its `where` bounds, whose
        // interfaces its own names (`gen.trait.where`).
        let mut pending: Vec<&t::TypedDecl> = decls
            .iter()
            .filter(|d| matches!(d.kind, t::DeclKind::Trait(_)))
            .collect();
        while !pending.is_empty() {
            let waiting: BTreeSet<&str> = pending.iter().map(|d| d.path_of(d.path)).collect();
            let (mut ready, later): (Vec<&t::TypedDecl>, Vec<_>) = pending.iter().partition(|d| {
                let t::DeclKind::Trait(tr) = &d.kind else {
                    return true;
                };
                tr.wheres
                    .iter()
                    .all(|w| !waiting.contains(d.path_of(w.bound.r#trait)))
            });
            // a cycle of `where` bounds: built without the interfaces it
            // waits for, whose bounds then do not lower
            if ready.is_empty() {
                ready = later.clone();
            }
            for d in &ready {
                if let Some(i) = build_interface(&mut env, d, &by_path) {
                    env.interfaces.insert(d.path_of(d.path).to_string(), i);
                }
            }
            let done: BTreeSet<&str> = ready.iter().map(|d| d.path_of(d.path)).collect();
            pending.retain(|d| !done.contains(d.path_of(d.path)));
        }
        // The witness of each implementation of a trait with logical members,
        // with its associated types' snapshot types, for its declaration and
        // for the calls that pass it.
        // An implementation's witness may hold those of the implementations
        // meeting its trait's `where` bounds: built in rounds.
        loop {
            let mut found = vec![];
            for d in decls {
                let t::DeclKind::Impl(i) = &d.kind else {
                    continue;
                };
                let Some(tr) = &i.r#trait else {
                    continue;
                };
                let path = d.path_of(d.path);
                if env.witnesses.contains_key(path) {
                    continue;
                }
                let Some(iface) = env.interfaces.get(d.path_of(tr.r#trait)) else {
                    continue;
                };
                let tys = Types { env: &env, d };
                if let Ok(w) = tys.witness(d.node, iface, i, tr) {
                    found.push((path.to_string(), w));
                }
            }
            if found.is_empty() {
                break;
            }
            env.witnesses.extend(found);
        }
        // What a call infers a run-time fn's generic logical arguments from.
        let mut fn_proofs = BTreeMap::new();
        for d in decls {
            let t::DeclKind::Fn(f) = &d.kind else {
                continue;
            };
            let proofs = proof_params(d, f).0.len();
            if f.generic.is_empty() || proofs == 0 {
                continue;
            }
            let names = local_names(f);
            if let Ok((sig, _)) = (Types { env: &env, d }).sig(st, f, &names) {
                let props = sig.needs[..proofs]
                    .iter()
                    .map(|q| match &q.ty {
                        c::LogicalTy::Ty { r#type } => c::tree::tree(st, *r#type),
                        _ => c::TmTree::Unrepresented {
                            what: "a proof parameter's proposition".into(),
                        },
                    })
                    .collect();
                let generics = sig.generic.iter().map(|(x, _)| x.clone()).collect();
                fn_proofs.insert(d.path_of(d.path).to_string(), (generics, props));
            }
        }
        env.fn_proofs.extend(fn_proofs);
        for d in decls {
            let path = d.path_of(d.path).to_string();
            match &d.kind {
                t::DeclKind::Struct(s) => {
                    let fields = s
                        .fields
                        .iter()
                        .map(|f| (f.name.clone(), env.logical(d, f.ty)))
                        .collect();
                    env.structs.insert(path, StructFields { fields });
                    if let Some(f) = s.drop {
                        env.drop_fns.insert(d.path_of(f).to_string());
                    }
                }
                t::DeclKind::Enum(e) => {
                    let variants = e
                        .variants
                        .iter()
                        .map(|(v, fs)| {
                            let runtime = fs.iter().filter(|f| !env.logical(d, f.ty)).count();
                            (v.clone(), runtime)
                        })
                        .collect();
                    env.enums.insert(path, variants);
                    if let Some(f) = e.drop {
                        env.drop_fns.insert(d.path_of(f).to_string());
                    }
                }
                _ => {}
            }
        }
        // A record's proof fields can mention an enum or a logical
        // definition in the same package. Collect data declarations
        // along with the definitions they need. A failed declaration
        // remains pending and its own elaboration reports the error.
        let mut pending: Vec<_> = decls
            .iter()
            .filter(|d| matches!(d.kind, t::DeclKind::Struct(_) | t::DeclKind::Enum(_)))
            .collect();
        // A logic fn that does not lower keeps none, and its own
        // elaboration reports why. A logic fn is lowered after the logic
        // fns its declaration names, so a call meets the callee's
        // definition (a language item's prelude constant) and `unfold!`
        // its body. What that order misses (a member opened at its
        // implementation, a cycle) a later round retries: types and
        // definitions are lowered in rounds, each taking those not
        // lowered yet, until a round adds nothing.
        let first_struct = env.adts.0.len();
        let logic = logic_fns_in_dependency_order(decls);
        loop {
            let mut added = false;
            pending.retain(|&d| {
                match elaborate(st, &env, d) {
                    Ok(Elaborated::Struct(s)) => {
                        let logical: Vec<(String, c::TmTree)> = s
                            .fields
                            .iter()
                            .filter_map(|(f, u)| match u {
                                c::Ty::Logical {
                                    ty: c::LogicalTy::Ty { r#type },
                                } => Some((f.clone(), c::tree::tree(st, *r#type))),
                                _ => None,
                            })
                            .collect();
                        if !logical.is_empty() {
                            env.logical_fields.insert(s.name.clone(), logical);
                        }
                        env.adts.0.push(s);
                    }
                    Ok(Elaborated::Enum(e)) => env.adts.1.push(e),
                    Err(_) => return true,
                    _ => return false,
                }
                added = true;
                false
            });
            for &(d, f) in &logic {
                let path = d.path_of(d.path);
                if env.logic_types.contains_key(path) {
                    continue;
                }
                let tys = Types { env: &env, d };
                if let Ok(ty) = tys.logic_fn_type(f, &local_names(f)) {
                    env.logic_types.insert(path.to_string(), ty);
                    added = true;
                }
            }
            for &(d, f) in &logic {
                let path = d.path_of(d.path);
                if env.logic_fns.contains_key(path) || !env.logic_types.contains_key(path) {
                    continue;
                }
                let tys = Types { env: &env, d };
                if let Ok(v) = tys.logic_fn(f, &local_names(f)) {
                    env.logic_fns.insert(path.to_string(), v);
                    added = true;
                }
            }
            if !added {
                break;
            }
        }
        // A wrapper's shape depends on its nested permissions. Resolve
        // forward references without making the declaration order matter.
        let mut pending: Vec<_> = decls
            .iter()
            .filter(|d| matches!(&d.kind, t::DeclKind::Perm(p) if !p.fields.is_empty()))
            .collect();
        loop {
            let before = pending.len();
            pending.retain(|d| {
                let Ok(Elaborated::Record(record)) = elaborate(st, &env, d) else {
                    return true;
                };
                let fields = record.snapshot_fields(st);
                let s = c::ShapeTree::Record {
                    name: record.name.clone(),
                    fields,
                };
                env.record_snapshots
                    .insert(record.name.clone(), c::TmTree::ShapeTy { s });
                env.records.insert(record.name.clone(), record);
                false
            });
            if pending.is_empty() || pending.len() == before {
                break;
            }
        }
        // At this point forward references to permission declarations
        // are resolved. Cache their snapshot shapes alongside the other
        // logical fields so that Snap<Owner<T>> keeps the saved values.
        for d in env.adts.0.iter().skip(first_struct) {
            let mut fields = Vec::new();
            for (field, ty) in &d.fields {
                let c::Ty::Logical {
                    ty: c::LogicalTy::Perm { name, indices },
                } = ty
                else {
                    continue;
                };
                let (Some(record), Some(shape)) =
                    (env.records.get(name), env.record_snapshots.get(name))
                else {
                    continue;
                };
                let args = record
                    .indices
                    .iter()
                    .zip(indices)
                    .map(|((n, _), i)| (n.clone(), c::tree::tree(st, *i)))
                    .collect::<Vec<_>>();
                fields.push((field.clone(), holes::subst_under(shape, &args)));
            }
            if !fields.is_empty() {
                if let Some(other) = env.logical_fields.get(&d.name) {
                    fields.extend(other.iter().cloned());
                }
                env.logical_fields.insert(d.name.clone(), fields);
            }
        }
        // What a call of each permission step passes.
        for d in decls {
            let t::DeclKind::Fn(f) = &d.kind else {
                continue;
            };
            if !f.attrs.erased {
                continue;
            }
            let path = d.path_of(d.path).to_string();
            let callee = f
                .attrs
                .lang
                .as_deref()
                .and_then(bound_name)
                .unwrap_or_else(|| path.clone());
            let names = local_names(f);
            if let Ok(step) = (Types { env: &env, d }).step(st, f, &names, callee) {
                env.steps.insert(path, step);
            }
        }
        // A law must quantify independently over every index. A
        // specialized law can never license a different instantiation.
        // Its body is a separate, mandatory Core declaration.
        for d in decls {
            let t::DeclKind::Impl(i) = &d.kind else {
                continue;
            };
            if let Some(tr) = &i.r#trait
                && d.path_of(tr.r#trait) == "std::perm::Fungible"
                && let t::Ty::Adt { path, .. } = d.ty(i.self_ty)
                && env.record_indices.contains_key(d.path_of(*path))
                && (Types { env: &env, d }).uniform_record_law(st, i)
            {
                env.record_laws.insert(d.path_of(*path).to_string());
            }
        }
        // Count the same lowered propositions as core.check.accessor.
        // An accessor can promise both an initial and a restored value.
        for d in decls {
            let t::DeclKind::Fn(f) = &d.kind else {
                continue;
            };
            let path = d.path_of(d.path);
            let tys = Types { env: &env, d };
            if !f.attrs.erased
                && (f.params.iter().any(|p| tys.record_ty(p.ty))
                    || f.needs.iter().any(|q| tys.record_ty(q.ty))
                    || f.gives.iter().any(|q| tys.record_ty(q.ty)))
                && let Ok(requests) = tys.record_requests(f)
            {
                env.record_requests.insert(path.to_string(), requests);
            }
            if !f.gives.is_empty()
                && env.accessors.contains(path)
                && let Ok((sig, _)) = (Types { env: &env, d }).sig(st, f, &local_names(f))
            {
                let n = sig
                    .gives
                    .iter()
                    .filter(|(_, a)| a.any_var(st, &|x| x.starts_with("final ")))
                    .count();
                if n > 0 {
                    env.accessor_finals.insert(path.to_string(), n);
                }
            }
        }
        env
    }

    /// Core's classes over the declarations as Core has them, under the
    /// type parameters `scope`; an associated type is not looked through.
    fn classes<'a>(&'a self, scope: &'a [c::TyParam]) -> c::kernel::Classes<'a> {
        c::kernel::Classes {
            structs: &self.adts.0,
            enums: &self.adts.1,
            scope,
            norm: &|t: &c::Ty| t.clone(),
        }
    }

    /// A value of the type exists only in checking.
    fn logical(&self, d: &t::TypedDecl, ty: t::TyId) -> bool {
        match d.ty(ty) {
            t::Ty::Nat | t::Ty::IntLogic | t::Ty::Prop | t::Ty::Proof(_) => true,
            t::Ty::Adt { path, .. } => {
                let path = d.path_of(*path);
                self.perms.contains(path) || self.logical_adts.contains_key(path)
            }
            _ => false,
        }
    }
}

/// The logic fns of `decls`, each after the logic fns its declaration
/// names (depth first, a cycle broken where it closes).
fn logic_fns_in_dependency_order(decls: &[t::TypedDecl]) -> Vec<(&t::TypedDecl, &t::FnDecl)> {
    let index: BTreeMap<&str, usize> = decls
        .iter()
        .enumerate()
        .filter(|(_, d)| matches!(d.kind, t::DeclKind::LogicFn(_)))
        .map(|(i, d)| (d.path_of(d.path), i))
        .collect();
    let mut seen = vec![false; decls.len()];
    let mut out = Vec::with_capacity(index.len());
    for &root in index.values() {
        if seen[root] {
            continue;
        }
        seen[root] = true;
        // (decl, next path of its table to visit)
        let mut stack = vec![(root, 0usize)];
        while let Some((i, next)) = stack.last_mut() {
            let d = &decls[*i];
            match d.paths.get(*next) {
                Some(p) => {
                    *next += 1;
                    if let Some(&j) = index.get(p.as_str())
                        && !seen[j]
                    {
                        seen[j] = true;
                        stack.push((j, 0));
                    }
                }
                None => {
                    if let t::DeclKind::LogicFn(f) = &d.kind {
                        out.push((d, f));
                    }
                    stack.pop();
                }
            }
        }
    }
    out
}

/// A logic fn's definition in Core terms: its type, its value, and the
/// holes its value leaves to the search (`elab.hole`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LogicDef {
    pub ty: c::TmTree,
    pub value: c::TmTree,
    pub holes: Vec<holes::Hole>,
    /// A fn with a measure: `value` is its functional, `f.body`
    /// (`logic.fn.total`).
    pub fuel: Option<fuel::Fuel>,
    /// Declared with its body elided: a language item, `value` the
    /// prelude definition it names (`logic_lang_item`). Nothing to open.
    pub elided: bool,
}

/// A form of the source this stage does not elaborate yet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported {
    pub node: t::NodeId,
    /// The construct, in the words of the language reference.
    pub construct: &'static str,
    /// A source error the driver can report at this node.
    pub diagnostic: Option<SourceError>,
    /// Not a form left for later but a compiler bug: an invariant
    /// elaboration relies on did not hold (P0907).
    pub internal: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceError {
    pub file: u32,
    pub code: u16,
    pub message: &'static str,
    pub help: String,
}

impl From<Unproved> for SourceError {
    fn from(value: Unproved) -> Self {
        Self {
            file: value.file,
            code: 312,
            message: Unproved::MESSAGE,
            help: value.help(),
        }
    }
}

/// A proof of a logic fn's `needs` that no fact in scope gives.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unproved {
    pub file: u32,
    /// The fn whose `needs` it is; empty for a proof written as `_` or
    /// asked for by `prove!`.
    pub callee: String,
}

impl Unproved {
    pub const MESSAGE: &'static str = "no fact in scope proves what this needs";

    /// How the user can give the proof themselves.
    pub fn help(&self) -> String {
        if self.callee.is_empty() {
            return "Establish the fact with `needs` or an `if` around it, or write its proof."
                .to_string();
        }
        format!(
            "Establish the fact with `needs` or an `if` around the call, or pass its proof: `{}(..) # (h)`.",
            self.callee
        )
    }
}

impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.diagnostic {
            Some(d) => f.write_str(d.message),
            None if self.internal => write!(f, "{}", self.construct),
            None => write!(f, "{} is not supported yet", self.construct),
        }
    }
}

type R<T> = Result<T, Unsupported>;

fn unsupported<T>(node: t::NodeId, construct: &'static str) -> R<T> {
    Err(Unsupported {
        node,
        construct,
        diagnostic: None,
        internal: false,
    })
}

/// A compiler bug (P0907): `invariant`, which elaboration relies on, did
/// not hold here.
fn bug<T>(node: t::NodeId, invariant: &'static str) -> R<T> {
    Err(Unsupported {
        node,
        construct: invariant,
        diagnostic: None,
        internal: true,
    })
}

/// One elaborated declaration.
#[derive(Debug, Clone, PartialEq)]
pub enum Elaborated {
    Fn(Box<ElabFn>),
    Struct(c::StructDecl),
    Enum(c::EnumDecl),
    /// A trait, its members' signatures still to be filled from their
    /// declarations (`core.syntax.decls`).
    Trait(c::TraitDecl, Option<proverb_core::proof_kernel::Inductive>),
    /// An implementation of a trait.
    Impl(c::Impl),
    /// A `logic fn`: a definition of the kernel (`logic.fn`).
    Definition(proverb_core::proof_kernel::Definition),
    /// A `logic fn` whose body leaves proofs to the search: a definition
    /// once they are found, after the definitions it uses.
    Pending(Box<Pending>),
    /// A logical struct or enum: an inductive type of the kernel
    /// (`core.decl.inductive`).
    Inductive(proverb_core::proof_kernel::Inductive),
    /// A std declaration bound to the prelude's by language item, as
    /// written, for Core to check (`core.check.bound`): each prelude
    /// declaration's name with std's (a trait's comes with its interface).
    Bound(Vec<(String, c::BoundDecl)>),
    /// An opaque permission type, with whether it is linear
    /// (`perm.linear`).
    Perm(String, bool),
    /// A permission with a state snapshot and possibly owned deeds.
    Record(c::PermRecord),
    /// A declaration Core has nothing for: an inherent `impl` block, whose
    /// members are ordinary functions.
    Nothing,
}

impl Elaborated {
    /// Every term and shape id it holds, replaced as `m` says. Kernel
    /// definitions, inductives and pending definitions are trees.
    pub fn ids(&mut self, m: &mut dyn c::ids::Ids) {
        match self {
            Elaborated::Fn(f) => {
                f.sig.ids(m);
                if let Some(b) = &mut f.body {
                    b.ids(m);
                }
                f.prims.values_mut().for_each(|s| s.ids(m));
            }
            Elaborated::Struct(s) => s.ids(m),
            Elaborated::Record(r) => r.ids(m),
            Elaborated::Enum(e) => e.ids(m),
            Elaborated::Trait(t, _) => t.ids(m),
            Elaborated::Impl(i) => i.ids(m),
            Elaborated::Bound(bs) => {
                for (_, b) in bs {
                    match b {
                        c::BoundDecl::Trusted { sig } => sig.ids(m),
                        c::BoundDecl::Trait { d } => d.ids(m),
                        c::BoundDecl::Inductive { .. } => {}
                    }
                }
            }
            Elaborated::Definition(_)
            | Elaborated::Pending(_)
            | Elaborated::Inductive(_)
            | Elaborated::Perm(..)
            | Elaborated::Nothing => {}
        }
    }
}

/// A logic fn's definition with holes, of the file `file`.
#[derive(Debug, Clone, PartialEq)]
pub struct Pending {
    pub name: String,
    pub file: u32,
    pub def: LogicDef,
}

/// An elaborated function: its Core signature and body, and where each
/// statement of the body comes from.
#[derive(Debug, Clone, PartialEq)]
pub struct ElabFn {
    pub name: String,
    pub sig: c::FnSig,
    pub body: Option<c::Stmt>,
    pub origins: Origins,
    /// The primitive operations the body calls, by name, with their
    /// signatures (`core.check.prim`).
    pub prims: BTreeMap<String, c::FnSig>,
    /// The proofs its contract leaves to the search (`elab.hole`), found
    /// once the logic fns it may unfold are admitted.
    pub sig_holes: Vec<holes::Hole>,
    /// The `needs` entries and named proofs no source names (RFC 0050 U2).
    pub unwritten: Vec<Unwritten>,
}

/// A `needs` entry or a named proof that no source names: its name in the
/// core program and its declaring token. It is unused unless a proof that
/// the search finds names it, which the checked body shows.
#[derive(Debug, Clone, PartialEq)]
pub struct Unwritten {
    pub core: String,
    /// its name in the source
    pub name: String,
    pub node: t::NodeId,
    pub kind: UnwrittenKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnwrittenKind {
    Need,
    Param,
    Local,
}

/// A function whose contract leaves proofs to the search, of the file
/// `file`.
#[derive(Debug, Clone, PartialEq)]
pub struct PendingSig {
    pub name: String,
    pub file: u32,
    pub holes: Vec<holes::Hole>,
}

/// Elaborate one declaration.
pub fn elaborate(st: &mut Store, env: &Env, d: &t::TypedDecl) -> R<Elaborated> {
    let tys = Types { env, d };
    let name = d.path_of(d.path).to_string();
    let wheres = match &d.kind {
        t::DeclKind::Fn(f) => &f.wheres,
        t::DeclKind::Impl(i) => &i.wheres,
        _ => &Vec::new(),
    };
    if !wheres.is_empty() {
        return unsupported(d.node, "a `where` bound on a type that is not a parameter");
    }
    if let t::DeclKind::Fn(f) = &d.kind
        && !f.logical_results.is_empty()
        && (!f.attrs.trusted || f.body.is_some())
    {
        // only a trusted function, which has no body, has logical results
        // (`core.check.call`)
        return unsupported(d.node, "logical results on a function with a body");
    }
    match &d.kind {
        // a trusted std rule bound to the prelude's by language item: its
        // signature as written, for Core to check (`core.check.bound`)
        t::DeclKind::Fn(f) if env.bound.contains_key(&name) => {
            if !f.attrs.trusted || !f.attrs.erased || f.body.is_some() {
                return unsupported(d.node, "a bound rule that is not trusted or has a body");
            }
            let sig = tys.step_sig(st, f, &local_names(f))?;
            Ok(Elaborated::Bound(vec![(
                env.bound[&name].clone(),
                c::BoundDecl::Trusted { sig },
            )]))
        }
        t::DeclKind::Fn(f) => {
            let names = local_names(f);
            let unwritten = f
                .unwritten
                .iter()
                .map(|l| Unwritten {
                    core: names[l.0 as usize].clone(),
                    name: f.locals[l.0 as usize].name.clone(),
                    node: f.locals[l.0 as usize].node,
                    kind: if f.needs.iter().any(|n| n.local == *l) {
                        UnwrittenKind::Need
                    } else if f.params.iter().any(|p| p.local == *l) {
                        UnwrittenKind::Param
                    } else {
                        UnwrittenKind::Local
                    },
                })
                .collect();
            let (mut sig, sig_holes) = tys.sig(st, f, &names)?;
            // `fn drop(self: &mut T)` of a `Drop` implementation, checked as
            // taking `self` by value (`core.check.drop-def`).
            sig.drop_def = env.drop_fns.contains(&name);
            let (body, origins, prims) = match &f.body {
                Some(b) if f.attrs.erased => {
                    let (body, chain) = tys.step_body(st, f, &names, &sig, b)?;
                    (Some(body), Origins { chain }, BTreeMap::new())
                }
                Some(b) => {
                    let body = Body::new(st, tys, f, names, &sig, d.node)?;
                    let ((s, chain), prims) = body.run(b)?;
                    (Some(s), Origins { chain }, prims)
                }
                // The language item "abort" is Core's `abort &k`, `k` its
                // one permission, `&Abort` (`core.check.abort`).
                None if f.attrs.lang.as_deref() == Some(ABORT) => {
                    let [k] = sig.needs.as_slice() else {
                        return unsupported(d.node, "an `abort` item without one permission");
                    };
                    let body = c::Stmt::Abort { k: k.name.clone() };
                    (Some(body), Origins::default(), BTreeMap::new())
                }
                // A primitive whose `gives` states its result: a body that
                // calls the primitive, whose `gives` the search proves from
                // what the operation computes (`core.check.prim`), so it
                // is not taken on trust.
                None if sig.intrinsic.is_some() && !sig.gives.is_empty() => {
                    let (body, prims) = intrinsic_body(st, d.node, f, &mut sig)?;
                    (Some(body), Origins::default(), prims)
                }
                None => (None, Origins::default(), BTreeMap::new()),
            };
            Ok(Elaborated::Fn(Box::new(ElabFn {
                name,
                sig,
                body,
                origins,
                prims,
                sig_holes,
                unwritten,
            })))
        }
        // A trait's logical member is a field of its interface.
        t::DeclKind::LogicFn(f) if env.members.contains_key(&name) => {
            if f.body.is_some() {
                return unsupported(d.node, "a logical member with a default body");
            }
            // A trait without an interface: its member says why, if it is
            // the one that does not lower.
            let m = &env.members[&name];
            if !env.interfaces.contains_key(&m.r#trait) {
                tys.member_type(f, &m.r#trait)?;
            }
            Ok(Elaborated::Nothing)
        }
        t::DeclKind::LogicFn(f) => {
            let def = match env.logic_fns.get(&name) {
                Some(v) => v.clone(),
                None => tys.logic_fn(f, &local_names(f))?,
            };
            if !def.holes.is_empty() || def.fuel.is_some() {
                return Ok(Elaborated::Pending(Box::new(Pending {
                    name,
                    file: d.file,
                    def,
                })));
            }
            let LogicDef { ty, value, .. } = def;
            let lower = |t: &c::TmTree| {
                c::tree::lower_closed(t)
                    .or_else(|_| unsupported(d.node, "a logic fn the kernel does not represent"))
            };
            let value = lower(&value)?;
            if constants(&value).contains(name.as_str()) {
                return unsupported(d.node, "a recursive logic fn");
            }
            Ok(Elaborated::Definition(
                proverb_core::proof_kernel::Definition {
                    name,
                    r#type: lower(&ty)?,
                    value,
                    opaque_body: false,
                },
            ))
        }
        // a logical type bound to a prelude inductive by language item
        // (`List`, the twin of array and slice contents, RFC 0031; `Asset`):
        // its declaration as written, for Core to check
        // (`core.check.bound`)
        t::DeclKind::Struct(t::StructDecl { logical: true, .. })
        | t::DeclKind::Enum(t::EnumDecl { logical: true, .. })
            if env.bound.contains_key(&name) =>
        {
            if matches!(&d.kind, t::DeclKind::Struct(s) if !s.indices.is_empty()) {
                return unsupported(d.node, "a logical struct with indices");
            }
            let core = env.bound[&name].clone();
            let (Some(ctors), Some(adt)) = (tys.logical_ctors(), env.logical_adts.get(&name))
            else {
                return unsupported(d.node, "a bound type that is not Core's");
            };
            let d = tys.inductive_from(&core, &adt.params, ctors?)?;
            Ok(Elaborated::Bound(vec![(
                core,
                c::BoundDecl::Inductive { d },
            )]))
        }
        t::DeclKind::Struct(s) if s.logical => {
            if !s.indices.is_empty() {
                return unsupported(d.node, "a logical struct with indices");
            }
            Ok(Elaborated::Inductive(tys.inductive(&name)?))
        }
        t::DeclKind::Enum(e) if e.logical => Ok(Elaborated::Inductive(tys.inductive(&name)?)),
        t::DeclKind::Struct(s) => {
            // an index is opaque (`types.logical.opaque`): Core keys the
            // struct's type by it, outside its fields' values
            if s.indices.iter().any(|i| !i.opaque) {
                return unsupported(d.node, "a struct with indices");
            }
            // A proof field's proposition reads its sibling fields: each
            // a local of the declaration, after the indices, named as the
            // field and standing for its snapshot (`core.check.unpack`).
            let names: Vec<String> = s.locals.iter().map(|l| l.name.clone()).collect();
            let local = |i: usize| t::LocalId(i as u32);
            let indices: Vec<t::LocalId> =
                (0..s.indices.len().min(names.len())).map(local).collect();
            // A binder in a proof field also has a local, but only the
            // declared fields can be referenced as sibling snapshots.
            let siblings: Vec<t::LocalId> = (indices.len()..names.len())
                .take(s.fields.len())
                .map(local)
                .collect();
            let fields = s
                .fields
                .iter()
                .map(|f| {
                    // A permission index can name the same siblings
                    // as a proof. Preserve its term until Core packs
                    // the enclosing struct at the actual field values.
                    if !matches!(tys.d.ty(f.ty), t::Ty::Proof(_)) && !tys.record_ty(f.ty) {
                        return Ok((f.name.clone(), tys.ty(st, d.node, f.ty)?));
                    }
                    let mut scope = logic::Scope::new(&indices, &siblings, &names);
                    scope.holes = Some(vec![]);
                    let (mut entry, perm) = tys.entry_type(d.node, f.ty, &mut scope)?;
                    if perm && scope.holes.as_ref().is_some_and(|hs| !hs.is_empty()) {
                        return unsupported(d.node, "a proof obligation inside a permission index");
                    }
                    // A proof field may read an array under a quantified
                    // bound. Solve such obligations before copying the
                    // declaration into any snapshot shape. Only the
                    // binders of the proposition are facts here.
                    if let Some(hs) = scope.holes
                        && !hs.is_empty()
                        && let logic::Entry::Ty(t) = &mut entry
                    {
                        let base = c::prelude();
                        let mut k = c::kernel::Kernel::new_after(st, base, base);
                        k.scope = tys.ty_params(st, d.node, &s.type_params)?;
                        let mut locals = vec![];
                        for field in &s.fields {
                            if !matches!(tys.d.ty(field.ty), t::Ty::Proof(_)) {
                                let ty = tys.snapshot_type(d.node, field.ty)?;
                                locals.push((field.name.clone(), search::prop(st, &ty)));
                            }
                        }
                        *t = holes::fill_in(&k, st, &locals, t, None).map_err(|error| {
                            let at = match error {
                                holes::Unfilled::Unproved(id) => hs.iter().find(|h| h.id == id),
                                holes::Unfilled::Form => None,
                            };
                            Unsupported {
                                node: at.map_or(d.node, |h| h.node),
                                construct: "a proof in a field type",
                                internal: false,
                                diagnostic: at.map(|h| {
                                    Unproved {
                                        file: d.file,
                                        callee: h.callee.clone(),
                                    }
                                    .into()
                                }),
                            }
                        })?;
                    }
                    Ok((f.name.clone(), c::Ty::Logical { ty: entry.core(st) }))
                })
                .collect::<R<Vec<_>>>()?;
            let model = env.models.get(&name).map(|m| m.name.clone());
            let own = env.own_models.get(&name).map(|o| c::OwnModel {
                ty: c::tree::id(st, &o.ty),
                r#fn: o.r#fn.clone(),
            });
            Ok(Elaborated::Struct(c::StructDecl {
                model,
                own,
                name,
                type_params: tys.ty_params(st, d.node, &s.type_params)?,
                indices: s.indices.iter().map(|i| i.name.clone()).collect(),
                plain: !s.linear && !s.drops,
                linear: s.linear,
                copy: s.copy,
                fields,
                drop: s.drop.map(|f| d.path_of(f).to_string()),
            }))
        }
        t::DeclKind::Enum(e) => {
            let variants = e
                .variants
                .iter()
                .map(|(v, fs)| {
                    let us = fs
                        .iter()
                        .map(|f| tys.ty(st, d.node, f.ty))
                        .collect::<R<Vec<_>>>()?;
                    Ok((v.clone(), us))
                })
                .collect::<R<Vec<_>>>()?;
            let model = env.models.get(&name).map(|m| m.name.clone());
            Ok(Elaborated::Enum(c::EnumDecl {
                model,
                name,
                type_params: tys.ty_params(st, d.node, &e.type_params)?,
                variants,
                plain: !e.linear && !e.drops,
                copy: e.copy,
                drop: e.drop.map(|f| d.path_of(f).to_string()),
                union: e.union,
            }))
        }
        t::DeclKind::Trait(tr) => {
            if tys.path(d.path) == MODEL {
                return Ok(Elaborated::Nothing);
            }
            // a trait bound to the prelude's by language item has its name
            let bound = env.bound.get(&name).cloned();
            let supers = tr
                .supertraits
                .iter()
                .filter(|b| tys.path(b.r#trait) != MODEL)
                .map(|b| tys.bound(st, d.node, b))
                .collect::<R<Vec<_>>>()?;
            let iface = env.interfaces.get(&name);
            let inductive = match iface {
                Some(i) => {
                    let fields = i.members.clone();
                    Some(tys.inductive_from(&i.name, &i.params, vec![("mk".into(), fields)])?)
                }
                None => None,
            };
            let interface = match iface {
                Some(i) => i.family(),
                None => trivial_interface(1 + tr.type_params.len() + tr.assocs.len()),
            };
            let interface = c::tree::id(st, &interface);
            let trait_decl = c::TraitDecl {
                supers,
                name: bound.clone().unwrap_or(name),
                interface,
                params: tr.type_params.iter().map(|p| p.name.clone()).collect(),
                indices: tr
                    .indices
                    .iter()
                    .map(|x| {
                        Ok((
                            x.name.clone(),
                            c::LogicalTy::Ty {
                                r#type: c::tree::id(st, &tys.logical_type(d.node, x.ty)?),
                            },
                        ))
                    })
                    .collect::<R<_>>()?,
                assocs: iface.map_or_else(|| tr.assocs.clone(), |i| i.assocs.clone()),
                members: vec![],
                defaults: vec![],
            };
            // a trait bound to the prelude's by language item: it and its
            // interface as written, for Core to check (`core.check.bound`)
            if let Some(core) = bound {
                let mut entries = vec![(core, c::BoundDecl::Trait { d: trait_decl })];
                entries.extend(inductive.map(|d| (d.name.clone(), c::BoundDecl::Inductive { d })));
                return Ok(Elaborated::Bound(entries));
            }
            Ok(Elaborated::Trait(trait_decl, inductive))
        }
        t::DeclKind::Impl(i) => {
            let Some(tr) = &i.r#trait else {
                return Ok(Elaborated::Nothing);
            };
            if d.path_of(tr.r#trait) == "std::perm::Fungible" && tys.record_ty(i.self_ty) {
                tys.record_law(st, i)?;
                return Ok(Elaborated::Nothing);
            }
            if i.indices.iter().any(|x| !x.opaque) {
                return unsupported(d.node, "an implementation with a logical parameter");
            }
            // A type's own model replaces its structural one wherever the
            // type is modeled, which elaboration does not do yet: refused,
            // never ignored.
            if tys.path(tr.r#trait) == MODEL {
                // the struct's declaration carries it
                let ours = i
                    .members
                    .iter()
                    .any(|(m, f)| m == "model" && env.own_model_fns.contains(d.path_of(*f)));
                if ours {
                    return Ok(Elaborated::Nothing);
                }
                return unsupported(d.node, "this `Model` implementation");
            }
            // Core's name for the trait, and its path, by which the view
            // knows it
            let r#trait = tys.path(tr.r#trait);
            let path = d.path_of(tr.r#trait);
            let (witness, models) = match (env.interfaces.get(path), env.witnesses.get(&name)) {
                (Some(_), Some(w)) => w.clone(),
                // Elaborated again to report why it does not lower.
                (Some(iface), None) => tys.witness(d.node, iface, i, tr)?,
                (None, _) => (c::tree::c("PUnit.unit", &[1]), vec![]),
            };
            // the hidden associated types of the trait's `where` bounds
            // (`gen.trait.where`), each a logical type
            let mut assoc_tys = i
                .assoc_tys
                .iter()
                .map(|(n, t)| Ok((n.clone(), tys.ty(st, d.node, *t)?)))
                .collect::<R<Vec<_>>>()?;
            if let Some(iface) = env.interfaces.get(path) {
                for (n, m) in iface.assocs.iter().zip(models) {
                    if !assoc_tys.iter().any(|(a, _)| a == n) {
                        let ty = c::LogicalTy::Ty {
                            r#type: c::tree::id(st, &m),
                        };
                        assoc_tys.push((n.clone(), c::Ty::Logical { ty }));
                    }
                }
            }
            // Its functions take its parameters first, as the typed tree
            // declares them (`core.check.trait`). Its logical members are
            // in its witness.
            Ok(Elaborated::Impl(c::Impl {
                type_params: tys.ty_params(st, d.node, &i.type_params)?,
                indices: i
                    .indices
                    .iter()
                    .map(|x| {
                        Ok((
                            x.name.clone(),
                            c::LogicalTy::Ty {
                                r#type: c::tree::id(st, &tys.logical_type(d.node, x.ty)?),
                            },
                        ))
                    })
                    .collect::<R<_>>()?,
                trait_indices: tys.index_ids(st, d.node, &tr.indices)?,
                ty: tys.ty(st, d.node, i.self_ty)?,
                r#trait,
                witness: c::tree::id(st, &witness),
                args: tr
                    .args
                    .iter()
                    .map(|t| tys.ty(st, d.node, *t))
                    .collect::<R<Vec<_>>>()?,
                assoc_tys,
                members: i
                    .members
                    .iter()
                    .map(|(m, f)| (m.clone(), tys.path(*f)))
                    .filter(|(_, f)| !env.logic_decls.contains(f))
                    .collect(),
            }))
        }
        // An opaque proposition, `prop Dead(k: Lifetime);`
        // (`logic.prop.opaque`, RFC 0063): a definition of type
        // `Π params. Prop` whose value is `True`, marked opaque so that
        // neither the kernel nor search unfolds it. Only trusted rules
        // give its proofs.
        // An opaque permission, `perm Alive(k: Lifetime);`: a permission
        // type of the program that only trusted rules give.
        t::DeclKind::Perm(p) if p.fields.is_empty() => Ok(Elaborated::Perm(name, p.linear)),
        t::DeclKind::Perm(p) if !p.fields.is_empty() => {
            // A permission's shape contains its state. Its owned fields
            // are transferred by the generated steps, never by projection.
            let names: Vec<_> = p
                .indices
                .iter()
                .map(|i| i.name.clone())
                .chain(p.fields.iter().map(|f| f.name.clone()))
                .collect();
            let logical: Vec<_> = (0..names.len() as u32).map(t::LocalId).collect();
            let mut scope = logic::Scope::new(&logical, &[], &names);
            // Keep nominal identity separate from the snapshot type.
            // State can use Snap<T> while two equal-width payloads need
            // not be interchangeable. No user expression supplies either.
            let mut indices = Vec::new();
            for q in &p.type_params {
                if q.length_param || q.copy {
                    return unsupported(
                        d.node,
                        "a permission parameter with a Copy bound or a const length",
                    );
                }
                let sort = c::tree::id(st, &c::TmTree::Sort { u: 1 });
                match q.bounds.as_slice() {
                    [] => {
                        indices.push((format!("{}::identity", q.name), sort));
                        indices.push((q.name.clone(), sort));
                    }
                    [b] if b.args.is_empty()
                        && b.bindings.is_empty()
                        && env
                            .bound
                            .get(d.path_of(b.r#trait))
                            .is_some_and(|name| name == "Charter") =>
                    {
                        // Use the same model and dictionary that index a
                        // Deed. Neither is supplied as a source value.
                        let iface = c::tree::apps(
                            c::tree::c("Charter.interface", &[]),
                            [c::tree::var(&q.name)],
                        );
                        indices.push((q.name.clone(), sort));
                        indices.push((
                            c::kernel::dict_name(&q.name, "Charter"),
                            c::tree::id(st, &iface),
                        ));
                    }
                    _ => {
                        return unsupported(
                            d.node,
                            "a permission parameter with a non-charter bound",
                        );
                    }
                }
            }
            for i in &p.indices {
                indices.push((
                    i.name.clone(),
                    c::tree::id(st, &tys.logical_type(d.node, i.ty)?),
                ));
            }
            let mut fields = Vec::new();
            let mut values = Vec::new();
            let mut saved_children = Vec::new();
            for f in &p.fields {
                match tys.entry_type(d.node, f.ty, &mut scope)? {
                    (logic::Entry::Ty(t), false) if !matches!(d.ty(f.ty), t::Ty::Proof(_)) => {
                        values.push((f.name.clone(), c::tree::id(st, &t)))
                    }
                    // Save the state of each owned record. Check the
                    // equation at construction and recover it at opening.
                    (
                        logic::Entry::Perm {
                            name: child,
                            indices: args,
                        },
                        true,
                    ) if env.record_indices.contains_key(&child) => {
                        let (Some(r), Some(template)) =
                            (env.records.get(&child), env.record_snapshots.get(&child))
                        else {
                            return unsupported(
                                d.node,
                                "a nested permission without its record shape",
                            );
                        };
                        let subst = r
                            .indices
                            .iter()
                            .map(|(x, _)| x.clone())
                            .zip(args.iter().cloned())
                            .collect::<Vec<_>>();
                        let shape = holes::subst_under(template, &subst);
                        let saved = steps::saved_name(&f.name);
                        saved_children.push((f.name.clone(), c::tree::var(&saved)));
                        values.push((saved.clone(), c::tree::id(st, &shape)));
                        let child_ty = logic::Entry::Perm {
                            name: child,
                            indices: args,
                        };
                        fields.push((f.name.clone(), child_ty.core(st)));
                        // The child is the only authority. The ordinary
                        // proof field ties its snapshot to the saved value.
                        let same = c::tree::eq(shape, c::tree::var(&f.name), c::tree::var(&saved));
                        fields.push((
                            steps::equation_name(&f.name),
                            c::LogicalTy::Ty {
                                r#type: c::tree::id(st, &same),
                            },
                        ));
                    }
                    (logic::Entry::Ty(prop), false) => {
                        // A constructor already passes the actual child's
                        // snapshot as the saved state. Have Core check the
                        // same proof at both terms. The saved version is
                        // readable even while the child remains owned.
                        if prop.any_var(&|x| saved_children.iter().any(|(f, _)| x == f)) {
                            let saved = holes::subst_under(&prop, &saved_children);
                            fields.push((
                                steps::evidence_name(&f.name),
                                logic::Entry::Ty(saved).core(st),
                            ));
                        }
                        fields.push((f.name.clone(), logic::Entry::Ty(prop).core(st)));
                    }
                    (ty, _) => fields.push((f.name.clone(), ty.core(st))),
                }
            }
            Ok(Elaborated::Record(c::PermRecord {
                name,
                indices,
                values,
                fields,
                linear: p.linear,
            }))
        }
        t::DeclKind::Prop { params } => {
            let domains = params
                .iter()
                .map(|p| tys.model_type(d.node, p.ty))
                .collect::<R<Vec<_>>>()?;
            let ty = domains
                .iter()
                .rev()
                .fold(c::TmTree::Sort { u: 0 }, |r, a| c::tree::pi(a.clone(), r));
            let value = domains
                .iter()
                .rev()
                .fold(c::tree::c("True", &[]), |r, a| c::tree::lam(a.clone(), r));
            let lower = |t: &c::TmTree| {
                c::tree::lower_closed(t)
                    .or_else(|_| unsupported(d.node, "a proposition the kernel does not represent"))
            };
            Ok(Elaborated::Definition(
                proverb_core::proof_kernel::Definition {
                    name,
                    r#type: lower(&ty)?,
                    value: lower(&value)?,
                    opaque_body: true,
                },
            ))
        }
        _ => unsupported(d.node, "this kind of declaration"),
    }
}

/// A trait's interface (`core.check.trait`): a field per `where` bound
/// whose trait has one (`gen.trait.where`), then one per logical member,
/// over the models of `Self`, the trait's parameters, its associated types
/// and the hidden ones of its `where` bounds. `None` when it has no fields
/// or one does not lower, which that member then reports.
fn build_interface(
    env: &mut Env,
    d: &t::TypedDecl,
    by_path: &BTreeMap<&str, &t::TypedDecl>,
) -> Option<Interface> {
    let t::DeclKind::Trait(tr) = &d.kind else {
        return None;
    };
    let path = d.path_of(d.path).to_string();
    // a trait bound to Core's by language item has Core's name
    let core = env
        .bound
        .get(&path)
        .cloned()
        .unwrap_or_else(|| path.clone());
    let mut assocs = tr.assocs.clone();
    let mut bounds = vec![];
    for (k, w) in tr.wheres.iter().enumerate() {
        let j = d.path_of(w.bound.r#trait);
        let (field, js) = match env.interfaces.get(j) {
            Some(ji) => (true, ji.assocs.clone()),
            None => match env.trait_assocs.get(j) {
                Some(js) if j != MODEL => (false, js.clone()),
                _ => return None,
            },
        };
        assocs.extend(js.iter().map(|n| where_assoc(k, n)));
        bounds.push((j.to_string(), js, field));
    }
    let model = |n: &str| c::kernel::model_name(&c::kernel::assoc_name("Self", &path, n));
    let params = std::iter::once("Self".to_string())
        .chain(tr.type_params.iter().map(|q| q.name.clone()))
        .map(|a| c::kernel::model_name(&a))
        .chain(assocs.iter().map(|n| model(n)))
        .collect();
    let mut iface = Interface {
        name: format!("{core}.interface"),
        params,
        assocs,
        members: vec![],
        laws: BTreeSet::new(),
        wheres: vec![],
    };
    let built = (|| -> Option<()> {
        for (k, (w, (j, js, field))) in tr.wheres.iter().zip(bounds).enumerate() {
            // the `where` bounds before it, which its types may name
            env.interfaces.insert(path.clone(), iface.clone());
            let tys = Types { env: &*env, d };
            let at = tys.image(d.node, w.ty).ok()?;
            let args = w
                .bound
                .args
                .iter()
                .map(|a| tys.image(d.node, *a))
                .collect::<R<Vec<_>>>()
                .ok()?;
            if field {
                let ji = &env.interfaces[&j];
                let ty = c::tree::apps(
                    c::tree::c(&ji.name, &[]),
                    std::iter::once(at.clone())
                        .chain(args.iter().cloned())
                        .chain(js.iter().map(|n| c::TmTree::Var {
                            x: model(&where_assoc(k, n)),
                        })),
                );
                iface.members.push((where_field(k), ty));
            }
            iface.wheres.push(Where {
                at,
                r#trait: j,
                args,
                assocs: js,
                field,
            });
        }
        env.interfaces.insert(path.clone(), iface.clone());
        for (m, p) in &tr.members {
            let Some(md) = by_path.get(d.path_of(*p)) else {
                continue;
            };
            let t::DeclKind::LogicFn(f) = &md.kind else {
                continue;
            };
            let ty = (Types { env: &*env, d: md }).member_type(f, &path).ok()?;
            if matches!(md.ty(f.ret), t::Ty::Proof(_)) {
                iface.laws.insert(m.clone());
            }
            iface.members.push((m.clone(), ty));
            // later members' types may call it through `Self`'s bound
            env.interfaces.insert(path.clone(), iface.clone());
        }
        Some(())
    })();
    env.interfaces.remove(&path);
    match built {
        Some(()) if !iface.members.is_empty() => Some(iface),
        _ => None,
    }
}

/// The logical family of a trait with no logical members or laws: over the
/// receiver, the trait's arguments and its associated types (`arity` in
/// all), every interface is `PUnit`, and every implementation's witness is
/// its one value (`TraitDecl.dictTy`).
fn trivial_interface(arity: usize) -> c::TmTree {
    (0..arity).fold(c::tree::c("PUnit", &[1]), |body, _| c::TmTree::Lam {
        domain: Box::new(c::TmTree::Sort { u: 1 }),
        body: Box::new(body),
    })
}

/// Where the statements of one elaborated function come from: its file,
/// its declaration's node, and the source node of each statement.
#[derive(Debug, Clone, PartialEq)]
pub struct FnOrigins {
    pub name: String,
    pub file: u32,
    pub decl: t::NodeId,
    pub origins: Origins,
    /// What the body may leave unused (RFC 0050 U2).
    pub unwritten: Vec<Unwritten>,
}

/// Check a program, filling each body's holes and current values by
/// elaboration's search in the same pass, and write what each resolved to
/// in (`elab.hole`): the program it leaves is the one that pass checked.
pub fn fill_holes(st: &mut Store, p: &mut c::Program) -> Result<(), c::error::CoreError> {
    let fs = c::check::check_program_with(st, p, Some(&FactSearch))?;
    *p = mem::take(p).filled(st, &fs);
    Ok(())
}

/// Elaborate a set of declarations into one program, in their order.
pub fn elaborate_program(st: &mut Store, env: &Env, decls: &[t::TypedDecl]) -> R<c::Program> {
    elaborate_program_with_origins(st, env, decls).map(|(p, _)| p)
}

/// `elaborate_program`, with where each function's statements come from,
/// for locating Core's errors (`CoreError.path`) in the source.
pub fn elaborate_program_with_origins(
    st: &mut Store,
    env: &Env,
    decls: &[t::TypedDecl],
) -> R<(c::Program, Vec<FnOrigins>)> {
    elaborate_program_over(st, env, decls, c::prelude())
}

/// The program of `decls` linked after `library`, a program already
/// checked with its own declarations (the standard library's, with the
/// prelude): `decls` are elaborated against it, and only the program's
/// own declarations follow it. The bodies of `library` are not to be
/// checked again (`core.syntax.decls`, [`c::check::check_program_over`]).
pub fn elaborate_program_after(
    st: &mut Store,
    env: &Env,
    decls: &[t::TypedDecl],
    library: &c::Program,
) -> R<(c::Program, Vec<FnOrigins>)> {
    let (p, origins) = elaborate_program_over(st, env, decls, library)?;
    Ok((p.linked_after(library), origins))
}

fn elaborate_program_over(
    st: &mut Store,
    env: &Env,
    decls: &[t::TypedDecl],
    base: &c::Program,
) -> R<(c::Program, Vec<FnOrigins>)> {
    let mut p = c::Program {
        pointer_width: Some(env.pointer_width),
        ..Default::default()
    };
    let mut origins = Vec::new();
    let mut prims = BTreeMap::new();
    // A trait member's declaration gives its trait the member's signature,
    // with the receiver `Self` and the trait's parameters left free.
    let mut member_sigs: BTreeMap<String, c::FnSig> = BTreeMap::new();
    // A member with a body: that body is the trait's default, a function
    // over `Self` and the trait's parameters (`core.check.trait`).
    let mut defaults: BTreeSet<String> = BTreeSet::new();
    let mut pending: Vec<Pending> = vec![];
    let mut sigs: Vec<PendingSig> = vec![];
    // Each declaration is elaborated in a store of its own over what the
    // environment holds, and what it keeps is made in the program's store
    // in source order: what its search made and dropped is let go with
    // its store, and the program's ids do not depend on the order in
    // which declarations are elaborated.
    let shared = Arc::new(mem::take(st));
    *st = Store::over_sealed(shared.clone());
    for d in decls {
        let path = d.path_of(d.path).to_string();
        let mut own = Store::over_sealed(shared.clone());
        let mut elaborated = elaborate(&mut own, env, d)?;
        elaborated.ids(&mut c::ids::Moved::new(&own, st));
        drop(own);
        if let Some(m) = env.members.get(&path)
            && !env.logic_decls.contains(&path)
        {
            let Elaborated::Fn(f) = &elaborated else {
                return unsupported(d.node, "this kind of trait member");
            };
            if !f.sig_holes.is_empty() {
                return unsupported(
                    d.node,
                    "a trait member whose contract leaves proofs to find",
                );
            }
            let mut sig = f.sig.clone();
            if sig.type_params.len() < m.trait_arity {
                return unsupported(d.node, "a trait member without its trait's types");
            }
            sig.type_params.drain(..m.trait_arity);
            // the trait's indices are the trait's binders, not the member's
            // (`core.check.trait`)
            if sig.generic.len() < m.trait_indices {
                return unsupported(d.node, "a trait member without its trait's indices");
            }
            sig.generic.drain(..m.trait_indices);
            member_sigs.insert(path.clone(), sig);
            if f.body.is_none() {
                continue;
            }
            defaults.insert(path);
        }
        match elaborated {
            Elaborated::Fn(f) => {
                let ElabFn {
                    name,
                    sig,
                    body,
                    origins: o,
                    prims: ps,
                    sig_holes,
                    unwritten,
                } = *f;
                if !sig_holes.is_empty() {
                    sigs.push(PendingSig {
                        name: name.clone(),
                        file: d.file,
                        holes: sig_holes,
                    });
                }
                prims.extend(ps);
                origins.push(FnOrigins {
                    name: name.clone(),
                    file: d.file,
                    decl: d.node,
                    origins: o,
                    unwritten,
                });
                if let Some(b) = body {
                    p.bodies.push((name.clone(), b));
                }
                p.fns.push((name, sig));
            }
            Elaborated::Struct(s) => p.structs.push(s),
            Elaborated::Enum(e) => p.enums.push(e),
            Elaborated::Trait(t, i) => {
                p.traits.push(t);
                p.inductives.extend(i);
            }
            Elaborated::Impl(i) => p.impls.push(i),
            Elaborated::Definition(def) => p.definitions.push(def),
            Elaborated::Pending(def) => pending.push(*def),
            Elaborated::Inductive(i) => p.inductives.push(i),
            Elaborated::Bound(b) => p.bound.extend(b),
            Elaborated::Perm(name, linear) => p.perms.push((name, linear)),
            Elaborated::Record(r) => p.records.push(r),
            Elaborated::Nothing => {}
        }
    }
    p.inductives.extend(env.model_inductives.iter().cloned());
    p.inductives = inductives_in_order(mem::take(p.inductives.make_mut())).into();
    if !pending.is_empty() || !sigs.is_empty() {
        fill_definitions(st, &mut p, pending, sigs, true, base, env.pow_fn.as_deref())?;
    }
    p.definitions = in_dependency_order(mem::take(p.definitions.make_mut())).into();
    // In the order the trait declares them.
    for d in decls {
        let t::DeclKind::Trait(tr) = &d.kind else {
            continue;
        };
        let name = d.path_of(d.path);
        let Some(t) = p.traits.iter_mut().find(|t| t.name == name) else {
            continue;
        };
        for (m, path) in &tr.members {
            let path = d.path_of(*path);
            if let Some(sig) = member_sigs.remove(path) {
                t.members.push((m.clone(), sig));
            }
            if defaults.contains(path) {
                t.defaults.push((m.clone(), path.to_string()));
            }
        }
    }
    // The primitives first, by name, so the program does not depend on
    // which declaration asked for one first.
    let mut fns = vec![(DROP.to_string(), drop_sig())];
    fns.extend(prims);
    fns.append(p.fns.make_mut());
    p.fns = fns.into();
    Ok((p, origins))
}

/// The constants a kernel term names.
fn constants(t: &proverb_core::proof_kernel::Term) -> BTreeSet<&str> {
    use proverb_core::proof_kernel::Term as T;
    fn go<'t>(t: &'t T, out: &mut BTreeSet<&'t str>) {
        match t {
            T::Constant { name, .. } => {
                out.insert(name);
            }
            T::App { r#fn: a, arg: b }
            | T::Lam { domain: a, body: b }
            | T::Pi { domain: a, body: b } => {
                go(a, out);
                go(b, out);
            }
            T::LetE {
                r#type,
                value,
                body,
            } => {
                go(r#type, out);
                go(value, out);
                go(body, out);
            }
            T::Sort { .. } | T::Bound { .. } | T::Nat { .. } => {}
        }
    }
    let mut out = BTreeSet::new();
    go(t, &mut out);
    out
}

/// Definitions each after those it names (the kernel admits them in
/// order); among those free to go, in the order given. Recursive ones
/// are refused before this, so the order exists.
/// Inductive types, each after the others its constructors name.
fn inductives_in_order(
    mut rest: Vec<proverb_core::proof_kernel::Inductive>,
) -> Vec<proverb_core::proof_kernel::Inductive> {
    let mut done = Vec::new();
    while !rest.is_empty() {
        let names: BTreeSet<String> = rest.iter().map(|i| i.name.clone()).collect();
        let ready = rest
            .iter()
            .position(|i| {
                i.ctors.iter().all(|c| {
                    constants(&c.r#type)
                        .iter()
                        .all(|n| *n == i.name || !names.contains(*n))
                })
            })
            .unwrap_or(0);
        done.push(rest.remove(ready));
    }
    done
}

/// The logic fns whose bodies leave proofs to the search, as definitions
/// (`elab.hole`): with every definition in dependency order, each found
/// where its holes stand, read with a kernel that has admitted those
/// before it. The checker admits the program again on its own.
///
/// `strict`, the first logic fn whose proofs are not found stops; else
/// each is left out, with those that use it, and listed with why.
pub(crate) fn fill_definitions(
    st: &mut Store,
    p: &mut c::Program,
    pending: Vec<Pending>,
    sigs: Vec<PendingSig>,
    strict: bool,
    base: &c::Program,
    pow: Option<&str>,
) -> R<Vec<(String, Unsupported)>> {
    let mut failed: Vec<(String, Unsupported)> = vec![];
    let mut search = c::Program {
        definitions: vec![].into(),
        ..p.clone()
    }
    .linked_after(base);
    search.fns.clear();
    search.bodies.clear();
    // the base's definitions are checked (the prelude, or a library
    // checked when it was built, whose proofs it does not keep), and the
    // checker admits the program again on its own
    let mut k = c::kernel::Kernel::new_after(st, &search, base);
    let names: BTreeSet<String> = p
        .definitions
        .iter()
        .map(|d| d.name.clone())
        .chain(pending.iter().map(|d| d.name.clone()))
        .collect();
    let mut ready: Vec<proverb_core::proof_kernel::Definition> =
        mem::take(p.definitions.make_mut());
    let mut pending = pending;
    while !ready.is_empty() || !pending.is_empty() {
        let failed_names: BTreeSet<String> = failed.iter().map(|(n, _)| n.clone()).collect();
        let blocks = |used: &BTreeSet<&str>, me: &str| {
            used.iter().any(|n| {
                *n != me && names.contains(*n) && !done_name(p, n) && !failed_names.contains(*n)
            })
        };
        let uses_failed = |used: &BTreeSet<&str>| used.iter().any(|n| failed_names.contains(*n));
        if let Some(i) = ready.iter().position(|d| {
            let mut used = constants(&d.r#type);
            used.extend(constants(&d.value));
            !blocks(&used, &d.name)
        }) {
            let d = ready.remove(i);
            let mut used = constants(&d.r#type);
            used.extend(constants(&d.value));
            if uses_failed(&used) {
                failed.push((
                    d.name.clone(),
                    Unsupported {
                        node: t::NodeId(0),
                        construct: "a logic fn using one whose proofs are not found",
                        internal: false,
                        diagnostic: None,
                    },
                ));
                continue;
            }
            if k.admit_definition(st, d.clone()).is_err() {
                failed.push((d.name.clone(), not_admitted()));
            }
            p.definitions.push(d);
            continue;
        }
        let i = pending
            .iter()
            .position(|d| {
                let mut used = holes::constants(&d.def.ty);
                used.extend(holes::constants(&d.def.value));
                !blocks(&used, &d.name)
            })
            .unwrap_or(0);
        let Pending { name, file, def } = pending.remove(i);
        let node = def.holes.first().map(|h| h.node).unwrap_or(t::NodeId(0));
        let mut used = holes::constants(&def.ty);
        used.extend(holes::constants(&def.value));
        let outcome = if uses_failed(&used) {
            unsupported(
                node,
                "a logic fn using one whose proofs are not found or the kernel does not admit",
            )
        } else {
            match holes::fill(&k, st, &def.value) {
                Ok(v) => Ok(v),
                Err(holes::Unfilled::Unproved(id)) => {
                    let h = def.holes.iter().find(|h| h.id == id);
                    Err(Unsupported {
                        node: h.map(|h| h.node).unwrap_or(node),
                        construct: "a proof",
                        internal: false,
                        diagnostic: Some(
                            Unproved {
                                file,
                                callee: h.map(|h| h.callee.clone()).unwrap_or_default(),
                            }
                            .into(),
                        ),
                    })
                }
                Err(holes::Unfilled::Form) => {
                    unsupported(node, "a logic fn whose proofs stand under this form")
                }
            }
        };
        let value = match outcome {
            Ok(v) => v,
            Err(e) if strict => return Err(e),
            Err(e) => {
                failed.push((name, e));
                continue;
            }
        };
        let lower = |t: &c::TmTree| {
            c::tree::lower_closed(t)
                .or_else(|_| unsupported(node, "a logic fn the kernel does not represent"))
        };
        if let Some(shape) = &def.fuel {
            // `f.body`, `f.fuel`, `f`, then the equation `f.unfold`
            // (`logic.fn.total`).
            let functional = lower(&value)?;
            let mut defs = vec![proverb_core::proof_kernel::Definition {
                name: fuel::body_name(&name),
                r#type: lower(&fuel::body_type(shape))?,
                value: functional.clone(),
                opaque_body: false,
            }];
            for f in fuel::definitions(&name, shape) {
                defs.push(proverb_core::proof_kernel::Definition {
                    name: f.name,
                    r#type: lower(&f.ty)?,
                    value: lower(&f.value)?,
                    opaque_body: false,
                });
            }
            let mut admitted = true;
            for d in defs {
                if admitted && k.admit_definition(st, d.clone()).is_err() {
                    failed.push((name.clone(), not_admitted()));
                    admitted = false;
                }
                p.definitions.push(d);
            }
            if admitted && shape.level == 1 {
                let functional = c::tree::embed(&functional);
                // A body congruence does not pass leaves the fn without its
                // equation: `unfold!` of it then finds no proof.
                let mut equation = false;
                if let Ok(theorems) =
                    fuel::equation(&k, st, &p.inductives, &name, shape, &functional)
                {
                    equation = true;
                    for t in theorems {
                        let d = proverb_core::proof_kernel::Definition {
                            name: t.name,
                            r#type: lower(&t.ty)?,
                            value: lower(&t.value)?,
                            opaque_body: false,
                        };
                        if k.admit_definition(st, d.clone()).is_err() {
                            equation = false;
                            break;
                        }
                        p.definitions.push(d);
                    }
                }
                // The standard library's power (language item
                // `logic.pow`): its recursion equations, from its equation,
                // and from them `pow(2, n) = pow2(n)` ([`pow2_lemma`]), by
                // which the search moves between the library's statements
                // and Core's shifts, stated with the prelude's `pow2`.
                if pow == Some(name.as_str()) {
                    let named = equation.then(|| pow_equations(&name)).and_then(|ds| {
                        ds.into_iter()
                            .map(|(n, ty, v)| {
                                let d = proverb_core::proof_kernel::Definition {
                                    name: n,
                                    r#type: c::tree::lower_closed(&ty).ok()?,
                                    value: c::tree::lower_closed(&v).ok()?,
                                    opaque_body: false,
                                };
                                k.admit_definition(st, d.clone()).ok()?;
                                Some(d)
                            })
                            .collect::<Option<Vec<_>>>()
                    });
                    match named {
                        Some(ds) => {
                            p.definitions.extend(ds);
                        }
                        None => failed.push((
                            name.clone(),
                            Unsupported {
                                node,
                                construct: "a power whose recursion equations are not shown",
                                internal: false,
                                diagnostic: None,
                            },
                        )),
                    }
                }
            }
            continue;
        }
        let d = proverb_core::proof_kernel::Definition {
            r#type: lower(&def.ty)?,
            value: lower(&value)?,
            name,
            opaque_body: false,
        };
        if k.admit_definition(st, d.clone()).is_err() {
            failed.push((d.name.clone(), not_admitted()));
        }
        p.definitions.push(d);
    }
    // Then the contracts, with every definition admitted.
    for PendingSig { name, file, holes } in sigs {
        let Some(at) = p.fns.iter().position(|(n, _)| *n == name) else {
            continue;
        };
        let node = holes.first().map(|h| h.node).unwrap_or(t::NodeId(0));
        k.scope = p.fns[at].1.type_params.clone();
        let failed_names: BTreeSet<&str> = failed.iter().map(|(n, _)| n.as_str()).collect();
        let sig = &p.fns[at].1;
        let mut used = BTreeSet::new();
        for a in sig
            .needs
            .iter()
            .map(|q| &q.ty)
            .chain(sig.gives.iter().map(|g| &g.1))
        {
            if let c::LogicalTy::Ty { r#type } = a {
                used.extend(c::terms::constants(st, *r#type));
            }
        }
        let uses_failed = used.iter().any(|n| failed_names.contains(n.as_str()));
        drop(failed_names);
        let outcome = if !uses_failed {
            fill_sig(&k, st, &mut p.fns[at].1).map_err(|e| match e {
                holes::Unfilled::Unproved(id) => {
                    let h = holes.iter().find(|h| h.id == id);
                    Unsupported {
                        node: h.map(|h| h.node).unwrap_or(node),
                        construct: "a proof",
                        internal: false,
                        diagnostic: Some(
                            Unproved {
                                file,
                                callee: h.map(|h| h.callee.clone()).unwrap_or_default(),
                            }
                            .into(),
                        ),
                    }
                }
                holes::Unfilled::Form => Unsupported {
                    node,
                    construct: "a contract whose proofs stand under this form",
                    internal: false,
                    diagnostic: None,
                },
            })
        } else {
            unsupported(
                node,
                "a contract after a logic fn the kernel does not admit",
            )
        };
        match outcome {
            Ok(()) => {}
            Err(e) if strict => return Err(e),
            Err(e) => failed.push((name, e)),
        }
    }
    Ok(failed)
}

/// The recursion equations of the power `f` (language item `logic.pow`),
/// by its equation `f.unfold`: `f.zero : forall b, f b 0 = 1`, by
/// computation, and `f.succ : forall b e, f b (e + 1) = b * f b e`, where
/// the body's recursive call is at `(e + 1) - 1` as a `Nat` (`Int.toNat` of
/// `Int.subNatNat`), which is `e` by the prelude's `Int.toNat_subNatNat_add`;
/// then [`pow2_lemma`] from them. Each with its type and proof.
fn pow_equations(f: &str) -> Vec<(String, c::TmTree, c::TmTree)> {
    use c::tree::{app, apps, c as k, eq, nat};
    let n = || k("Nat", &[]);
    let b = |i: u32| c::TmTree::Bound { i };
    let pi = |body: c::TmTree| c::TmTree::Pi {
        domain: Box::new(n()),
        body: Box::new(body),
    };
    let lam = |body: c::TmTree| c::TmTree::Lam {
        domain: Box::new(n()),
        body: Box::new(body),
    };
    let pow = |x: c::TmTree, e: c::TmTree| apps(k(f, &[]), [x, e]);
    let unfold = |x: c::TmTree, e: c::TmTree| apps(k(&fuel::unfold_name(f), &[]), [x, e]);
    let times = |x: c::TmTree, e: c::TmTree| apps(k("Nat.mul", &[]), [x.clone(), pow(x, e)]);
    // Under `b` (#1) and `e` (#0).
    let se = app(k("Nat.succ", &[]), b(0));
    let one_le = apps(
        k("Nat.succ_le_succ", &[]),
        [nat(0), b(0), app(k("Nat.zero_le", &[]), b(0))],
    );
    let nonneg = apps(
        k("Int.subNatNat_nonneg", &[]),
        [se.clone(), nat(1), one_le.clone()],
    );
    let pred = apps(
        k("Int.toNat", &[]),
        [
            apps(k("Int.subNatNat", &[]), [se.clone(), nat(1)]),
            nonneg.clone(),
        ],
    );
    // `(e + 1) - 1 = e`: `pred` of `toNat (subNatNat (e + 1) 1) + 1 = e + 1`.
    let back = apps(
        k("Eq.congrArg'", &[]),
        [
            n(),
            n(),
            k("Nat.pred", &[]),
            apps(k("Nat.add", &[]), [pred.clone(), nat(1)]),
            se.clone(),
            apps(
                k("Int.toNat_subNatNat_add", &[]),
                [se.clone(), nat(1), nonneg, one_le],
            ),
        ],
    );
    // `b * f b x` at `x`, under one more binder.
    let at = c::TmTree::Lam {
        domain: Box::new(n()),
        body: Box::new(times(b(2), b(0))),
    };
    let step = apps(
        k("Eq.congrArg'", &[]),
        [n(), n(), at, pred.clone(), b(0), back],
    );
    let succ = apps(
        k("lean.Eq.trans@1", &[]),
        [
            n(),
            pow(b(1), se.clone()),
            times(b(1), pred),
            times(b(1), b(0)),
            unfold(b(1), se.clone()),
            step,
        ],
    );
    // `pow2_lemma`: `forall n, f 2 n = pow2 n` by recursion on `n`, from
    // the two equations: `f 2 0 = 1`, which `pow2 0` computes to, and
    // `f 2 (m + 1) = 2 * f 2 m = 2 * pow2 m`, which `pow2 (m + 1)` computes
    // to.
    let p2 = |e: c::TmTree| app(k("pow2", &[]), e);
    let two = || nat(2);
    let claim = |e: c::TmTree| eq(n(), pow(two(), e.clone()), p2(e));
    let mul2 = |x: c::TmTree| apps(k("Nat.mul", &[]), [two(), x]);
    // Under `m` (#1) and the claim at `m` (#0).
    let step_body = apps(
        k("lean.Eq.trans@1", &[]),
        [
            n(),
            pow(two(), app(k("Nat.succ", &[]), b(1))),
            mul2(pow(two(), b(1))),
            mul2(p2(b(1))),
            apps(k(&format!("{f}.succ"), &[]), [two(), b(1)]),
            apps(
                k("Eq.congrArg'", &[]),
                [n(), n(), lam(mul2(b(0))), pow(two(), b(1)), p2(b(1)), b(0)],
            ),
        ],
    );
    let step = lam(c::TmTree::Lam {
        domain: Box::new(claim(b(0))),
        body: Box::new(step_body),
    });
    let by_recursion = lam(apps(
        k("Nat.rec", &[0]),
        [
            lam(claim(b(0))),
            app(k(&format!("{f}.zero"), &[]), two()),
            step,
            b(0),
        ],
    ));
    vec![
        (
            format!("{f}.zero"),
            pi(eq(n(), pow(b(0), nat(0)), nat(1))),
            lam(unfold(b(0), nat(0))),
        ),
        (
            format!("{f}.succ"),
            pi(pi(eq(n(), pow(b(1), se), times(b(1), b(0))))),
            lam(lam(succ)),
        ),
        (pow2_lemma(f), pi(claim(b(0))), by_recursion),
    ]
}

/// The name of the theorem `forall n, pow(2, n) = pow2(n)` for the standard
/// library's power `pow` (language item `logic.pow`), which elaboration
/// proves from its recursion equations where the library defines it: the
/// search's link between the library's statements, made with `pow`, and
/// Core's shifts, stated with the prelude's `pow2`.
pub fn pow2_lemma(pow: &str) -> String {
    format!("{pow}.pow2")
}

fn not_admitted() -> Unsupported {
    Unsupported {
        node: t::NodeId(0),
        construct: "a logic fn the kernel does not admit",
        internal: false,
        diagnostic: None,
    }
}

/// Fill the holes of a function's contract (`elab.hole`), with its type
/// parameters in the kernel's scope: each `needs` entry's proposition is
/// read with the
/// logical parameters and the parameters' snapshots as locals, and the
/// entries before it as facts; each `gives` entry's also with every
/// `needs` entry, the result and each `&mut` parameter's final value.
fn fill_sig(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    sig: &mut c::FnSig,
) -> Result<(), holes::Unfilled> {
    let mut l: Vec<(String, c::LogicalTy)> = sig.generic.clone();
    for (x, (_, ty)) in &sig.params {
        l.push((x.clone(), k.snap(st, ty)));
    }
    let fill = |st: &mut Store, l: &[(String, c::LogicalTy)], a: &mut c::LogicalTy| {
        if let c::LogicalTy::Ty { r#type } = a
            && st.info(r#type.0).has_hole()
        {
            let t = c::tree::tree(st, *r#type);
            let filled = holes::fill_in(k, st, l, &t, None)?;
            *r#type = c::tree::id(st, &filled);
        }
        Ok(())
    };
    for q in &mut sig.needs {
        fill(st, &l, &mut q.ty)?;
        l.push((q.name.clone(), q.ty.clone()));
    }
    if let c::FnResult::Owned { ty } = &sig.ret {
        l.push((sig.result.clone(), k.snap(st, ty)));
    }
    for (x, (m, ty)) in &sig.params {
        if *m == c::Mode::Mut {
            l.push((c::kernel::final_name(x), k.snap(st, ty)));
        }
    }
    for (x, a) in &mut sig.gives {
        fill(st, &l, a)?;
        l.push((x.clone(), a.clone()));
    }
    Ok(())
}

/// The logic fns among `items` whose proofs the search does not find,
/// by path, and why: what a program of these declarations would leave
/// out (`elab.hole`).
pub fn unfilled(st: &mut Store, env: &Env, items: Vec<Elaborated>) -> Vec<(String, String)> {
    let mut p = c::Program {
        pointer_width: Some(env.pointer_width),
        ..Default::default()
    };
    let mut pending = vec![];
    let mut sigs = vec![];
    for e in items {
        match e {
            Elaborated::Struct(s) => p.structs.push(s),
            Elaborated::Enum(e) => p.enums.push(e),
            Elaborated::Trait(_, i) => p.inductives.extend(i),
            Elaborated::Definition(d) => p.definitions.push(d),
            Elaborated::Pending(d) => pending.push(*d),
            Elaborated::Inductive(i) => p.inductives.push(i),
            Elaborated::Bound(b) => p.bound.extend(b),
            Elaborated::Perm(name, linear) => p.perms.push((name, linear)),
            Elaborated::Record(r) => p.records.push(r),
            Elaborated::Fn(f) if !f.sig_holes.is_empty() => {
                sigs.push(PendingSig {
                    name: f.name.clone(),
                    file: 0,
                    holes: f.sig_holes.clone(),
                });
                p.fns.push((f.name.clone(), f.sig.clone()));
            }
            Elaborated::Fn(_) | Elaborated::Impl(_) | Elaborated::Nothing => {}
        }
    }
    if pending.is_empty() && sigs.is_empty() {
        return vec![];
    }
    p.inductives.extend(env.model_inductives.iter().cloned());
    p.inductives = inductives_in_order(mem::take(p.inductives.make_mut())).into();
    match fill_definitions(
        st,
        &mut p,
        pending,
        sigs,
        false,
        c::prelude(),
        env.pow_fn.as_deref(),
    ) {
        Ok(failed) => failed
            .into_iter()
            .map(|(n, e)| (n, e.to_string()))
            .collect(),
        Err(_) => vec![],
    }
}

fn done_name(p: &c::Program, n: &str) -> bool {
    p.definitions.iter().any(|d| d.name == n)
}

fn in_dependency_order(
    mut rest: Vec<proverb_core::proof_kernel::Definition>,
) -> Vec<proverb_core::proof_kernel::Definition> {
    let mut done: Vec<proverb_core::proof_kernel::Definition> = Vec::new();
    while !rest.is_empty() {
        let names: BTreeSet<String> = rest.iter().map(|d| d.name.clone()).collect();
        let ready = rest
            .iter()
            .position(|d| {
                let mut used = constants(&d.r#type);
                used.extend(constants(&d.value));
                used.iter().all(|n| !names.contains(*n))
            })
            .unwrap_or(0);
        done.push(rest.remove(ready));
    }
    done
}

/// The primitive operation for `op` on operands of types `ins` with a
/// result of type `ret` (`ops.split`, `core.check.prim`), named by the
/// operation and the operand types. Operations that cannot fail (`>>`,
/// the bitwise operators, comparisons and `!`) take no proof; `>>` and the
/// bitwise operators are wrapping, which for them is exact. A bare
/// `+ - * <<`, negation, `/` and `%` are proved (RFC 0003: `a + b` means
/// `a.add<Proved>(b)`, lowered to a proved primitive with no run-time
/// test), and their proof is a hole elaboration cannot fill yet.
fn prim_sig(
    st: &mut Store,
    op: t::PrimOp,
    ins: &[c::Ty],
    ret: &c::Ty,
) -> Option<(String, c::FnSig)> {
    let (key, i) = prim_op(op);
    intrinsic_sig(st, key, i, ins, ret)
}

/// `x as T` between integers (`ops.int.convert`): exact when every value
/// of the source fits `T`, and otherwise proved, taking a proof that `x`
/// fits (RFC 0003, `ops.by.prop`).
fn convert_sig(st: &mut Store, from: &c::Ty, to: &c::Ty) -> Option<(String, c::FnSig)> {
    let mode = |mode| c::Intrinsic::Convert { mode };
    let from = std::slice::from_ref(from);
    let (name, sig) = match intrinsic_sig(st, "convert.proved", mode(c::OpMode::Proved), from, to) {
        Some(x) => x,
        None => intrinsic_sig(st, "convert", mode(c::OpMode::Wrapping), from, to)?,
    };
    // Named by the destination too: `$convert.u32.to.u8`.
    Some((format!("{name}.to.{}", c::print::ty(st, to)), sig))
}

/// The intrinsic an operator on primitive operands is, and the key its
/// name starts with.
fn prim_op(op: t::PrimOp) -> (&'static str, c::Intrinsic) {
    use c::{ArithOp as A, CmpOp as C, Intrinsic as I};
    use t::PrimOp as P;
    let arith = |op| I::Arith {
        op,
        mode: c::OpMode::Wrapping,
    };
    // A bare `+ - * / % <<` and unary `-` are proved: the operation takes
    // a proof that its result is exact (RFC 0003, `ops.by.prop`).
    let proved = |op| I::Arith {
        op,
        mode: c::OpMode::Proved,
    };
    let (key, i) = match op {
        P::Add => ("add.proved", proved(A::Add)),
        P::Sub => ("sub.proved", proved(A::Sub)),
        P::Mul => ("mul.proved", proved(A::Mul)),
        P::Div => ("div.proved", proved(A::Div)),
        P::Rem => ("rem.proved", proved(A::Rem)),
        P::Shl => ("shl.proved", proved(A::Shl)),
        P::Neg => (
            "neg.proved",
            I::Neg {
                mode: c::OpMode::Proved,
            },
        ),
        P::Shr => ("shr", arith(A::Shr)),
        P::BitAnd => ("and", arith(A::And)),
        P::BitOr => ("or", arith(A::Or)),
        P::BitXor => ("xor", arith(A::Xor)),
        P::Eq => ("eq", I::Cmp { op: C::Eq }),
        P::Ne => ("ne", I::Cmp { op: C::Ne }),
        P::Lt => ("lt", I::Cmp { op: C::Lt }),
        P::Le => ("le", I::Cmp { op: C::Le }),
        P::Gt => ("gt", I::Cmp { op: C::Gt }),
        P::Ge => ("ge", I::Cmp { op: C::Ge }),
        P::Not => ("not", I::Not),
    };
    (key, i)
}

/// The primitive operation `i` on operands of types `ins`, named by `key`
/// and the operand types, when Core admits it (`core.check.prim`).
fn intrinsic_sig(
    st: &mut Store,
    key: &str,
    i: c::Intrinsic,
    ins: &[c::Ty],
    ret: &c::Ty,
) -> Option<(String, c::FnSig)> {
    let mut name = format!("${key}");
    for u in ins {
        name.push('.');
        name.push_str(&c::print::ty(st, u));
    }
    let params: Vec<(String, (c::Mode, c::Ty))> = ins
        .iter()
        .enumerate()
        .map(|(k, u)| (format!("x{k}"), (c::Mode::Val, u.clone())))
        .collect();
    // The proof is owed after the operands it speaks of (`div(o1, o2; t)`).
    let needs = if i.proved() {
        let named: Vec<(&str, &c::Ty)> = params.iter().map(|q| (q.0.as_str(), &q.1.1)).collect();
        vec![c::NeedsParam {
            name: "h".to_string(),
            mode: c::Mode::Val,
            ty: c::LogicalTy::Ty {
                r#type: c::check::prim_bound(st, i, &named, ret)?,
            },
            perm: false,
            after: None,
        }]
    } else {
        vec![]
    };
    let sig = c::FnSig {
        type_params: vec![],
        generic: vec![],
        params,
        needs,
        ret: c::FnResult::Owned { ty: ret.clone() },
        result: "result".into(),
        gives: vec![],
        results: 0,
        scope_enter: false,
        scope_exit: false,
        c_abi: false,
        drop_def: false,
        erased: false,
        intrinsic: Some(i),
        closed: vec![],
        held: vec![],
    };
    c::check::intrinsic_ok(i, &sig).then_some((name, sig))
}

/// The Core name of a function's `i`th local, as [`local_names`] names it,
/// read from the locals before it alone.
fn local_name(f: &t::FnDecl, i: usize) -> String {
    let name = &f.locals[i].name;
    match f.locals[..i].iter().filter(|l| l.name == *name).count() {
        0 => name.clone(),
        n => format!("{name}'{n}"),
    }
}

/// Core names for the locals of a function: a source name stays as it is
/// where one local has it, and shadowed names are numbered after it.
fn local_names(f: &t::FnDecl) -> Vec<String> {
    let mut seen: BTreeMap<&str, u32> = BTreeMap::new();
    f.locals
        .iter()
        .map(|l| {
            let n = seen.entry(l.name.as_str()).or_insert(0);
            *n += 1;
            if *n == 1 {
                l.name.clone()
            } else {
                format!("{}'{}", l.name, *n - 1)
            }
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Types and signatures

/// What logic reads an element an alias is bound to as
/// ([`Body::note_element`]).
#[derive(Clone)]
struct Element {
    /// the snapshot type of the sequence's elements
    snapshot: c::TmTree,
    /// an array's length; `None` for a slice
    len: Option<c::TmTree>,
    /// the model of the frozen index, its current value numbered 0
    i: c::TmTree,
}

#[derive(Clone, Copy)]
struct Types<'a> {
    env: &'a Env,
    d: &'a t::TypedDecl,
}

impl Types<'_> {
    /// The struct a `Model` implementation gives its own model and that
    /// model (`types.logical.model.replace`), where the implementation is
    /// for the struct at its own type parameters, in order, and its `model`
    /// function takes them in that order: the model type is then over the
    /// struct's parameters' variables, and the function a definition over
    /// them. `params_of` gives a struct's or logic fn's type parameters.
    fn own_model(
        &self,
        i: &t::ImplDecl,
        params_of: &dyn Fn(&str) -> Option<Vec<String>>,
    ) -> Option<(String, OwnModel)> {
        let t::Ty::Adt { path, args, .. } = self.d.ty(i.self_ty) else {
            return None;
        };
        let target = self.d.path_of(*path).to_string();
        let names: Vec<String> = args
            .iter()
            .map(|a| match self.d.ty(*a) {
                t::Ty::Param(n) => Some(n.clone()),
                _ => None,
            })
            .collect::<Option<_>>()?;
        let f = i
            .members
            .iter()
            .find(|(m, _)| m == "model")
            .map(|(_, f)| self.d.path_of(*f).to_string())?;
        if params_of(&target)? != names || params_of(&f)? != names {
            return None;
        }
        let (_, m) = i.assoc_tys.iter().find(|(n, _)| n == "M")?;
        let ty = self.model_type(self.d.node, *m).ok()?;
        Some((target, OwnModel { ty, r#fn: f }))
    }

    /// A declaration's name in Core: its path, or the name of Core's own
    /// declaration a std language item binds it to.
    fn path(&self, p: t::PathId) -> String {
        self.core_name(self.d.path_of(p))
    }

    /// [`Self::path`] of a declaration by its path.
    fn core_name(&self, path: &str) -> String {
        match self.env.bound.get(path) {
            Some(core) => core.clone(),
            None => path.to_string(),
        }
    }

    /// `a` stands for a logical type, its own model: a type parameter of
    /// the logic fn being elaborated, or of a struct or enum, whose logical
    /// type or model inductive takes it as a parameter. Any other is a
    /// run-time type parameter, of a fn, trait or implementation, whose
    /// model Core gives a variable of its own (`core.check.trait`).
    fn logic_generic(&self, a: &str) -> bool {
        match &self.d.kind {
            // a struct's own model function is a definition over its type
            // parameters' three variables (`types.logical.model.replace`)
            t::DeclKind::LogicFn(_)
                if self.env.own_model_fns.contains(self.d.path_of(self.d.path)) =>
            {
                false
            }
            // a trait member's first parameters are the trait's
            t::DeclKind::LogicFn(f) => {
                let own = match self.env.members.get(self.d.path_of(self.d.path)) {
                    Some(m) => m.trait_arity,
                    None => 0,
                };
                f.type_params.iter().skip(own).any(|q| q.name == a)
            }
            t::DeclKind::Struct(_) | t::DeclKind::Enum(_) => true,
            t::DeclKind::Perm(p) => p
                .type_params
                .iter()
                .any(|q| q.name == a && !q.bounds.is_empty()),
            // a permission step is a logic fn: its type parameters are
            // logical types (`logic.fn.kinds`)
            t::DeclKind::Fn(f) if f.attrs.erased => f.type_params.iter().any(|q| q.name == a),
            _ => false,
        }
    }

    /// The variable for the model type of the type parameter `a`.
    fn model_var(&self, a: &str) -> String {
        if self.logic_generic(a) {
            a.to_string()
        } else {
            c::kernel::model_name(a)
        }
    }

    /// The variable for the model type of `a`'s associated type `N` of
    /// the bound `a: I`.
    fn assoc_var(&self, a: &str, i: &str, n: &str) -> String {
        let x = c::kernel::assoc_name(a, i, n);
        if self.logic_generic(a) {
            x
        } else {
            c::kernel::model_name(&x)
        }
    }

    /// An index term of a type: a logical parameter of the declaration
    /// (`types.logical.opaque`), by its Core name.
    fn index_tm(&self, node: t::NodeId, id: t::TermId) -> R<c::TmTree> {
        let t::ExprKind::Local(l) = self.d.term(id).kind else {
            return unsupported(node, "an index term that is not a parameter");
        };
        let name = match &self.d.kind {
            t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f) => local_name(f, l.0 as usize),
            t::DeclKind::Struct(s) => s.locals[l.0 as usize].name.clone(),
            t::DeclKind::Impl(i) => i.locals[l.0 as usize].name.clone(),
            t::DeclKind::Trait(tr) => tr.locals[l.0 as usize].name.clone(),
            _ => return unsupported(node, "an index term outside a parameter's scope"),
        };
        Ok(c::TmTree::Var { x: name })
    }

    fn index_tms(&self, node: t::NodeId, ids: &[t::TermId]) -> R<Vec<c::TmTree>> {
        ids.iter().map(|i| self.index_tm(node, *i)).collect()
    }

    /// [`Self::index_tms`], interned.
    fn index_ids(&self, st: &mut Store, node: t::NodeId, ids: &[t::TermId]) -> R<Vec<c::Tm>> {
        Ok(self
            .index_tms(node, ids)?
            .iter()
            .map(|t| c::tree::id(st, t))
            .collect())
    }

    fn tys(&self, st: &mut Store, node: t::NodeId, ids: &[t::TyId]) -> R<Vec<c::Ty>> {
        ids.iter().map(|i| self.ty(st, node, *i)).collect()
    }

    fn ty(&self, st: &mut Store, node: t::NodeId, id: t::TyId) -> R<c::Ty> {
        Ok(match self.d.ty(id) {
            t::Ty::Int(i) => {
                let (width, signed) = self.int(*i);
                let size = matches!(i, t::IntTy::Isize | t::IntTy::Usize);
                c::Ty::Int {
                    width,
                    signed,
                    size,
                }
            }
            t::Ty::Bool => c::Ty::Bool,
            t::Ty::Char => c::Ty::Char,
            t::Ty::Float { width } => c::Ty::Float { width: *width },
            t::Ty::Str => c::Ty::Str,
            t::Ty::Never => c::Ty::Never,
            t::Ty::Tuple(es) => c::Ty::Tuple {
                elems: self.tys(st, node, es)?,
            },
            t::Ty::ConstLen(len) => c::Ty::ConstLen {
                len: Self::length(len),
            },
            t::Ty::Array { elem, len } => c::Ty::Array {
                elem: Box::new(self.ty(st, node, *elem)?),
                len: Self::length(len),
            },
            t::Ty::Slice(e) => c::Ty::Slice {
                elem: Box::new(self.ty(st, node, *e)?),
            },
            t::Ty::Ptr(e) => c::Ty::Ptr {
                target: Box::new(self.ty(st, node, *e)?),
            },
            // A deed's Core type comes from the binding that introduced it:
            // a rule's `gives`, a `needs` or `gives` entry, an annotated
            // `let`. One the typed tree inferred has no index terms, and
            // lowering it would guess them.
            t::Ty::Adt { path, indices, .. }
                if self
                    .env
                    .bound
                    .get(self.d.path_of(*path))
                    .is_some_and(|c| c == "Deed") =>
            {
                if indices.is_empty() {
                    return bug(
                        node,
                        "a permission's type was lowered from where it was inferred",
                    );
                }
                return unsupported(node, "a permission type");
            }
            t::Ty::Adt { path, .. }
                if self.env.logical_adts.contains_key(self.d.path_of(*path)) =>
            {
                c::Ty::Logical {
                    ty: c::LogicalTy::Ty {
                        r#type: c::tree::id(st, &self.logical_type(node, id)?),
                    },
                }
            }
            t::Ty::Adt {
                path,
                args,
                indices,
            } => {
                if self.env.perms.contains(self.d.path_of(*path)) {
                    return unsupported(node, "a permission type");
                }
                // a root permission is the root Core declares (`perm.root`)
                if let Some(r) = self.root_of(id) {
                    return Ok(c::Ty::Logical {
                        ty: c::LogicalTy::Root { r },
                    });
                }
                c::Ty::Named {
                    name: self.path(*path),
                    args: self.tys(st, node, args)?,
                    indices: self.index_ids(st, node, indices)?,
                }
            }
            t::Ty::Param(x) => c::Ty::Param { name: x.clone() },
            // `ModelOf<X>` in a run-time position (a logical field): the
            // model type of `X`, a type parameter's being its variable
            // `a::model` (`types.logical.model`)
            t::Ty::Assoc { r#trait, args, .. }
                if self.path(*r#trait) == MODEL && args.len() == 1 =>
            {
                let r#type = match (self.d.ty(args[0]), &self.d.kind) {
                    (t::Ty::Param(a), t::DeclKind::Struct(s)) if !s.logical => c::TmTree::Var {
                        x: c::kernel::model_name(a),
                    },
                    _ => self.model_type(node, args[0])?,
                };
                c::Ty::Logical {
                    ty: c::LogicalTy::Ty {
                        r#type: c::tree::id(st, &r#type),
                    },
                }
            }
            t::Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } if indices.is_empty() => c::Ty::Assoc {
                r#trait: self.path(*r#trait),
                name: name.clone(),
                args: self.tys(st, node, args)?,
                indices: vec![],
            },
            t::Ty::Assoc { .. } => {
                return unsupported(node, "an associated type with index terms");
            }
            t::Ty::FnPtr { modes, params, ret } => c::Ty::FnPtr {
                modes: modes.iter().map(|m| mode(*m)).collect(),
                params: self.tys(st, node, params)?,
                ret: Box::new(self.ty(st, node, *ret)?),
            },
            t::Ty::Closure(_) => return unsupported(node, "a closure"),
            t::Ty::Infer => return unsupported(node, "a type its arguments do not determine"),
            // A logical value in a run-time position (a field, a
            // parameter): its logical type (`core.syntax.types`).
            t::Ty::Nat | t::Ty::IntLogic | t::Ty::Prop | t::Ty::Arrow { .. } => c::Ty::Logical {
                ty: c::LogicalTy::Ty {
                    r#type: c::tree::id(st, &self.logical_type(node, id)?),
                },
            },
            t::Ty::Proof(_) => return unsupported(node, "a proof in this position"),
            // a snapshot in a run-time position: a logical value of the
            // snapshot type (`types.logical.snapshot`)
            t::Ty::Snap(u) => c::Ty::Logical {
                ty: c::LogicalTy::Ty {
                    r#type: c::tree::id(st, &self.snapshot_type(node, *u)?),
                },
            },
        })
    }

    fn int(&self, i: t::IntTy) -> (u32, bool) {
        use t::IntTy::*;
        match i {
            I8 => (8, true),
            I16 => (16, true),
            I32 => (32, true),
            I64 => (64, true),
            I128 => (128, true),
            Isize => (self.env.pointer_width, true),
            U8 => (8, false),
            U16 => (16, false),
            U32 => (32, false),
            U64 => (64, false),
            U128 => (128, false),
            Usize => (self.env.pointer_width, false),
        }
    }

    /// A bound with its indices and the associated types it fixes
    /// (`core.ty.assoc`).
    fn bound(&self, st: &mut Store, node: t::NodeId, b: &t::TraitRef) -> R<c::Bound> {
        Ok(c::Bound {
            r#trait: self.path(b.r#trait),
            args: self.tys(st, node, &b.args)?,
            indices: self.index_ids(st, node, &b.indices)?,
            bindings: b
                .bindings
                .iter()
                .map(|(n, u)| Ok((n.clone(), self.ty(st, node, *u)?)))
                .collect::<R<_>>()?,
        })
    }

    fn length(len: &t::LenKey) -> c::Len {
        match len {
            t::LenKey::Lit(n) => c::Len::Lit { n: *n },
            t::LenKey::Param(x) => c::Len::Param { name: x.clone() },
        }
    }

    fn ty_params(&self, st: &mut Store, node: t::NodeId, ps: &[t::TyParam]) -> R<Vec<c::TyParam>> {
        ps.iter()
            .map(|p| {
                let bounds = p
                    .bounds
                    .iter()
                    .filter(|b| self.path(b.r#trait) != MODEL)
                    .map(|b| self.bound(st, node, b))
                    .collect::<R<Vec<_>>>()?;
                Ok(c::TyParam {
                    length_param: p.length_param,
                    name: p.name.clone(),
                    bounds,
                    maybe_linear: p.maybe_linear,
                    copy: p.copy,
                })
            })
            .collect()
    }

    /// A permission step (`fn.erase`) as Core states its trusted rules:
    /// each type parameter's model and its bounds' witnesses, then the
    /// logical generics and the logical parameters, each a generic;
    /// proofs and permissions taken are `needs`, the result's parts are
    /// `gives`, and it returns nothing. Omit unused inferred generics
    /// while keeping the arguments supplied directly by the caller.
    fn step_sig(&self, st: &mut Store, f: &t::FnDecl, names: &[String]) -> R<c::FnSig> {
        // The environment collects step signatures before the agreement
        // laws are known. Enforce the law when admitting each declaration.
        self.check_record_contract(f)?;
        Ok(self.step(st, f, names, String::new())?.sig)
    }

    /// [`Self::step_sig`] with where a call finds each generic argument
    /// and each parameter's place in it, as `callee` names the step.
    pub(super) fn step(
        &self,
        st: &mut Store,
        f: &t::FnDecl,
        names: &[String],
        callee: String,
    ) -> R<steps::PermStep> {
        use steps::Gen;
        let node = self.d.node;
        // each type parameter's model, then each bound's witness, as a
        // call's `generic_args` gives them
        let mut generic = vec![];
        let mut from = vec![];
        for q in &f.type_params {
            generic.push((
                self.model_var(&q.name),
                logic::Entry::Ty(c::TmTree::Sort { u: 1 }),
            ));
            from.push(Gen::Type(from.len()));
        }
        for q in &f.type_params {
            for b in &q.bounds {
                let tr = self.d.path_of(b.r#trait);
                let Some(iface) = self.env.interfaces.get(tr) else {
                    continue;
                };
                if !b.args.is_empty() || !iface.assocs.is_empty() {
                    return unsupported(node, "a permission step with a bound of arguments");
                }
                generic.push((
                    c::kernel::dict_name(&q.name, &self.core_name(tr)),
                    logic::Entry::Ty(c::tree::apps(
                        c::tree::c(&iface.name, &[]),
                        [c::TmTree::Var {
                            x: self.model_var(&q.name),
                        }],
                    )),
                ));
                from.push(Gen::Type(from.len()));
            }
        }
        // Erased permission steps are Core rules. They have no
        // run-time type binders, so pass the extra payload arguments
        // explicitly. The named-variable pass drops unused arguments.
        for (i, q) in f.type_params.iter().enumerate() {
            for (suffix, source) in [
                ("identity", Gen::Identity(i)),
                ("snapshot", Gen::Snapshot(i)),
            ] {
                generic.push((
                    format!("{}::{suffix}", q.name),
                    logic::Entry::Ty(c::TmTree::Sort { u: 1 }),
                ));
                from.push(source);
            }
        }
        let (proofs, values) = proof_params(self.d, f);
        // a step's parameters are logical values (and permissions, which
        // no term names), each a generic or a `needs` entry
        let mut logical = contract_locals(self.d, f);
        logical.extend(values.iter().map(|p| p.local));
        let modeled: Vec<t::LocalId> = vec![];
        for (k, (x, default)) in f.generic.iter().enumerate() {
            if default.is_some() {
                return unsupported(node, "a default for a generic logical parameter");
            }
            let l = &f.locals[x.0 as usize];
            generic.push((
                names[x.0 as usize].clone(),
                logic::Entry::Ty(self.logical_type(l.node, l.ty)?),
            ));
            from.push(Gen::Logical(k));
        }
        struct Need {
            name: String,
            mode: c::Mode,
            ty: logic::Entry,
            perm: bool,
        }
        let mut needs: Vec<Need> = vec![];
        let mut slots: BTreeMap<t::LocalId, steps::Slot> = BTreeMap::new();
        for p in &values {
            let mut s = logic::Scope::new(&logical, &modeled, names);
            // a step's value over a type parameter is a logical value at
            // its model, as any other value of the step is
            let (ty, perm) = match self.entry_type(node, p.ty, &mut s)? {
                (logic::Entry::Held(m), _) => (logic::Entry::Ty(m), false),
                e => e,
            };
            if perm {
                slots.insert(p.local, steps::Slot::Need(needs.len()));
                needs.push(Need {
                    name: names[p.local.0 as usize].clone(),
                    mode: mode(p.mode),
                    ty,
                    perm,
                });
            } else if p.mode != t::Mode::Val {
                return unsupported(
                    node,
                    "a permission step taking a logical value by reference",
                );
            } else {
                let x = names[p.local.0 as usize].clone();
                slots.insert(p.local, steps::Slot::Generic(Some(x.clone())));
                generic.push((x, ty));
                from.push(Gen::Param);
            }
        }
        for p in &proofs {
            let mut s = logic::Scope::new(&logical, &modeled, names);
            let (ty, perm) = self.entry_type(node, p.ty, &mut s)?;
            slots.insert(p.local, steps::Slot::Need(needs.len()));
            needs.push(Need {
                name: names[p.local.0 as usize].clone(),
                mode: mode(p.mode),
                ty,
                perm,
            });
        }
        // Explicit permission arguments occupy their ordinary slots
        // before the contract, just as for runtime calls.
        for q in &f.needs {
            if !self.record_ty(q.ty) || q.after.is_some() {
                return unsupported(node, "this kind of entry in a permission step");
            }
            let mut s = logic::Scope::new(&logical, &modeled, names);
            let (ty, perm) = self.entry_type(node, q.ty, &mut s)?;
            needs.push(Need {
                name: names[q.local.0 as usize].clone(),
                mode: mode(q.mode),
                ty,
                perm,
            });
        }
        let parts: Vec<t::LocalId> = match f.result {
            Some(l) => vec![l],
            None if f.result_parts.is_empty() => vec![],
            None => f.result_parts.clone(),
        };
        let mut gives = vec![];
        let mut in_scope = logical.clone();
        for l in &parts {
            let mut s = logic::Scope::new(&in_scope, &modeled, names);
            let ty = self.entry_type(node, f.locals[l.0 as usize].ty, &mut s)?.0;
            gives.push((names[l.0 as usize].clone(), ty));
            in_scope.push(*l);
        }
        if parts.is_empty() && !matches!(self.d.ty(f.ret), t::Ty::Tuple(ts) if ts.is_empty()) {
            let mut s = logic::Scope::new(&logical, &modeled, names);
            let ty = self.entry_type(node, f.ret, &mut s)?.0;
            gives.push(("result".into(), ty));
        }
        // Core receives all erased results in one list. Keep the
        // boundary so a caller binds only the written result pattern.
        let results = gives.len();
        for q in &f.gives {
            if !self.record_ty(q.ty) {
                return unsupported(node, "this kind of output in a permission step");
            }
            let mut scope = logic::Scope::new(&in_scope, &modeled, names);
            let ty = self.entry_type(node, q.ty, &mut scope)?.0;
            gives.push((names[q.local.0 as usize].clone(), ty));
            in_scope.push(q.local);
        }
        // A call can only infer a generic mentioned in the signature.
        let named = |x: &str| {
            let tm = |t: &c::TmTree| t.any_var(&|y| y == x);
            let lt = |t: &logic::Entry| match t {
                logic::Entry::Ty(t) => tm(t),
                logic::Entry::Perm { indices, .. } => indices.iter().any(tm),
                _ => true,
            };
            generic.iter().any(|(y, t)| y != x && lt(t))
                || needs.iter().any(|n| lt(&n.ty))
                || gives.iter().any(|(_, t)| lt(t))
        };
        // A written logical parameter is supplied at every call. The
        // body can put it in record state without mentioning it in
        // the result type. Bound prelude rules have no body.
        let keep: Vec<bool> = generic
            .iter()
            .zip(&from)
            .map(|((x, _), source)| (f.body.is_some() && matches!(source, Gen::Param)) || named(x))
            .collect();
        let kept: Vec<(String, c::LogicalTy)> = generic
            .iter()
            .zip(&keep)
            .filter(|(_, k)| **k)
            .map(|((x, t), _)| (x.clone(), t.core(st)))
            .collect();
        let needs = needs
            .into_iter()
            .map(|n: Need| c::NeedsParam {
                name: n.name,
                mode: n.mode,
                ty: n.ty.core(st),
                perm: n.perm,
                after: None,
            })
            .collect();
        let gives = gives.into_iter().map(|(x, t)| (x, t.core(st))).collect();
        let from: Vec<Gen> = from
            .into_iter()
            .zip(&keep)
            .filter(|(_, k)| **k)
            .map(|(g, _)| g)
            .collect();
        let params = f
            .params
            .iter()
            .map(|p| match slots.get(&p.local) {
                Some(steps::Slot::Generic(Some(x))) if kept.iter().any(|(y, _)| y == x) => {
                    steps::Slot::Generic(Some(x.clone()))
                }
                Some(steps::Slot::Need(i)) => steps::Slot::Need(*i),
                _ => steps::Slot::Generic(None),
            })
            .collect();
        Ok(steps::PermStep {
            results,
            callee,
            from,
            params,
            sig: c::FnSig {
                type_params: vec![],
                generic: kept,
                params: vec![],
                needs,
                ret: c::FnResult::Owned {
                    ty: c::Ty::Tuple { elems: vec![] },
                },
                result: "result".into(),
                gives,
                results: 0,
                scope_enter: false,
                scope_exit: false,
                c_abi: false,
                drop_def: false,
                erased: true,
                intrinsic: None,
                closed: vec![],
                held: vec![],
            },
        })
    }

    fn record_ty(&self, ty: t::TyId) -> bool {
        matches!(self.d.ty(ty), t::Ty::Adt {path,..} if self.env.record_indices.contains_key(self.d.path_of(*path)))
    }

    /// Explicit record arguments are erased and checked in the permission
    /// context, in source order with the proof parameters.
    fn runtime_params<'f>(&self, f: &'f t::FnDecl) -> (Vec<&'f t::Param>, Vec<&'f t::Param>) {
        f.params
            .iter()
            .partition(|p| matches!(self.d.ty(p.ty), t::Ty::Proof(_)) || self.record_ty(p.ty))
    }

    fn runtime_contract(&self, f: &t::FnDecl) -> Vec<t::LocalId> {
        let mut logical = contract_locals(self.d, f);
        logical.extend(
            f.params
                .iter()
                .filter(|p| self.record_ty(p.ty))
                .map(|p| p.local),
        );
        logical
    }

    fn sig(
        &self,
        st: &mut Store,
        f: &t::FnDecl,
        names: &[String],
    ) -> R<(c::FnSig, Vec<holes::Hole>)> {
        let node = self.d.node;
        if f.attrs.erased {
            return Ok((self.step_sig(st, f, names)?, vec![]));
        }
        // A trusted std fn with no body stays a Core fn with no body, as it
        // was before the typed tree said which are trusted; those bound to
        // Core's own rules never reach here.
        // A function of `std` that is a primitive of the core carries its
        // language item and has no body (`core.check.intrinsic`).
        let intrinsic = match &f.attrs.lang {
            // `abort` is Core's statement, not a primitive operation
            None => None,
            Some(item) if item == ABORT || item == UNREACHABLE => None,
            // These language items identify ordinary definitions for call
            // selection. Their bodies and contracts are checked as usual.
            Some(item)
                if f.body.is_some()
                    && matches!(
                        item.as_str(),
                        "partial.open"
                            | "partial.finish"
                            | "partial.identity"
                            | "partial.get"
                            | "partial.get_mut"
                    ) =>
            {
                None
            }
            Some(item)
                if f.attrs.trusted
                    && f.body.is_none()
                    && matches!(
                        item.as_str(),
                        "mem.storage_ref"
                            | "mem.storage_mut"
                            | "mem.storage_slice"
                            | "mem.storage_slice_mut"
                    ) =>
            {
                None
            }
            Some(item) => match intrinsic_of_lang_item(item) {
                Some((i, ty))
                    if f.body.is_none()
                        && matches!(
                            self.d.ty(f.params.first().map_or(f.ret, |p| p.ty)),
                            t::Ty::Int(x) if *x == ty
                        ) =>
                {
                    Some(i)
                }
                Some(_) => {
                    return unsupported(
                        node,
                        "a primitive operation with a body or of another type",
                    );
                }
                None => return unsupported(node, "a language item this stage does not bind"),
            },
        };
        // A proof parameter is a `needs` entry of Core's signature, before
        // the declared ones: proofs are erased (`types.proof`).
        let (proofs, runtime) = self.runtime_params(f);
        self.check_record_contract(f)?;
        let params = runtime
            .iter()
            .map(|p| {
                Ok((
                    names[p.local.0 as usize].clone(),
                    (mode(p.mode), self.ty(st, node, p.ty)?),
                ))
            })
            .collect::<R<Vec<_>>>()?;
        let logical = self.runtime_contract(f);
        let mut modeled: Vec<t::LocalId> = runtime.iter().map(|p| p.local).collect();
        let result = match f.result {
            Some(l) => {
                modeled.push(l);
                names[l.0 as usize].clone()
            }
            None => "result".into(),
        };
        let mut generic = vec![];
        for (x, default) in &f.generic {
            if default.is_some() {
                return unsupported(node, "a default for a generic logical parameter");
            }
            let l = &f.locals[x.0 as usize];
            generic.push((
                names[x.0 as usize].clone(),
                c::LogicalTy::Ty {
                    r#type: c::tree::id(st, &self.logical_type(l.node, l.ty)?),
                },
            ));
        }
        // Each entry may mention the parameters; `gives` also the result.
        let params_only = &modeled[..runtime.len()];
        let mut needs = vec![];
        let mut held = vec![];
        let mut sig_holes = vec![];
        for p in &proofs {
            let mut s = logic::Scope::new(&logical, params_only, names);
            s.holes = Some(mem::take(&mut sig_holes));
            let (ty, perm) = self.entry_type(node, p.ty, &mut s)?;
            let ty = ty.core(st);
            sig_holes = s.holes.take().unwrap_or_default();
            needs.push(c::NeedsParam {
                name: names[p.local.0 as usize].clone(),
                mode: mode(p.mode),
                ty,
                perm,
                after: None,
            });
        }
        for q in &f.needs {
            if q.after.is_some() {
                return unsupported(node, "a permission given back at another type");
            }
            let mut s = logic::Scope::new(&logical, params_only, names);
            s.holes = Some(mem::take(&mut sig_holes));
            let (ty, perm) = self.entry_type(node, q.ty, &mut s)?;
            if matches!(ty, logic::Entry::Held(_)) {
                held.push((names[q.local.0 as usize].clone(), self.ty(st, node, q.ty)?));
            }
            let ty = ty.core(st);
            sig_holes = s.holes.take().unwrap_or_default();
            needs.push(c::NeedsParam {
                name: names[q.local.0 as usize].clone(),
                mode: mode(q.mode),
                ty,
                perm,
                after: None,
            });
        }
        // the logical results come first: the result's type and the later
        // entries name them (`core.check.call`)
        let mut gives = vec![];
        for &x in &f.logical_results {
            let l = &f.locals[x.0 as usize];
            gives.push((
                names[x.0 as usize].clone(),
                c::LogicalTy::Ty {
                    r#type: c::tree::id(st, &self.logical_type(l.node, l.ty)?),
                },
            ));
        }
        for g in &f.gives {
            let mut s = logic::Scope::new(&logical, &modeled, names);
            s.parts = f
                .result_parts
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    (
                        *p,
                        c::TmTree::Field {
                            t: Box::new(c::TmTree::Var { x: result.clone() }),
                            f: i.to_string(),
                        },
                    )
                })
                .collect();
            s.holes = Some(mem::take(&mut sig_holes));
            let ty = self.entry_type(node, g.ty, &mut s)?.0.core(st);
            sig_holes = s.holes.take().unwrap_or_default();
            gives.push((names[g.local.0 as usize].clone(), ty));
        }
        let sig = c::FnSig {
            type_params: self.ty_params(st, node, &f.type_params)?,
            generic,
            params,
            needs,
            // an accessor yields its result place in the result's mode
            // (`core.check.accessor-def`)
            ret: match f.ret_mode {
                t::Mode::Val => c::FnResult::Owned {
                    ty: self.ty(st, node, f.ret)?,
                },
                _ if !f.ret_places.is_empty() => {
                    let t::Ty::Tuple(parts) = self.d.ty(f.ret).clone() else {
                        return unsupported(node, "a tuple of places of another type");
                    };
                    let mut components = vec![];
                    for (m, part) in f.ret_places.iter().zip(parts) {
                        components.push((*m == t::Mode::Mut, self.ty(st, node, part)?));
                    }
                    c::FnResult::Places { components }
                }
                m => c::FnResult::Places {
                    components: vec![(m == t::Mode::Mut, self.ty(st, node, f.ret)?)],
                },
            },
            result,
            gives,
            results: f.logical_results.len(),
            scope_enter: false,
            scope_exit: false,
            c_abi: f.attrs.c_abi,
            drop_def: false,
            erased: f.attrs.erased,
            intrinsic,
            closed: vec![],
            held,
        };
        Ok((sig, sig_holes))
    }
}

/// The body of a `std` function that is a primitive operation and states
/// its result in `gives`: `r := $op(params; needs); return r`, each `gives`
/// a hole. The function becomes an ordinary one; the primitive is named as
/// a bare operator's is (`$add.wrapping.u32.u32`).
fn intrinsic_body(
    st: &mut Store,
    node: t::NodeId,
    f: &t::FnDecl,
    sig: &mut c::FnSig,
) -> R<(c::Stmt, BTreeMap<String, c::FnSig>)> {
    let i = sig.intrinsic.take().expect("an intrinsic");
    let key = f
        .attrs
        .lang
        .as_deref()
        .and_then(|item| item.strip_prefix("intrinsic."))
        .and_then(|k| k.rsplit_once('.'))
        .map(|(k, _)| k)
        .expect("an intrinsic's language item");
    let ins: Vec<c::Ty> = sig.params.iter().map(|p| p.1.1.clone()).collect();
    let c::FnResult::Owned { ty: ret } = &sig.ret else {
        return unsupported(node, "a primitive operation that returns a place");
    };
    let Some((g, prim)) = intrinsic_sig(st, key, i, &ins, ret) else {
        return unsupported(node, "a primitive operation of this signature");
    };
    if prim.needs.len() != sig.needs.len() {
        return unsupported(
            node,
            "a primitive operation whose `needs` differ from its own",
        );
    }
    let r = "$r".to_string();
    let local = |x: &str| c::Place::Loc { x: x.to_string() };
    let call = c::RVal::Call {
        f: c::Target {
            callee: c::Callee::Fn { g: g.clone() },
            types: vec![],
            indices: vec![],
        },
        args: sig
            .params
            .iter()
            .map(|p| c::Arg::Val {
                o: c::Operand::Copy { p: local(&p.0) },
            })
            .collect(),
        largs: sig
            .needs
            .iter()
            .map(|q| c::LArg::Term {
                t: c::tree::id(st, &c::TmTree::Var { x: q.name.clone() }),
            })
            .collect(),
        binds: vec![],
        apart: vec![],
    };
    let gives = (0..sig.gives.len() as u32)
        .map(|id| c::LArg::Term {
            t: c::tree::id(st, &c::TmTree::Hole { id }),
        })
        .collect();
    let body = c::Stmt::Var {
        x: r.clone(),
        ty: ret.clone(),
        rest: Box::new(c::Stmt::Assign {
            p: local(&r),
            r: call,
            // Integers and their pairs with a `bool` are `Copy`.
            rest: Box::new(c::Stmt::Ret {
                o: c::Operand::Copy { p: local(&r) },
                gives,
            }),
        }),
    };
    Ok((body, BTreeMap::from([(g, prim)])))
}

/// The primitive a language item `intrinsic.<op>.<mode>.<type>` names
/// (`mod.std.lang`, RFC 0018), with the integer type it is at; an
/// operation with no mode leaves `<mode>` out.
fn intrinsic_of_lang_item(item: &str) -> Option<(c::Intrinsic, t::IntTy)> {
    use c::{ArithOp as A, CmpOp as C, Intrinsic as I, OpMode as M};
    let parts: Vec<&str> = item.strip_prefix("intrinsic.")?.split('.').collect();
    let mode = |m: &str| match m {
        "proved" => Some(M::Proved),
        "wrapping" => Some(M::Wrapping),
        "overflowing" => Some(M::Overflowing),
        _ => None,
    };
    let (i, ty) = match parts.as_slice() {
        [op, m, ty] => {
            let mode = mode(m)?;
            let i = match *op {
                "neg" => I::Neg { mode },
                "convert" => I::Convert { mode },
                _ => I::Arith {
                    op: match *op {
                        "add" => A::Add,
                        "sub" => A::Sub,
                        "mul" => A::Mul,
                        "div" => A::Div,
                        "rem" => A::Rem,
                        "shl" => A::Shl,
                        "shr" => A::Shr,
                        "and" => A::And,
                        "or" => A::Or,
                        "xor" => A::Xor,
                        _ => return None,
                    },
                    mode,
                },
            };
            (i, *ty)
        }
        [op, ty] => (
            match *op {
                "not" => I::Not,
                "eq" => I::Cmp { op: C::Eq },
                "ne" => I::Cmp { op: C::Ne },
                "lt" => I::Cmp { op: C::Lt },
                "le" => I::Cmp { op: C::Le },
                "gt" => I::Cmp { op: C::Gt },
                "ge" => I::Cmp { op: C::Ge },
                _ => return None,
            },
            *ty,
        ),
        _ => return None,
    };
    use t::IntTy::*;
    let ty = match ty {
        "i8" => I8,
        "i16" => I16,
        "i32" => I32,
        "i64" => I64,
        "i128" => I128,
        "isize" => Isize,
        "u8" => U8,
        "u16" => U16,
        "u32" => U32,
        "u64" => U64,
        "u128" => U128,
        "usize" => Usize,
        _ => return None,
    };
    Some((i, ty))
}

/// The locals of a function's logic: its generic group and the names of
/// its `needs` and `gives` entries.
fn contract_locals(d: &t::TypedDecl, f: &t::FnDecl) -> Vec<t::LocalId> {
    f.generic
        .iter()
        .map(|g| g.0)
        .chain(proof_params(d, f).0.iter().map(|p| p.local))
        .chain(f.needs.iter().map(|q| q.local))
        .chain(f.logical_results.iter().copied())
        .chain(f.gives.iter().map(|g| g.local))
        .collect()
}

/// A function's parameters whose types are proofs, which Core takes as
/// `needs` entries, and its run-time ones.
fn proof_params<'f>(d: &t::TypedDecl, f: &'f t::FnDecl) -> (Vec<&'f t::Param>, Vec<&'f t::Param>) {
    f.params
        .iter()
        .partition(|p| matches!(d.ty(p.ty), t::Ty::Proof(_)))
}

fn mode(m: t::Mode) -> c::Mode {
    match m {
        t::Mode::Val => c::Mode::Val,
        t::Mode::Shr => c::Mode::Shr,
        t::Mode::Mut => c::Mode::Mut,
    }
}

// ---------------------------------------------------------------------------
// Bodies

/// The source node a Core statement comes from, and the origins of the
/// chains it holds, in the order of the core error path
/// (`chapter13::error::CoreError::path`): a `case`'s arms, a join point's
/// body then rest, a loop's body then exit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Origin {
    /// A proof inserted only to discharge an empty conditional payload.
    pub implicit_drop: bool,
    pub node: t::NodeId,
    pub children: Vec<Vec<Origin>>,
}

/// The origins of a body: one per statement of its chain.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Origins {
    pub chain: Vec<Origin>,
}

impl Origins {
    /// The node of the statement a core error's path names: `[n]` is the
    /// `n`th statement of the chain, `[n, i, ..]` the rest of the path in
    /// the `i`th chain statement `n` holds.
    pub fn node_at(&self, path: &[u32]) -> Option<t::NodeId> {
        self.origin_at(path).map(|o| o.node)
    }

    pub fn origin_at(&self, path: &[u32]) -> Option<&Origin> {
        let mut chain = &self.chain;
        let mut path = path;
        loop {
            let (n, rest) = path.split_first()?;
            let o = chain.get(*n as usize)?;
            let Some((i, more)) = rest.split_first() else {
                return Some(o);
            };
            if more.is_empty() {
                return Some(o);
            }
            chain = o.children.get(*i as usize)?;
            path = more;
        }
    }
}

/// A statement with the origins of its chain.
type Closed = (c::Stmt, Vec<Origin>);

/// A statement waiting for the rest of its block.
enum Frame {
    Var {
        x: String,
        ty: c::Ty,
    },
    Assign {
        p: c::Place,
        r: c::RVal,
    },
    End {
        x: String,
    },
    /// End the plain value in a place (`clear`, RFC 0032).
    Clear {
        p: c::Place,
    },
    /// Move the permission out of one field of an opened struct.
    Take {
        p: c::Place,
        k: String,
    },
    /// Transfer a live permission into an open field.
    Put {
        p: c::Place,
        k: String,
    },
    /// Open a struct or tuple place, so its fields move one by one.
    Unpack {
        p: c::Place,
    },
    Repack {
        p: c::Place,
        logical: Vec<(String, c::Tm)>,
    },
    /// Close an open struct whose fields are all whole (`core.check.pack`).
    Pack {
        p: c::Place,
    },
    /// Open a whole owned `!Discard` struct and consume its obligation
    /// (`core.check.destruct`): a by-value pattern takes it apart.
    Destruct {
        p: c::Place,
    },
    /// Fix the variant of a union place (`core.check.select`).
    Select {
        p: c::Place,
        v: String,
        proof: c::Tm,
    },
    /// Move a union whose variant is fixed into its payload's locals
    /// (`core.check.select`, by value).
    SelectVal {
        implicit_drop: bool,
        o: c::Operand,
        v: String,
        proof: c::Tm,
        h: String,
        binds: Vec<String>,
    },
    /// A fact: `let x: @P := t`.
    LetE {
        implicit_drop: bool,
        x: String,
        ty: c::LogicalTy,
        value: c::Tm,
    },
    /// A join point: the rest of the block is its body.
    Join {
        j: String,
        listed: Vec<(String, String)>,
        /// The proofs each jump passes.
        params: Vec<(String, c::LogicalTy)>,
        rest: Closed,
    },
    /// A lexical borrow of a path. The name is a Core local for the
    /// duration of the hold, so reborrows are rooted in that local.
    Hold {
        x: String,
        exclusive: bool,
        p: c::Place,
    },
    View {
        x: String,
        exclusive: bool,
        p: c::Place,
        ty: c::Ty,
        proof: c::Tm,
    },
    /// `hold x = f(args; ts) -> (ys)` (`core.check.accessor`): the place
    /// an accessor yields, held until `release x`.
    HoldCall {
        x: String,
        f: c::Target,
        args: Vec<c::Arg>,
        largs: Vec<c::LArg>,
        binds: Vec<String>,
    },
    /// `release x` (`core.check.release`).
    Release {
        x: String,
        binds: Vec<String>,
    },
    /// A loop: the rest of the block is its exit.
    Loop {
        l: String,
        listed: Vec<(String, String)>,
        exit_listed: Vec<(String, String)>,
        /// `[(z, @False)]` for a loop no `break` leaves, so the code after
        /// it ends with `absurd z` (`core.check.absurd`); otherwise empty.
        exit_params: Vec<(String, c::LogicalTy)>,
        /// What the loop carries round (`Carried`), and what it enters with.
        params: Vec<(String, c::LogicalTy)>,
        inits: Vec<c::LArg>,
        body: Closed,
    },
}

/// The language item that is the power on `Nat`, which Core states shifts
/// with (`Lang.pow`).
const POW: &str = "logic.pow";

/// The language item that ends the process abnormally (RFC 0018).
const ABORT: &str = "abort";
const UNREACHABLE: &str = "unreachable";

/// A form whose value comes from more than one arm.
fn arms(e: &t::Expr) -> bool {
    matches!(
        e.kind,
        t::ExprKind::Block(_)
            | t::ExprKind::If { .. }
            | t::ExprKind::IfLet { .. }
            | t::ExprKind::Match { .. }
    )
}

/// The `gives` of `sig` where a join can carry them: an owned result, and
/// propositions about it, the parameters and the `final` values of the
/// `&mut` parameters (not of a lent permission), with nothing left to
/// fill. Each name a return gives a value is paired with the local whose
/// content that value is: the result with its temporary (left empty
/// here), a `final x` with `x`.
fn result_gives(st: &Store, sig: &c::FnSig) -> Option<ResultGives> {
    let params = if sig.drop_def {
        sig.params.get(1..).unwrap_or(&[])
    } else {
        &sig.params[..]
    };
    let finals: Vec<(String, String)> = params
        .iter()
        .filter(|q| q.1.0 == c::Mode::Mut)
        .map(|q| (c::kernel::final_name(&q.0), q.0.clone()))
        .collect();
    let ok = matches!(sig.ret, c::FnResult::Owned { .. })
        && !sig.gives.is_empty()
        && sig.gives.iter().all(|(_, a)| {
            let c::LogicalTy::Ty { r#type } = a else {
                return false;
            };
            c::terms::holes(st, *r#type).is_empty()
                && !c::terms::any_var(st, *r#type, &|x| {
                    x.starts_with("final ") && !finals.iter().any(|(f, _)| f == x)
                })
        });
    let mut values = vec![(sig.result.clone(), String::new())];
    values.extend(finals);
    ok.then(|| ResultGives {
        values,
        gives: sig.gives.clone(),
    })
}

/// What a join that carries a function's `gives` needs ([`result_gives`]).
#[derive(Clone)]
struct ResultGives {
    /// The result's name, then each `final x` with `x`.
    values: Vec<(String, String)>,
    gives: Vec<(String, c::LogicalTy)>,
}

fn close(frames: Vec<(t::NodeId, Frame)>, tail: Closed) -> Closed {
    frames
        .into_iter()
        .rev()
        .fold(tail, |(rest, chain), (node, f)| {
            let rest = Box::new(rest);
            let implicit_drop = matches!(
                &f,
                Frame::LetE {
                    implicit_drop: true,
                    ..
                } | Frame::SelectVal {
                    implicit_drop: true,
                    ..
                }
            );
            let (stmt, children, chain) = match f {
                Frame::Var { x, ty } => (c::Stmt::Var { x, ty, rest }, vec![], chain),
                Frame::Assign { p, r } => (c::Stmt::Assign { p, r, rest }, vec![], chain),
                Frame::End { x } => (c::Stmt::EndE { x, rest }, vec![], chain),
                Frame::Clear { p } => (c::Stmt::Clear { p, rest }, vec![], chain),
                Frame::Take { p, k } => (c::Stmt::Take { p, k, rest }, vec![], chain),
                Frame::Put { p, k } => (c::Stmt::Put { p, k, rest }, vec![], chain),
                Frame::Unpack { p } => (c::Stmt::Unpack { p, rest }, vec![], chain),
                Frame::Select { p, v, proof } => {
                    (c::Stmt::Select { p, v, proof, rest }, vec![], chain)
                }
                Frame::SelectVal {
                    implicit_drop: _,
                    o,
                    v,
                    proof,
                    h,
                    binds,
                } => (
                    c::Stmt::SelectVal {
                        o,
                        v,
                        proof,
                        h,
                        binds,
                        rest,
                    },
                    vec![],
                    chain,
                ),
                Frame::Repack { p, logical } => {
                    (c::Stmt::Repack { p, logical, rest }, vec![], chain)
                }
                Frame::Pack { p } => (
                    c::Stmt::Pack {
                        p,
                        proofs: vec![],
                        rest,
                    },
                    vec![],
                    chain,
                ),
                Frame::Destruct { p } => (c::Stmt::Destruct { p, rest }, vec![], chain),
                Frame::Hold { x, exclusive, p } => (
                    c::Stmt::Hold {
                        x,
                        exclusive,
                        p,
                        apart: vec![],
                        rest,
                    },
                    vec![],
                    chain,
                ),
                Frame::View {
                    x,
                    exclusive,
                    p,
                    ty,
                    proof,
                } => (
                    c::Stmt::View {
                        x,
                        exclusive,
                        p,
                        ty,
                        proof,
                        apart: vec![],
                        rest,
                    },
                    vec![],
                    chain,
                ),
                Frame::HoldCall {
                    x,
                    f,
                    args,
                    largs,
                    binds,
                } => (
                    c::Stmt::HoldCall {
                        x,
                        f,
                        args,
                        largs,
                        binds,
                        apart: vec![],
                        rest,
                    },
                    vec![],
                    chain,
                ),
                Frame::Release { x, binds } => (c::Stmt::Release { x, binds, rest }, vec![], chain),
                Frame::LetE { x, ty, value, .. } => {
                    (c::Stmt::LetE { x, ty, value, rest }, vec![], chain)
                }
                Frame::Join {
                    j,
                    listed,
                    params,
                    rest: (r, rchain),
                } => (
                    c::Stmt::Join {
                        j,
                        listed,
                        params,
                        body: rest,
                        rest: Box::new(r),
                    },
                    vec![chain, rchain],
                    vec![],
                ),
                Frame::Loop {
                    l,
                    listed,
                    exit_listed,
                    exit_params,
                    params,
                    inits,
                    body: (b, bchain),
                } => (
                    c::Stmt::Loop {
                        l,
                        listed,
                        params,
                        inits,
                        exit_listed,
                        exit_params,
                        body: Box::new(b),
                        rest,
                    },
                    vec![bchain, chain],
                    vec![],
                ),
            };
            let mut out = vec![Origin {
                node,
                implicit_drop,
                children,
            }];
            out.extend(chain);
            (stmt, out)
        })
}

/// What elaboration knows of the locals at a point: those in scope, in
/// declaration order, those whole there, and those open
/// (`values.open.move`). A local in neither is moved-out or unavailable.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Flow {
    /// A permission reaching every predecessor at the same name
    /// and type remains available to implicit lookup.
    records: Vec<contracts::Live>,
    /// Immutable bindings declared without a value. True means assigned
    /// on at least one incoming path, even if moved out since then.
    once: BTreeMap<String, bool>,
    scope: Vec<String>,
    whole: BTreeSet<String>,
    open: BTreeMap<String, Opened>,
}

/// The fields of an open place that are not whole; the others are.
type Opened = BTreeMap<String, Part>;

/// A field of an open place that is not whole.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Part {
    Moved,
    Open(Opened),
}

/// The statements of one path through a body, from its start or from an
/// arm's.
struct Seg {
    frames: Vec<(t::NodeId, Frame)>,
    flow: Flow,
    /// The locals of an enclosing scope it writes.
    written: BTreeSet<String>,
    /// The statement that ended the path, after which nothing runs.
    tail: Option<Closed>,
}

impl Seg {
    fn new(flow: Flow) -> Seg {
        Seg {
            frames: vec![],
            flow,
            written: BTreeSet::new(),
            tail: None,
        }
    }
}

/// Where a value goes.
#[derive(Clone)]
enum Dest {
    Discard,
    /// The place an accessor yields: its body's result
    /// (`core.check.accessor-def`).
    Yield,
    /// A place, and the node of the form that writes it (a `let`, an
    /// assignment, or the value a temporary holds).
    Place(c::Place, t::NodeId),
}

/// A loop being elaborated, and the flows that arrive at its head and
/// its exit.
struct LoopCx {
    label: Option<String>,
    l: String,
    dest: Dest,
    depth: usize,
    /// The block depth the loop is at: an alias held inside its body is
    /// released at each jump out of an iteration.
    level: usize,
    conts: Vec<Flow>,
    breaks: Vec<Flow>,
    /// The propositions of the loop's `gives`, each exit's to prove
    /// (`ops.loop.gives`), lowered at each exit so that each reads the
    /// current values there.
    gives: Vec<t::TermId>,
    /// What each `continue` passes as the loop's carried terms
    /// (`Carried`): the pass's `within` proof, once the pass has made
    /// it.
    carry: Vec<String>,
    /// The kept bindings the loop carries: a parameter of its head and of
    /// its exit for each, proving the binding's template there
    /// (`logic.kept.loop`).
    kept: Vec<t::LocalId>,
    /// The kept bindings declared outside the loop that its body assigns.
    kept_written: BTreeSet<t::LocalId>,
}

/// A `for` loop's parts (`t::ExprKind::For`).
struct ForLoop<'e> {
    label: &'e Option<String>,
    head: &'e t::Expr,
    iter: Option<t::LocalId>,
    item: t::LocalId,
    next: &'e t::Expr,
    step: &'e t::Link,
    gives: &'e [t::LoopGive],
    body: &'e t::Block,
    els: Option<&'e t::Block>,
    else_entries: &'e [t::Entry],
    within: Option<&'e t::ForWithin>,
}

/// What each pass of a `for` loop needs to make its `within` proof: the
/// iterator's local, the `let` naming the loop's origin it₁, `within`,
/// `within_step`, the name of the iterator's value at the head, the
/// carried proof's name and the user's name for the step.
struct PassFacts {
    it: String,
    origin: String,
    within: c::TmTree,
    step: c::TmTree,
    head: String,
    param: String,
    st: Option<t::LocalId>,
}

/// What a `for` loop carries from one pass to the next
/// (`gen.std.iter.within`): a proof `param` of `within(origin, it)`,
/// `origin` the `let` naming it₁ before the loop and `it` the model of the
/// local `local`'s value at the head, which the head names `head`. The
/// loop enters with `init`; each `continue` passes its pass's proof
/// (`LoopCx::carry`).
struct Carried {
    origin: String,
    param: String,
    within: c::TmTree,
    local: String,
    head: String,
    node: t::NodeId,
    ty: t::TyId,
    init: c::TmTree,
}

/// How an arm ends when its code does not.
enum Exit {
    Jump(String),
    Continue(usize),
}

// A checked generated conversion consumes the entire input. A literal
// projection can name the corresponding owned field after destruction.
// Core verifies the decomposition, bounds, ownership and each move.
fn consumed_array_path(p: c::Place) -> c::Place {
    match p {
        c::Place::Elem { p, index, proof } => {
            if let c::Operand::Const {
                c: c::Const::Int { value, .. },
            } = index.as_ref()
                && let Some(i) = value.to_u128()
            {
                return c::Place::Field {
                    p: Box::new(consumed_array_path(*p)),
                    f: i.to_string(),
                };
            }
            c::Place::Elem { p, index, proof }
        }
        c::Place::Field { p, f } => c::Place::Field {
            p: Box::new(consumed_array_path(*p)),
            f,
        },
        _ => p,
    }
}

struct Body<'a> {
    partial_expansion: bool,
    st: &'a mut Store,
    tys: Types<'a>,
    /// The node of the source form being elaborated.
    at: t::NodeId,
    locals: &'a [t::LocalDecl],
    names: Vec<String>,
    fresh: u32,
    seg: Seg,
    loops: Vec<LoopCx>,
    /// The type of each owned local: by-value parameters, declared locals
    /// and temporaries. A parameter held by `&` or `&mut` is not dropped.
    owned: BTreeMap<String, c::Ty>,
    /// The function's type parameters, as Core declares them.
    scope: Vec<c::TyParam>,
    /// For a join point, the locals that some paths to it move and others
    /// do not: each path that reaches it with one whole drops it there
    /// (`values.open.join`, owner decision 2026-12-09).
    doomed: BTreeMap<String, Vec<String>>,
    /// The depth each match being lowered ends to: an arm reached on one
    /// path ends the binders of the arms reached on more than one too.
    match_depths: Vec<usize>,
    /// The primitive operations called, by name.
    prims: BTreeMap<String, c::FnSig>,
    /// The locals of the function's logic (`contract_locals`), then the
    /// proofs its body names.
    contract: Vec<t::LocalId>,
    /// Each proof binding of the body, with the number of loops it is
    /// declared in: one assigned in a loop it is declared outside of is
    /// carried by that loop (`logic.kept.loop`).
    kept: BTreeMap<t::LocalId, usize>,
    /// The permissions of the function's `needs`, with their types.
    perms: Vec<(t::LocalId, t::TyId)>,
    /// In the `drop` of a `Drop` implementation, `self`, whose remaining
    /// fields are dropped at each return (`core.check.drop-def`).
    drop_self: Option<String>,
    /// The next id of a hole or a current value (`elab.hole`).
    next_id: u32,
    /// Locals a pattern binds by `&` or `&mut` (`ops.pat.modes`): each
    /// names the place it was bound from, as `p` itself would.
    aliases: BTreeMap<t::LocalId, c::Place>,
    /// Value of each immutable integer literal binding, for permission
    /// lookup. A local id belongs to one declaration, even under shadowing.
    integer_literals: BTreeMap<t::LocalId, c::Integer>,
    /// Immutable pointer copies, including fields of owned literals.
    /// Only used to look up permissions. Core checks the actual pointer.
    pointer_copies: BTreeMap<t::LocalId, t::LocalId>,
    pointer_fields: BTreeMap<(t::LocalId, String), t::LocalId>,
    /// Snapshots taken before a destructured sibling can be reassigned
    /// or moved. An erased step can use the index after that point.
    field_indices: BTreeMap<t::LocalId, String>,
    /// Temporaries an alias's place reads (a frozen index): they live to
    /// the end of the block, as the alias does, not to the end of the
    /// statement.
    alias_temps: BTreeSet<String>,
    /// Each element place an alias was bound to, by its sequence's place
    /// and its frozen index: what logic reads the alias as.
    elements: Vec<(c::Place, c::Operand, Element)>,
    /// The number of propositions the function gives: each return proves
    /// them, by holes the checker fills.
    gives: usize,
    record_outputs: Vec<(usize, c::LogicalTy)>,
    /// The entries written for the function's `gives` at the return being
    /// elaborated, `v # (p)` (`fn.contract.return`): each written proof
    /// in place of its hole.
    giving: Option<Vec<t::Entry>>,
    /// The result's name in `gives` and the propositions, where they are
    /// about the result and the parameters alone (no `final` value): a
    /// join that carries the result to the return carries them too.
    result_gives: Option<ResultGives>,
    /// The temporary that holds the body's tail value, which it returns.
    result_temp: Option<String>,
    /// An accessor's body: its tails and returns yield places.
    accessor: bool,
    /// How many places it yields, where its result is a tuple of them
    /// (`fn.accessor.one`); 0 otherwise.
    places: usize,
    /// The accessor calls held now, innermost last: each is released
    /// once the value read through it is copied out (`elab.accessor-extent`).
    holds: Vec<String>,
    release_counts: BTreeMap<String, usize>,
    /// The accessor calls an alias names, each with the depth of the block
    /// it is bound in: held to the end of that block and released before
    /// each earlier exit from it (`elab.accessor-extent`), innermost last.
    alias_holds: Vec<(usize, String)>,
    /// The holds of accessor calls that yield a tuple of places: each is
    /// a tuple open from the start, never packed (`fn.accessor.one`).
    tuples: BTreeSet<String>,
    /// How many blocks the current statement is inside.
    level: usize,
    /// The rewrites in force, each with the level of the block it ends
    /// with, innermost last (`logic.rewrite`): each is a fact
    /// `$rewrite{n} : t = u`, and `$rewrite{n}.end` marks where it ends,
    /// which is how the search knows which are in force at a hole.
    rewrites: Vec<(usize, String)>,
    /// For a join point the result reaches the return through, its
    /// parameters: the `gives` at the value each arm jumps with.
    join_proofs: BTreeMap<String, Vec<(String, c::LogicalTy)>>,
    join_records: BTreeMap<String, Vec<(String, c::LogicalTy)>>,
}

/// The state of the locals `scope` that every flow in `arrivals` agrees on:
/// whole at each, or open the same way at each. Any other is unavailable.
fn agree(scope: &[String], arrivals: &[Flow]) -> Flow {
    // the accessor calls aliases name are tracked too, though no scope
    // lists them: each is released before its block ends
    let held: Vec<String> = arrivals
        .first()
        .map(|a| {
            a.whole
                .iter()
                .chain(a.open.keys())
                .filter(|x| is_hold(x))
                .cloned()
                .collect()
        })
        .unwrap_or_default();
    let names = || scope.iter().chain(&held);
    let whole = names()
        .filter(|x| arrivals.iter().all(|a| a.whole.contains(*x)))
        .cloned()
        .collect();
    let open = names()
        .filter_map(|x| {
            let (first, rest) = arrivals.split_first()?;
            let o = first.open.get(x)?;
            rest.iter()
                .all(|a| a.open.get(x) == Some(o))
                .then(|| (x.clone(), o.clone()))
        })
        .collect();
    // Definite availability is an intersection. Possible assignment
    // is a union, also at a loop head on its next iteration.
    let mut once = BTreeMap::new();
    for flow in arrivals {
        for (x, written) in &flow.once {
            if scope.contains(x) {
                *once.entry(x.clone()).or_default() |= *written;
            }
        }
    }
    let records = arrivals
        .first()
        .map(|first| {
            first
                .records
                .iter()
                .filter_map(|r| {
                    let mut entry = r.clone();
                    for f in &arrivals[1..] {
                        let other = f
                            .records
                            .iter()
                            .find(|b| b.name == r.name && b.ty == r.ty && b.mode == r.mode)?;
                        if other.binding != r.binding {
                            entry.binding = None;
                        }
                    }
                    Some(entry)
                })
                .collect()
        })
        .unwrap_or_default();
    Flow {
        records,
        once,
        scope: scope.to_vec(),
        whole,
        open,
    }
}

/// The hold of an accessor call (`hold_call`).
fn is_hold(x: &str) -> bool {
    x.starts_with(HELD)
}

/// The prefix of the name of an accessor call's hold.
const HELD: &str = "$held";

/// Temporaries and elaboration's own names start with `$`, which no source
/// name does.
fn is_temp(x: &str) -> bool {
    x.starts_with('$')
}

/// The local a place of fields is in, with the fields from it outward
/// put in `out`; `None` for any other place.
fn field_path<'p>(p: &'p c::Place, out: &mut Vec<&'p str>) -> Option<&'p str> {
    match p {
        c::Place::Loc { x } => Some(x),
        c::Place::Field { p, f } => {
            let x = field_path(p, out)?;
            out.push(f);
            Some(x)
        }
        _ => None,
    }
}

fn root(p: &c::Place) -> Option<&str> {
    match p {
        c::Place::Loc { x } => Some(x),
        c::Place::Stat { .. } => None,
        c::Place::Field { p, .. }
        | c::Place::Elem { p, .. }
        | c::Place::Range { p, .. }
        | c::Place::Payload { p, .. }
        | c::Place::AnyPayload { p } => root(p),
    }
}

impl<'a> Body<'a> {
    /// `t` interned in the program's store.
    fn id(&mut self, t: &c::TmTree) -> c::Tm {
        c::tree::id(self.st, t)
    }

    /// `let x: @prop := value`, interned.
    fn let_fact(&mut self, x: String, prop: &c::TmTree, value: &c::TmTree) {
        let ty = c::LogicalTy::Ty {
            r#type: self.id(prop),
        };
        let value = self.id(value);
        self.push(Frame::LetE {
            x,
            ty,
            value,
            implicit_drop: false,
        });
    }

    /// The proposition a proof binding `h` is declared to prove, its places
    /// read at their current values: for a kept binding, its template
    /// (`logic.kept`).
    fn declared_prop(&mut self, h: t::LocalId) -> R<c::TmTree> {
        let t::Ty::Proof(p) = self.tys.d.ty(self.f_local_ty(h)) else {
            return unsupported(self.at, "a proof binding of this type");
        };
        self.logic_term(self.tys.d.term(*p))
    }

    /// `h = e` for a kept binding `h`: a new proof of its template at the
    /// current values, `e` or a hole the search fills (`logic.kept`). Each
    /// loop it is declared outside of carries it from here.
    fn kept_assign(&mut self, h: t::LocalId, value: &t::Expr) -> R<()> {
        let prop = self.declared_prop(h)?;
        let value = match value.kind {
            t::ExprKind::Hole => {
                let id = self.next_id;
                self.next_id += 1;
                c::TmTree::Hole { id }
            }
            _ => self.logic_term(value)?,
        };
        let x = self.fresh(&self.local(h));
        self.let_fact(x.clone(), &prop, &value);
        self.names[h.0 as usize] = x;
        let declared = self.kept[&h];
        for l in self.loops.iter_mut().skip(declared) {
            l.kept_written.insert(h);
        }
        Ok(())
    }

    /// The current proofs of the kept bindings loop `i` carries, its
    /// carried terms first: the arguments of a jump to its head.
    fn loop_args(&mut self, i: usize) -> R<Vec<c::LArg>> {
        let mut xs = self.loops[i].carry.clone();
        xs.extend(self.kept_names(i));
        let mut args = xs
            .into_iter()
            .map(|x| c::LArg::Term {
                t: self.id(&c::TmTree::Var { x }),
            })
            .collect();
        self.jump_records(&self.loops[i].l.clone(), &mut args)?;
        Ok(args)
    }

    /// The current names of the kept bindings loop `i` carries.
    fn kept_names(&self, i: usize) -> Vec<String> {
        self.loops[i].kept.iter().map(|h| self.local(*h)).collect()
    }

    /// Whether `e` is `h = ..` for a kept binding `h`.
    fn is_kept_assign(&self, e: &t::Expr) -> bool {
        matches!(&e.kind, t::ExprKind::Assign { place, .. }
            if matches!(place.kind, t::ExprKind::Local(h) if self.kept.contains_key(&h)))
    }

    /// The current name of each kept binding.
    fn kept_now(&self) -> Vec<(t::LocalId, String)> {
        self.kept.keys().map(|h| (*h, self.local(*h))).collect()
    }

    /// [`Self::logic_term`], interned.
    fn logic_id(&mut self, e: &t::Expr) -> R<c::Tm> {
        let t = self.logic_term(e)?;
        Ok(self.id(&t))
    }

    /// The body of `f`, whose Core signature is `sig`.
    fn new(
        st: &'a mut Store,
        tys: Types<'a>,
        f: &'a t::FnDecl,
        names: Vec<String>,
        sig: &c::FnSig,
        at: t::NodeId,
    ) -> R<Body<'a>> {
        let scope = sig.type_params.clone();
        let drop_def = sig.drop_def;
        let result_gives = result_gives(st, sig);
        if f.gives
            .iter()
            .any(|g| !matches!(tys.d.ty(g.ty), t::Ty::Proof(_)) && !tys.record_ty(g.ty))
        {
            return unsupported(at, "a function that gives a permission");
        }
        let runtime = tys.runtime_params(f).1;
        let params: Vec<String> = runtime
            .iter()
            .map(|p| names[p.local.0 as usize].clone())
            .collect();
        let mut owned = BTreeMap::new();
        for (k, (p, x)) in runtime.iter().zip(&params).enumerate() {
            // A drop's `self` is owned: the drop ends what of it is left.
            if p.mode == t::Mode::Val || (drop_def && k == 0) {
                owned.insert(x.clone(), tys.ty(st, at, p.ty)?);
            }
        }
        let drop_self = if drop_def {
            params.first().cloned()
        } else {
            None
        };
        let records = sig.needs.iter().filter(|n| matches!(&n.ty, c::LogicalTy::Perm {name,..} if tys.env.record_indices.contains_key(name)))
            .map(|n| contracts::Live {
                name:n.name.clone(), ty:n.ty.clone(), mode:n.mode,
                binding: names.iter().position(|x| x == &n.name).filter(|&i| f.locals[i].name!="_").map(|i|t::LocalId(i as u32)),
            }).collect();
        let flow = Flow {
            records,
            once: BTreeMap::new(),
            whole: params.iter().cloned().collect(),
            scope: params,
            open: BTreeMap::new(),
        };
        Ok(Body {
            partial_expansion: f.attrs.partial_expansion,
            st,
            tys,
            at,
            locals: &f.locals,
            names,
            fresh: 0,
            seg: Seg::new(flow),
            loops: vec![],
            owned,
            scope,
            doomed: BTreeMap::new(),
            match_depths: Vec::new(),
            prims: BTreeMap::new(),
            contract: tys.runtime_contract(f),
            perms: f
                .needs
                .iter()
                .filter(|q| !matches!(tys.d.ty(q.ty), t::Ty::Proof(_)))
                .map(|q| (q.local, q.ty))
                .collect(),
            drop_self,
            next_id: 0,
            aliases: BTreeMap::new(),
            integer_literals: BTreeMap::new(),
            pointer_copies: BTreeMap::new(),
            pointer_fields: BTreeMap::new(),
            field_indices: BTreeMap::new(),
            alias_temps: BTreeSet::new(),
            elements: vec![],
            gives: f.gives.len(),
            record_outputs: sig
                .gives
                .iter()
                .enumerate()
                .filter(|(_, (_, ty))| matches!(ty, c::LogicalTy::Perm { .. }))
                .map(|(i, (_, ty))| (i, ty.clone()))
                .collect(),
            result_gives,
            result_temp: None,
            giving: None,
            accessor: f.ret_mode != t::Mode::Val,
            places: f.ret_places.len(),
            holds: vec![],
            release_counts: BTreeMap::new(),
            alias_holds: vec![],
            tuples: BTreeSet::new(),
            level: 0,
            rewrites: vec![],
            join_proofs: BTreeMap::new(),
            join_records: BTreeMap::new(),
            kept: BTreeMap::new(),
        })
    }

    /// Core's plain (`core.ctx`) in this function.
    fn plain(&self, t: &c::Ty) -> bool {
        self.tys.env.classes(&self.scope).plain(t)
    }

    /// A struct declared `!Discard`, which only `destruct` takes apart.
    fn linear_struct(&self, ty: &t::TyId) -> bool {
        matches!(self.tys.d.ty(*ty), t::Ty::Adt {path, ..}
            if self.linear_struct_named(self.tys.d.path_of(*path)))
    }

    fn linear_struct_named(&self, name: &str) -> bool {
        self.tys
            .env
            .adts
            .0
            .iter()
            .any(|s| s.name == name && s.linear)
    }

    /// Core's Copy (`core.check.copy`) in this function.
    fn copy(&self, t: &c::Ty) -> bool {
        self.tys.env.classes(&self.scope).copy(t)
    }

    /// Lower a block up to its tail. A borrowed refutable pattern needs
    /// the scrutinee's variant fact throughout the remaining statements.
    /// A join cannot carry that fact. Keep the continuation inside the
    /// successful arm of the equivalent match (ops.match.let-else).
    fn statements<'b>(&mut self, b: &'b t::Block) -> R<Option<std::borrow::Cow<'b, t::Expr>>> {
        let mut resume = 0;
        for (i, stmt) in b.stmts.iter().enumerate() {
            if i < resume {
                continue;
            }
            let count = self.repair_fields(&b.stmts[i..])?;
            if count != 0 {
                resume = i + count;
                continue;
            }
            if let t::Stmt::Let {
                pat,
                init: Some(init),
                els: Some(otherwise),
                name,
            } = stmt
                && binds_alias(pat)
            {
                let block = |b: t::Block| t::Expr {
                    node: b.node,
                    ty: b.ty,
                    role: t::Role::Runtime,
                    kind: t::ExprKind::Block(b),
                };
                let success = t::Arm {
                    pat: pat.clone(),
                    guard: None,
                    name: *name,
                    body: block(t::Block {
                        node: b.node,
                        ty: b.ty,
                        stmts: b.stmts[i + 1..].to_vec(),
                        tail: b.tail.clone(),
                    }),
                };
                let failure = t::Arm {
                    pat: t::Pat {
                        node: otherwise.node,
                        ty: pat.ty,
                        kind: t::PatKind::Wild,
                    },
                    guard: None,
                    name: None,
                    body: block(otherwise.clone()),
                };
                return Ok(Some(std::borrow::Cow::Owned(t::Expr {
                    node: pat.node,
                    ty: b.ty,
                    role: t::Role::Runtime,
                    kind: t::ExprKind::Match {
                        scrutinee: Box::new(init.clone()),
                        arms: vec![success, failure],
                    },
                })));
            }
            self.stmt(stmt)?;
        }
        Ok(b.tail.as_deref().map(std::borrow::Cow::Borrowed))
    }

    fn run(mut self, b: &t::Block) -> R<(Closed, BTreeMap<String, c::FnSig>)> {
        let tail = self.statements(b)?;
        if self.accessor && self.seg.tail.is_none() {
            match &tail {
                Some(e) => self.expr_into(e, Dest::Yield)?,
                None => return unsupported(b.node, "an accessor whose body yields no place"),
            }
        }
        if self.seg.tail.is_none() {
            let o = match &tail {
                // A body ending in what does not return, a call of a `!`
                // function: that `!` value is its result
                // (`core.check.return`).
                Some(e)
                    if matches!(e.kind, t::ExprKind::Call { .. })
                        && self.ty(e)? == c::Ty::Never =>
                {
                    let x = self.temp(c::Ty::Never);
                    let p = c::Place::Loc { x: x.clone() };
                    self.expr_into(e, Dest::Place(p.clone(), e.node))?;
                    self.seg.flow.whole.remove(&x);
                    c::Operand::Move { p }
                }
                Some(e) if self.result_gives.is_some() && arms(e) => self.result_operand(e)?,
                Some(e) => self.operand(e)?,
                None => c::Operand::Const { c: c::Const::Unit },
            };
            self.released(0)?;
            if self.seg.tail.is_none() {
                self.at = tail.as_ref().map_or(b.node, |e| e.node);
                let ty = match &tail {
                    Some(e) => Some(self.ty(e)?),
                    None => None,
                };
                self.ret(o, ty)?;
            }
        }
        let tail = self.seg.tail.take().expect("a body ends");
        Ok((close(mem::take(&mut self.seg.frames), tail), self.prims))
    }

    /// Return `o`, of type `ty`, after dropping every owned local in scope.
    /// Where there is something to drop, a result read from a place is
    /// moved to a temporary first, outside the scope the drops end, so that
    /// no drop ends what it reads.
    fn ret(&mut self, o: c::Operand, ty: Option<c::Ty>) -> R<()> {
        // the value is read out before the drops and before the places
        // aliases name are released
        let drops = !self.alias_holds.is_empty()
            || self.seg.flow.scope.iter().any(|x| {
                (self.seg.flow.whole.contains(x) || self.seg.flow.open.contains_key(x))
                    && self.owned.get(x).is_some_and(|t| !self.plain(t))
            });
        let o = match (o, ty) {
            (o @ (c::Operand::Copy { .. } | c::Operand::Move { .. }), Some(ty)) if drops => {
                let t = self.temp(ty.clone());
                self.write(c::Place::Loc { x: t.clone() }, c::RVal::Use { o });
                self.seg.flow.scope.retain(|y| *y != t);
                let p = c::Place::Loc { x: t };
                if self.copy(&ty) {
                    c::Operand::Copy { p }
                } else {
                    c::Operand::Move { p }
                }
            }
            (o, _) => o,
        };
        // the proofs written are read before the drops
        let given = match self.giving.take() {
            Some(entries) => Some(self.entries(self.at, &entries, &[], vec![])?),
            None => None,
        };
        self.release_aliases(0);
        self.drop_all()?;
        let gives = match given {
            Some(gives) => gives,
            None => self.give_holes()?,
        };
        self.end_with(c::Stmt::Ret { o, gives }, vec![]);
        Ok(())
    }

    /// Yield the place `p` as the accessor's result, after dropping every
    /// owned local in scope (`core.check.accessor-def`).
    /// The accessor calls the places are reached through stay held: each
    /// hold passes to the caller with the places (`core.check.accessor.pass`).
    fn yield_places(&mut self, ps: Vec<c::Place>) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        if ps
            .iter()
            .any(|p| root(p).is_some_and(|x| self.owned.contains_key(x)))
        {
            return unsupported(self.at, "an accessor yielding a place it owns");
        }
        self.drop_all()?;
        let gives = self.give_holes()?;
        self.end_with(c::Stmt::RetPlaces { ps, gives }, vec![]);
        Ok(())
    }

    /// Whether the place `e` names is reached through an accessor call.
    fn holds_accessor(&self, e: &t::Expr) -> bool {
        use t::ExprKind as K;
        match &e.kind {
            K::Call { callee, .. } => self.tys.env.accessors.contains(&self.tys.path(callee.item)),
            K::Field { base, .. } | K::Deref { base, .. } | K::Index { base, .. } => {
                self.holds_accessor(base)
            }
            _ => false,
        }
    }

    /// `hold x = f(args; ts) -> (ys)`: the place the accessor call `e`
    /// yields, held until it is released (`core.check.accessor`).
    fn hold_call(
        &mut self,
        e: &t::Expr,
        callee: &t::Callee,
        args: &[t::Expr],
        needs: &[t::Entry],
    ) -> R<c::Place> {
        if self.tys.d.ty(e.ty) == &t::Ty::Never {
            return unsupported(e.node, "an accessor that does not return");
        }
        if self
            .tys
            .env
            .slot_views
            .contains(&self.tys.path(callee.item))
            && let [arg] = args
            && !matches!(self.ty(arg)?,c::Ty::Named{ref name,..} if self.tys.env.slot_type.as_ref()==Some(name))
        {
            let ty = self.ty(e)?;
            let (p, exclusive) = match self.args(args)?.as_slice() {
                [c::Arg::Mut { p }] => (p.clone(), true),
                [c::Arg::Shr { p }] => (p.clone(), false),
                _ => return unsupported(e.node, "a slot view without a borrowed place"),
            };
            let id = self.next_id;
            self.next_id += 1;
            let proof = self.id(&c::TmTree::Hole { id });
            let x = self.fresh(&HELD[1..]);
            self.push(Frame::View {
                x: x.clone(),
                exclusive,
                p,
                ty,
                proof,
            });
            self.holds.push(x.clone());
            return Ok(c::Place::Loc { x });
        }
        let indices = self.call_indices(e.node, callee, args, needs)?;
        let requests = self.instantiate_requests(callee, args, &indices)?;
        let f = self.target_at(e.node, callee, indices)?;
        let (explicit, args) = self.explicit_arguments(args)?;
        let largs = self.entries(e.node, needs, &requests.needs, explicit)?;
        let path = self.tys.path(callee.item);
        let gives = self.tys.env.gives.get(&path).copied().unwrap_or(0);
        let finals = self
            .tys
            .env
            .accessor_finals
            .get(&path)
            .copied()
            .unwrap_or(0);
        let mut binds: Vec<_> = (0..gives.saturating_sub(finals))
            .map(|_| self.fresh("given"))
            .collect();
        let args = self.args(args)?;
        self.returned_records(e.node, callee, requests, &mut binds)?;
        let x = self.fresh(&HELD[1..]);
        if self
            .tys
            .env
            .tuple_accessors
            .contains(&self.tys.path(callee.item))
        {
            self.tuples.insert(x.clone());
        }
        self.push(Frame::HoldCall {
            x: x.clone(),
            f,
            args,
            largs,
            binds,
        });
        if finals != 0 {
            self.release_counts.insert(x.clone(), finals);
        }
        self.holds.push(x.clone());
        Ok(c::Place::Loc { x })
    }

    fn release_accessor(&mut self, x: String) {
        let n = self.release_counts.get(&x).copied().unwrap_or(0);
        let binds = (0..n).map(|_| self.fresh("given")).collect();
        self.push(Frame::Release { x, binds });
    }

    /// End temporary holds in reverse order. A call can borrow an
    /// accessor's place as an argument or receiver. Its final facts
    /// become available after the call writes its result.
    fn release_since(&mut self, depth: usize) {
        while self.holds.len() > depth {
            let h = self.holds.pop().expect("a hold above the depth");
            self.release_accessor(h);
        }
    }

    /// Hold the source until the assignment has finished. Projected
    /// parts stay whole, as when assigning through an element path.
    fn assign_through_accessor(
        &mut self,
        e: &t::Expr,
        place: &t::Expr,
        value: &t::Expr,
        dest: Dest,
    ) -> R<()> {
        let ty = self.ty(place)?;
        let depth = self.holds.len();
        let p = self.place(place)?;
        let o = self.operand(value)?;
        if self.ended() {
            return Ok(());
        }
        if matches!(p, c::Place::Loc { .. }) && self.plain(&ty) {
            self.push(Frame::Clear { p: p.clone() });
            self.write_at(e.node, p, c::RVal::Use { o });
        } else {
            // A field of a whole value or an element cannot be cleared.
            // Replace yields the old value and checks its cleanup.
            self.replace_operand(e, place, p, o, Dest::Discard)?;
        }
        self.release_since(depth);
        self.unit_into(dest);
        Ok(())
    }

    /// Copy the value before releasing each enclosing accessor.
    fn read_held(&mut self, e: &t::Expr, mode: t::UseMode, place: &t::Expr) -> R<c::Operand> {
        if mode == t::UseMode::Move {
            return unsupported(e.node, "a move out of the place an accessor yields");
        }
        let depth = self.holds.len();
        let p = self.place(place)?;
        let ty = self.ty(e)?;
        if !self.copy(&ty) {
            return unsupported(
                e.node,
                "a read of a place an accessor yields, of a type not copied",
            );
        }
        let x = self.temp(ty);
        self.write(
            c::Place::Loc { x: x.clone() },
            c::RVal::Use {
                o: c::Operand::Copy { p },
            },
        );
        self.release_since(depth);
        Ok(c::Operand::Copy {
            p: c::Place::Loc { x },
        })
    }

    fn fresh(&mut self, what: &str) -> String {
        self.fresh += 1;
        format!("${what}{}", self.fresh)
    }

    /// End the path with `s`, which holds the chains `children`.
    fn end_with(&mut self, s: c::Stmt, children: Vec<Vec<Origin>>) {
        self.seg.tail = Some((
            s,
            vec![Origin {
                implicit_drop: false,
                node: self.at,
                children,
            }],
        ));
    }

    fn push(&mut self, f: Frame) {
        self.seg.frames.push((self.at, f));
    }

    fn ended(&self) -> bool {
        self.seg.tail.is_some()
    }

    fn ty(&mut self, e: &t::Expr) -> R<c::Ty> {
        self.tys.ty(self.st, e.node, e.ty)
    }

    fn local(&self, l: t::LocalId) -> String {
        self.names[l.0 as usize].clone()
    }

    // -- frames -------------------------------------------------------------

    fn declare(&mut self, x: String, ty: c::Ty) {
        self.owned.insert(x.clone(), ty.clone());
        self.seg.flow.scope.push(x.clone());
        self.push(Frame::Var { x, ty });
    }

    fn temp(&mut self, ty: c::Ty) -> String {
        let x = self.fresh("t");
        self.declare(x.clone(), ty);
        x
    }

    fn write(&mut self, p: c::Place, r: c::RVal) {
        if let Some(x) = root(&p) {
            let x = x.to_string();
            if matches!(p, c::Place::Loc { .. }) {
                self.seg.flow.whole.insert(x.clone());
                self.seg.flow.open.remove(&x);
            }
            self.seg.written.insert(x);
        }
        self.push(Frame::Assign { p, r });
    }

    /// `p` with the index of its outermost element step read into a fresh
    /// local of type `ty`, when it is not a constant.
    fn frozen_index(&mut self, p: c::Place, ty: c::Ty) -> c::Place {
        match p {
            c::Place::Elem { p, index, proof } if !matches!(*index, c::Operand::Const { .. }) => {
                let x = self.temp(ty);
                self.alias_temps.insert(x.clone());
                self.write(c::Place::Loc { x: x.clone() }, c::RVal::Use { o: *index });
                c::Place::Elem {
                    p,
                    index: Box::new(c::Operand::Copy {
                        p: c::Place::Loc { x },
                    }),
                    proof,
                }
            }
            p => p,
        }
    }

    /// `p` with a new hole for the bound of each element step: a place
    /// bound by reference is used again where other facts hold.
    fn fresh_bounds(&mut self, p: c::Place) -> c::Place {
        match p {
            c::Place::Elem { p, index, .. } => {
                let p = self.fresh_bounds(*p);
                let id = self.next_id;
                self.next_id += 1;
                c::Place::Elem {
                    p: Box::new(p),
                    index,
                    proof: self.id(&c::TmTree::Hole { id }),
                }
            }
            c::Place::Field { p, f } => c::Place::Field {
                p: Box::new(self.fresh_bounds(*p)),
                f,
            },
            c::Place::Payload { p, variant } => c::Place::Payload {
                p: Box::new(self.fresh_bounds(*p)),
                variant,
            },
            p => p,
        }
    }

    /// Record what logic reads an element place `p` of `e` as, where an
    /// alias is bound to it: its sequence's element snapshot type, its
    /// length where it is an array's, and its index's model.
    fn note_element(&mut self, e: &t::Expr, p: &c::Place) -> R<()> {
        use t::ExprKind as K;
        let (K::Index { base, index, .. }, c::Place::Elem { p, index: at, .. }) = (&e.kind, p)
        else {
            return Ok(());
        };
        let (elem, len) = match self.tys.d.ty(base.ty) {
            t::Ty::Array { elem, len } => (*elem, Some(logic::len_tm(len))),
            t::Ty::Slice(elem) => (*elem, None),
            _ => return Ok(()),
        };
        let snapshot = self.tys.snapshot_type(e.node, elem)?;
        let i = match &**at {
            c::Operand::Copy {
                p: c::Place::Loc { x },
            } => self.tys.model_of(
                index.node,
                index.ty,
                c::TmTree::Now {
                    id: 0,
                    x: x.clone(),
                },
            )?,
            _ => self.tys.term(
                index,
                &mut logic::Scope::in_body(&self.contract, &self.names, 0),
            )?,
        };
        self.elements
            .push(((**p).clone(), (**at).clone(), Element { snapshot, len, i }));
        Ok(())
    }

    /// The snapshot logic reads the alias of place `p` as, its current
    /// values and the bounds of its elements numbered anew: `None` where
    /// `p` is not a path logic follows.
    fn place_snapshot(&mut self, p: &c::Place) -> Option<c::TmTree> {
        match p {
            // a `&mut` parameter's snapshot is its referent's
            c::Place::Loc { x } => {
                let id = self.next_id;
                self.next_id += 1;
                Some(c::TmTree::Now { id, x: x.clone() })
            }
            c::Place::Field { p, f } => Some(c::TmTree::Field {
                t: Box::new(self.place_snapshot(p)?),
                f: f.clone(),
            }),
            c::Place::Elem { p, index, .. } => {
                let Element { snapshot, len, i } = self
                    .elements
                    .iter()
                    .find(|(q, j, _)| q == &**p && j == &**index)
                    .map(|(_, _, e)| e.clone())?;
                let base = self.place_snapshot(p)?;
                let mut ids = BTreeMap::new();
                let i = self.renumber_now(&i, &mut ids);
                let id = self.next_id;
                self.next_id += 1;
                let hole = |goal: c::TmTree| c::TmTree::LetE {
                    ty: Box::new(goal),
                    value: Box::new(c::TmTree::Hole { id }),
                    body: Box::new(c::TmTree::Bound { i: 0 }),
                };
                // as Core reads an element (`Kernel::elem`): an array's
                // bound is its type's length, which its proof equates
                // with its list's
                let (xs, h) = match len {
                    Some(n) => {
                        let xs = proverb_core::chapter13::tree::array_list(
                            snapshot.clone(),
                            n.clone(),
                            base.clone(),
                        );
                        let pf = proverb_core::chapter13::tree::apps(
                            proverb_core::chapter13::tree::c("PSigma.snd", &[1, 0]),
                            [
                                proverb_core::chapter13::tree::list_ty(snapshot.clone()),
                                proverb_core::chapter13::tree::array_range(
                                    snapshot.clone(),
                                    n.clone(),
                                ),
                                base,
                            ],
                        );
                        let h = hole(proverb_core::chapter13::tree::nat_lt(i.clone(), n.clone()));
                        let h = proverb_core::chapter13::tree::apps(
                            proverb_core::chapter13::tree::c("List.index_lt", &[]),
                            [snapshot.clone(), xs.clone(), i.clone(), n, h, pf],
                        );
                        (xs, h)
                    }
                    None => {
                        let xs = proverb_core::chapter13::tree::slice_list(
                            self.tys.env.pointer_width,
                            snapshot.clone(),
                            base,
                        );
                        let len =
                            proverb_core::chapter13::tree::list_len(snapshot.clone(), xs.clone());
                        (
                            xs.clone(),
                            hole(proverb_core::chapter13::tree::nat_lt(i.clone(), len)),
                        )
                    }
                };
                Some(proverb_core::chapter13::tree::apps(
                    proverb_core::chapter13::tree::c("List.get", &[]),
                    [snapshot, xs, i, h],
                ))
            }
            _ => None,
        }
    }

    /// What each alias reads as in logic in the body: its place's
    /// snapshot ([`logic::Scope::parts`]).
    fn alias_parts(&mut self) -> Vec<(t::LocalId, c::TmTree)> {
        let aliases: Vec<(t::LocalId, c::Place)> =
            self.aliases.iter().map(|(x, p)| (*x, p.clone())).collect();
        aliases
            .iter()
            .filter_map(|(x, p)| Some((*x, self.place_snapshot(p)?)))
            .collect()
    }

    fn write_at(&mut self, at: t::NodeId, p: c::Place, r: c::RVal) {
        let outer = mem::replace(&mut self.at, at);
        self.write(p, r);
        self.at = outer;
    }

    fn end(&mut self, x: &str) -> R<()> {
        self.drop_local(x)?;
        self.seg.flow.scope.retain(|y| y != x);
        self.push(Frame::End { x: x.to_string() });
        Ok(())
    }

    /// Drop `x` if it is an owned local, whole, of a type that is not plain
    /// (`elab.table`: a place going out of scope).
    fn drop_local(&mut self, x: &str) -> R<()> {
        if let Some(fs) = self.seg.flow.open.remove(x) {
            // `values.open.owned`: the initialized fields, one by one.
            return match self.owned.get(x).cloned() {
                Some(ty) => self.drop_open(c::Place::Loc { x: x.to_string() }, &ty, &fs),
                None => Ok(()),
            };
        }
        if !self.seg.flow.whole.contains(x) {
            return Ok(());
        }
        self.seg.flow.whole.remove(x);
        let Some(ty) = self.owned.get(x).cloned() else {
            return Ok(());
        };
        let p = c::Place::Loc { x: x.to_string() };
        if self.drop_self.as_deref() == Some(x) {
            return self.drop_fields(p, &ty);
        }
        self.preserve_empty_fields(&p, &ty)?;
        self.drop_value(p, &ty)
    }

    /// The end of a drop's whole `self` (`core.check.drop-def`): the drops
    /// of its fields, in declaration order, after opening it, and nothing
    /// when every field is plain.
    fn drop_fields(&mut self, p: c::Place, ty: &c::Ty) -> R<()> {
        if let c::Ty::Named { name, .. } = ty
            && self.tys.env.adts.1.iter().any(|e| e.name == *name)
        {
            // Core ends a drop's `self` only whole or open, never moved
            // apart by a `case`, so an enum's payloads cannot be dropped
            // here.
            return unsupported(self.at, "a `Drop` implementation for an enum");
        }
        let fields = self.fields_of(ty)?;
        if fields.iter().all(|(_, u)| self.plain(u)) {
            return Ok(());
        }
        self.push(Frame::Unpack { p: p.clone() });
        self.drop_open(p, ty, &Opened::new())
    }

    /// `drop<T>(move p)` (`core.ctx.drop`): the drop of a type parameter's
    /// class, or of a type's `Drop` implementation.
    fn drop_call(&mut self, p: c::Place, ty: &c::Ty) -> R<()> {
        let u = self.temp(c::Ty::Tuple { elems: vec![] });
        let call = c::RVal::Call {
            f: c::Target {
                callee: c::Callee::Fn { g: DROP.into() },
                types: vec![ty.clone()],
                indices: vec![],
            },
            args: vec![c::Arg::Val {
                o: c::Operand::Move { p },
            }],
            largs: vec![],
            binds: vec![],
            apart: vec![],
        };
        self.push(Frame::Assign {
            p: c::Place::Loc { x: u.clone() },
            r: call,
        });
        self.end(&u)
    }

    /// The `Drop` implementation's function of a struct or enum type.
    fn drop_impl(&self, ty: &c::Ty) -> Option<&str> {
        let c::Ty::Named { name, .. } = ty else {
            return None;
        };
        let env = self.tys.env;
        let s = env.adts.0.iter().find(|d| d.name == *name).map(|d| &d.drop);
        let e = env.adts.1.iter().find(|d| d.name == *name).map(|d| &d.drop);
        s.or(e)?.as_deref()
    }

    /// Drop every owned local in scope, latest first, before a return.
    fn drop_all(&mut self) -> R<()> {
        let xs: Vec<String> = self.seg.flow.scope.clone();
        for x in xs.iter().rev() {
            self.drop_local(x)?;
        }
        Ok(())
    }

    fn slot_leaf(&self, mut elem: &c::Ty) -> bool {
        while let c::Ty::Array { elem: child, .. } = elem {
            elem = child;
        }
        matches!(elem, c::Ty::Named { name, .. } if self.tys.env.slot_type.as_ref() == Some(name))
    }

    /// Repetition can introduce independent empty slots. This requires
    /// a bare constructor, also in each nested array. A local of slot
    /// type is still a value, even when its tag happens to be known.
    fn empty_slot_literal(&self, ty: &c::Ty, mut value: &t::Expr) -> bool {
        while let t::ExprKind::Repeat { value: child, .. } = &value.kind {
            value = child;
        }
        self.slot_leaf(ty)
            && matches!(&value.kind, t::ExprKind::Variant { fields, .. } if fields.is_empty())
    }

    /// The drop of the whole value in `p` (`elab.table`): nothing for a
    /// plain type; `drop<T>` for a type parameter; the drops of the fields,
    /// after opening the place, for a struct or tuple.
    fn drop_value(&mut self, p: c::Place, ty: &c::Ty) -> R<()> {
        if self.plain(ty) {
            return Ok(());
        }
        if self.drop_impl(ty).is_some() {
            return self.drop_call(p, ty);
        }
        // A whole explicitly linear struct needs a source consumption.
        // Automatically unpacking its fields cannot discharge the outer
        // obligation, even if all the fields are plain.
        if let c::Ty::Named { name, .. } = ty
            && self.linear_struct_named(name)
        {
            return Err(Unsupported {
                node: self.at,
                construct: "an unconsumed linear value",
                diagnostic: Some(SourceError {
                    file: self.tys.d.file,
                    code: crate::codes::UNCONSUMED_LINEAR.0,
                    message: "a linear value would be discarded here",
                    help: "Move the value into a consuming call or explicitly take it apart before leaving this scope.".into(),
                }),
                internal: false,
            });
        }
        match ty {
            c::Ty::Param { .. } => self.drop_call(p, ty),
            // The associated type need not implement Discard. Leave its
            // current snapshot intact for Core's exact empty check at end
            // or clear. An opened or supplied value still owes its payload.
            c::Ty::Assoc { r#trait, name, .. }
                if r#trait == c::kernel::PARTIBLE && name == "Partial" =>
            {
                Ok(())
            }
            // Avoid decomposing an array above the field budget. Core
            // checks the whole snapshot at end, clear and return. Any
            // remaining payload or opaque state still fails the check.
            c::Ty::Array { elem, len }
                if !matches!(len, c::Len::Lit { n: 0..=1024 }) && self.slot_leaf(elem) =>
            {
                Ok(())
            }
            c::Ty::Array {
                len: c::Len::Lit { n: 0..=1024 },
                ..
            } => {
                // Destruct consumes an owned array. A field under &mut is exclusive but not owned. Move the entire old
                // array into an owned temporary before decomposing it.
                if !root(&p).is_some_and(|x| self.owned.contains_key(x)) {
                    let x = self.temp(ty.clone());
                    self.write(
                        c::Place::Loc { x: x.clone() },
                        c::RVal::Use {
                            o: c::Operand::Move { p },
                        },
                    );
                    return self.end(&x);
                }
                self.push(Frame::Destruct { p: p.clone() });
                self.drop_open(p, ty, &Opened::new())
            }
            c::Ty::Tuple { .. } => {
                self.push(Frame::Unpack { p: p.clone() });
                self.drop_open(p, ty, &Opened::new())
            }
            c::Ty::Named { name, args, .. }
                if self.tys.env.adts.1.iter().any(|e| e.name == *name) =>
            {
                // A join agrees only on whole locals moved on every path
                // (`values.open.join`), so a part of a place is moved to a
                // local first, which the drop then ends.
                if !matches!(p, c::Place::Loc { .. }) {
                    let x = self.temp(ty.clone());
                    self.write(
                        c::Place::Loc { x: x.clone() },
                        c::RVal::Use {
                            o: c::Operand::Move { p },
                        },
                    );
                    return self.end(&x);
                }
                let e = self
                    .tys
                    .env
                    .adts
                    .1
                    .iter()
                    .find(|e| e.name == *name)
                    .cloned();
                let e = e.expect("the enum is declared");
                let sigma: Vec<(String, c::Ty)> = e
                    .type_params
                    .iter()
                    .map(|q| q.name.clone())
                    .zip(args.iter().cloned())
                    .collect();
                self.drop_enum(p, &e, &sigma)
            }
            c::Ty::Named { .. } => {
                self.push(Frame::Unpack { p: p.clone() });
                self.drop_open(p, ty, &Opened::new())
            }
            _ => unsupported(self.at, "dropping a value of this type"),
        }
    }

    // Once a dependent product is unpacked, a proof of its empty
    // suffix is no longer directly available through the whole value.
    // Materialize the pointwise evidence that Core requires at end.
    // Drop and linear declarations have already taken their own paths.
    fn preserve_empty_fields(&mut self, p: &c::Place, ty: &c::Ty) -> R<()> {
        match ty {
            c::Ty::Tuple { .. } => {}
            c::Ty::Named { name, .. }
                if self.tys.env.adts.0.iter().any(|d| d.name == *name)
                    && !self.linear_struct_named(name)
                    && self.drop_impl(ty).is_none() => {}
            _ => return Ok(()),
        }
        if self.plain(ty) {
            return Ok(());
        }
        let fields = self.fields_of(ty)?;
        let dependent = fields.iter().any(|(_, u)| u.is_logical());
        for (f, u) in fields {
            let field = c::Place::Field {
                p: Box::new(p.clone()),
                f,
            };
            if matches!(u, c::Ty::Named { .. } | c::Ty::Tuple { .. }) {
                self.preserve_empty_fields(&field, &u)?;
            }
            if dependent
                && let c::Ty::Array { elem, len } = &u
                && !matches!(len, c::Len::Lit { n: 0..=1024 })
                && self.slot_leaf(elem)
                && !self.plain(&u)
                && let Some(snapshot) = self.place_snapshot(&field)
            {
                let goal = self.tys.empty_elements(self.at, &u, snapshot)?;
                let name = self.fresh("empty");
                let id = self.next_id;
                self.next_id += 1;
                let ty = c::LogicalTy::Ty {
                    r#type: self.id(&goal),
                };
                let value = self.id(&c::TmTree::Hole { id });
                self.push(Frame::LetE {
                    x: name,
                    ty,
                    value,
                    implicit_drop: true,
                });
            }
        }
        Ok(())
    }

    /// The fields of a struct or tuple type, with their types.
    fn fields_of(&mut self, ty: &c::Ty) -> R<Vec<(String, c::Ty)>> {
        match ty {
            c::Ty::Array {
                elem,
                len: c::Len::Lit { n },
            } if *n <= 1024 => Ok((0..*n).map(|i| (i.to_string(), (**elem).clone())).collect()),
            c::Ty::Tuple { elems } => Ok(elems
                .iter()
                .enumerate()
                .map(|(i, u)| (i.to_string(), u.clone()))
                .collect()),
            c::Ty::Named {
                name,
                args,
                indices,
            } => {
                let Some(d) = self.tys.env.adts.0.iter().find(|d| d.name == *name) else {
                    return unsupported(self.at, "dropping a value of this type");
                };
                let sigma: Vec<(String, c::Ty)> = d
                    .type_params
                    .iter()
                    .map(|q| q.name.clone())
                    .zip(args.iter().cloned())
                    .collect();
                let at: Vec<(String, c::Tm)> = d
                    .indices
                    .iter()
                    .cloned()
                    .zip(indices.iter().cloned())
                    .collect();
                let st = &mut *self.st;
                Ok(d.fields
                    .iter()
                    .map(|(f, u)| (f.clone(), u.subst(st, &sigma, &at)))
                    .collect())
            }
            _ => unsupported(self.at, "dropping a value of this type"),
        }
    }

    fn incomplete_drop(&self) -> Unsupported {
        Unsupported {
            node: self.at,
            construct: "dropping a value with a moved-out field",
            diagnostic: Some(SourceError {
                file: self.tys.d.file,
                code: crate::codes::USED_OPEN.0,
                message: "a field is still moved out when the whole value must be dropped",
                help: "Restore the field first, or move the whole value before taking its fields."
                    .into(),
            }),
            internal: false,
        }
    }

    /// The drops of the fields of the open place `p` that are still
    /// initialized (`values.open.owned`), in declaration order.
    fn drop_open(&mut self, p: c::Place, ty: &c::Ty, open: &Opened) -> R<()> {
        // A destructor takes the whole value. Only its own self has
        // already entered that destructor (values.drop.fields-out).
        if self.drop_impl(ty).is_some()
            && !matches!(&p, c::Place::Loc { x } if self.drop_self.as_ref() == Some(x))
        {
            return Err(self.incomplete_drop());
        }
        for (f, u) in self.fields_of(ty)? {
            let fp = c::Place::Field {
                p: Box::new(p.clone()),
                f: f.clone(),
            };
            match open.get(&f) {
                None => self.drop_value(fp, &u)?,
                Some(Part::Moved) => {}
                Some(Part::Open(inner)) => self.drop_open(fp, &u, inner)?,
            }
        }
        Ok(())
    }

    // Ending the remaining fields of an aggregate leaves the parent
    // open in Core. Only clear can turn it into a destination again.
    // Core checks that no field or independent obligation survives.
    fn end_for_assignment(&mut self, p: &c::Place, ty: &c::Ty, old: Option<Part>) -> R<()> {
        match old {
            Some(Part::Moved) => return Ok(()),
            // Replacing the whole is a use of the old value. A
            // missing field is not a proved-empty Slot.
            Some(Part::Open(_)) => return Err(self.incomplete_drop()),
            None => {
                self.preserve_empty_fields(p, ty)?;
                self.drop_value(p.clone(), ty)?;
            }
        }
        self.push(Frame::Clear { p: p.clone() });
        Ok(())
    }

    /// `p.f.. = v` (`elab.overwrite` on a field): the new value first, then
    /// each whole place on the path is opened with `unpack`, the old field
    /// value ends, the field is written, and each place on the path whose
    /// fields are then all whole is closed again with `pack`, innermost
    /// first (`core.check.unpack`, `core.check.pack`).
    fn assign_field(
        &mut self,
        e: &t::Expr,
        place: &t::Expr,
        p: c::Place,
        value: &t::Expr,
        dest: Dest,
    ) -> R<()> {
        fn path<'p>(p: &'p c::Place, out: &mut Vec<&'p str>) -> Option<&'p str> {
            match p {
                c::Place::Loc { x } => Some(x),
                c::Place::Field { p, f } => {
                    let x = path(p, out)?;
                    out.push(f);
                    Some(x)
                }
                _ => None,
            }
        }
        let mut fs = Vec::new();
        let Some(x) = path(&p, &mut fs).map(str::to_string) else {
            return self.assign_replace(e, place, p, value, dest);
        };
        let fs: Vec<String> = fs.into_iter().map(str::to_string).collect();
        if !self.seg.flow.whole.contains(&x) && !self.seg.flow.open.contains_key(&x) {
            return unsupported(e.node, "an assignment to a field of a moved value");
        }
        let mut o = self.operand(value)?;
        if self.ended() {
            return Ok(());
        }
        if let c::Operand::Copy { p: q } | c::Operand::Move { p: q } = &o
            && root(q) == Some(x.as_str())
        {
            let ty = self.ty(value)?;
            let t = self.temp(ty.clone());
            self.write(c::Place::Loc { x: t.clone() }, c::RVal::Use { o });
            let tp = c::Place::Loc { x: t.clone() };
            o = if self.copy(&ty) {
                c::Operand::Copy { p: tp }
            } else {
                self.seg.flow.whole.remove(&t);
                c::Operand::Move { p: tp }
            };
        }
        // When the aggregate is still whole after evaluating the RHS,
        // replace just this field. Opening its parent would also require
        // exclusive access to every sibling (values.alias.exclusive).
        if self.seg.flow.whole.contains(&x) {
            return self.replace_operand(e, place, p, o, dest);
        }
        // Open the path down to the field's parent.
        let (last, inner) = fs.split_last().expect("a field place");
        let mut at = c::Place::Loc { x: x.clone() };
        let mut prefixes = vec![at.clone()];
        let mut unpacks = Vec::new();
        let old = {
            let mut open = self.seg.flow.open.get_mut(&x).expect("the root is open");
            for f in inner {
                at = c::Place::Field {
                    p: Box::new(at),
                    f: f.clone(),
                };
                prefixes.push(at.clone());
                let part = open.entry(f.clone()).or_insert_with(|| {
                    unpacks.push(at.clone());
                    Part::Open(Opened::new())
                });
                match part {
                    Part::Open(next) => open = next,
                    Part::Moved => {
                        return unsupported(e.node, "an assignment to a field of a moved value");
                    }
                }
            }
            open.remove(last)
        };
        for q in unpacks {
            self.push(Frame::Unpack { p: q });
        }
        // The old value ends; a field moved out has none.
        let ty = self.ty(place)?;
        self.end_for_assignment(&p, &ty, old)?;
        self.write_at(e.node, p, c::RVal::Use { o });
        // Close each place on the path whose fields are all whole again.
        for (depth, q) in prefixes.iter().enumerate().rev() {
            let mut open = match self.seg.flow.open.get_mut(&x) {
                Some(open) => open,
                None => break,
            };
            for f in &inner[..depth] {
                match open.get_mut(f) {
                    Some(Part::Open(next)) => open = next,
                    _ => unreachable!("the path was opened"),
                }
            }
            if !open.is_empty() || depth == 0 && self.tuples.contains(&x) {
                break;
            }
            self.push(Frame::Pack { p: q.clone() });
            if depth == 0 {
                self.seg.flow.open.remove(&x);
                self.seg.flow.whole.insert(x.clone());
            } else {
                let mut parent = self.seg.flow.open.get_mut(&x).expect("open");
                for f in &inner[..depth - 1] {
                    match parent.get_mut(f) {
                        Some(Part::Open(next)) => parent = next,
                        _ => unreachable!("the path was opened"),
                    }
                }
                parent.remove(&inner[depth - 1]);
            }
        }
        self.unit_into(dest);
        Ok(())
    }

    /// `p = value` where `p` is never moved out first: an element, a place
    /// under one, or a payload `case &mut` fixed. Core's `replace` writes
    /// the new value and yields the old one into a temporary, which then
    /// ends here, as Rust drops the old value at the assignment
    /// (`core.check.replace`).
    fn assign_replace(
        &mut self,
        e: &t::Expr,
        place: &t::Expr,
        p: c::Place,
        value: &t::Expr,
        dest: Dest,
    ) -> R<()> {
        let o = self.operand(value)?;
        if self.ended() {
            return Ok(());
        }
        self.replace_operand(e, place, p, o, dest)
    }

    fn replace_operand(
        &mut self,
        e: &t::Expr,
        place: &t::Expr,
        p: c::Place,
        o: c::Operand,
        dest: Dest,
    ) -> R<()> {
        let ty = self.ty(place)?;
        let old = self.temp(ty);
        // The place's root changes too: a join after this lists it.
        if let Some(x) = root(&p) {
            self.seg.written.insert(x.to_string());
        }
        self.write_at(
            e.node,
            c::Place::Loc { x: old.clone() },
            c::RVal::Replace { p, o },
        );
        self.drop_local(&old)?;
        self.unit_into(dest);
        Ok(())
    }

    /// Record a move out of `p` (`values.open.move`). A move of a field
    /// opens the owned local it is in, and each enclosing field, with
    /// `unpack` where it is whole. Anything else the move breaks, Core
    /// rejects; the flow then only stops tracking the local.
    fn moved(&mut self, node: t::NodeId, p: &c::Place) -> R<()> {
        let mut fs = Vec::new();
        let Some(x) = field_path(p, &mut fs).map(str::to_string) else {
            return unsupported(node, "moving out of this place");
        };
        // Access to an intact sibling remains valid. Only a move of
        // the open place itself would pass a hole as an owned value.
        let file = self.tys.d.file;
        let incomplete = |mut parts: &Opened| {
            let mut path = x.clone();
            for f in &fs {
                path.push('.');
                path.push_str(f);
            }
            while let Some((field, part)) = parts.first_key_value() {
                path.push('.');
                path.push_str(field);
                let Part::Open(inner) = part else { break };
                parts = inner;
            }
            Unsupported {
                node,
                construct: "moving a partially moved value",
                diagnostic: Some(SourceError {
                    file,
                    code: crate::codes::USED_OPEN.0,
                    message: "a field is still moved out when the whole value is needed",
                    help: format!(
                        "Restore `{path}` before using the whole value, or use a field that is still present."
                    ),
                }),
                internal: false,
            }
        };
        let Some((last, inner)) = fs.split_last() else {
            if let Some(parts) = self.seg.flow.open.get(&x)
                && !parts.is_empty()
            {
                return Err(incomplete(parts));
            }
            self.seg.flow.whole.remove(&x);
            self.seg.flow.open.remove(&x);
            return Ok(());
        };
        // an owned local, or a place lent to the body (a `&mut`
        // parameter) the flow tracks
        let tracked =
            |fx: &Self| fx.seg.flow.whole.contains(&x) || fx.seg.flow.open.contains_key(&x);
        if !self.owned.contains_key(&x) && !tracked(self) {
            return Ok(());
        }
        let mut at = c::Place::Loc { x: x.clone() };
        let mut unpacks = Vec::new();
        if self.seg.flow.whole.remove(&x) {
            self.seg.flow.open.insert(x.clone(), Opened::new());
            unpacks.push(at.clone());
        }
        let Some(mut open) = self.seg.flow.open.get_mut(&x) else {
            return Ok(());
        };
        for f in inner {
            at = c::Place::Field {
                p: Box::new(at),
                f: f.to_string(),
            };
            let part = open.entry(f.to_string()).or_insert_with(|| {
                unpacks.push(at.clone());
                Part::Open(Opened::new())
            });
            match part {
                Part::Open(next) => open = next,
                Part::Moved => return Ok(()),
            }
        }
        if let Some(Part::Open(parts)) = open.get(*last)
            && !parts.is_empty()
        {
            return Err(incomplete(parts));
        }
        open.insert(last.to_string(), Part::Moved);
        for p in unpacks {
            if self.partial_expansion && self.owned_array(&p)? {
                self.push(Frame::Destruct { p });
            } else {
                self.push(Frame::Unpack { p });
            }
        }
        Ok(())
    }

    fn owned_array(&mut self, p: &c::Place) -> R<bool> {
        let mut path = Vec::new();
        let Some(mut ty) = field_path(p, &mut path)
            .and_then(|x| self.owned.get(x))
            .cloned()
        else {
            return Ok(false);
        };
        for name in path {
            let Some((_, field)) = self.fields_of(&ty)?.into_iter().find(|(f, _)| f == name) else {
                return Ok(false);
            };
            ty = field;
        }
        Ok(matches!(ty, c::Ty::Array { .. }))
    }

    /// Open `p` (`values.open`): `unpack` it and each enclosing field
    /// that is whole, recording them open, every field of `p` whole. A
    /// place the flow does not track is only unpacked.
    fn open_place(&mut self, p: &c::Place) {
        let mut fs = Vec::new();
        let x = field_path(p, &mut fs).map(str::to_string);
        let Some(x) =
            x.filter(|x| self.seg.flow.whole.contains(x) || self.seg.flow.open.contains_key(x))
        else {
            self.push(Frame::Unpack { p: p.clone() });
            return;
        };
        let mut at = c::Place::Loc { x: x.clone() };
        let mut unpacks = Vec::new();
        if self.seg.flow.whole.remove(&x) {
            self.seg.flow.open.insert(x.clone(), Opened::new());
            unpacks.push(at.clone());
        }
        let mut open = self.seg.flow.open.get_mut(&x).expect("open");
        for f in fs {
            at = c::Place::Field {
                p: Box::new(at),
                f: f.to_string(),
            };
            let part = open.entry(f.to_string()).or_insert_with(|| {
                unpacks.push(at.clone());
                Part::Open(Opened::new())
            });
            match part {
                Part::Open(next) => open = next,
                // Core rejects opening what was moved out
                Part::Moved => break,
            }
        }
        for q in unpacks {
            self.push(Frame::Unpack { p: q });
        }
    }

    /// The drop of an enum value in `p` (`elab.table`, RFC 0034): a `case`
    /// that moves it in every arm, each arm binding the variant's whole
    /// runtime payload and dropping it as its locals end, then a join where
    /// the rest of the block goes on.
    fn drop_enum(&mut self, p: c::Place, e: &c::EnumDecl, sigma: &[(String, c::Ty)]) -> R<()> {
        // A nonplain union cannot be destroyed by testing a runtime
        // tag. When it has one empty alternative and no independent
        // obligations, consume it by an ordinary, proved SelectVal.
        if e.union && e.plain && e.drop.is_none() {
            let mut empty = e.variants.iter().filter(|(_, ts)| ts.is_empty());
            if let Some((v, _)) = empty.next()
                && empty.next().is_none()
            {
                let id = self.next_id;
                self.next_id += 1;
                let proof = self.id(&c::TmTree::Hole { id });
                let h = self.fresh("h");
                let node = match &p {
                    c::Place::Loc { x } => self
                        .names
                        .iter()
                        .position(|name| name == x)
                        .and_then(|i| self.locals.get(i))
                        .map_or(self.at, |l| l.node),
                    _ => self.at,
                };
                self.seg.frames.push((
                    node,
                    Frame::SelectVal {
                        implicit_drop: true,
                        o: c::Operand::Move { p },
                        v: v.clone(),
                        proof,
                        h,
                        binds: vec![],
                    },
                ));
                return Ok(());
            }
        }
        let j = self.fresh("j");
        let h = self.fresh("h");
        let base = self.seg.flow.clone();
        let depth = base.scope.len();
        let mut arms = Vec::new();
        let mut children = Vec::new();
        let mut arrivals = Vec::new();
        let mut written = BTreeSet::new();
        for (v, tys) in &e.variants {
            let xs: Vec<(String, c::Ty)> = tys
                .iter()
                .map(|t| (self.fresh("x"), t.subst_types(sigma)))
                .collect();
            let (s, a, w) = self.arm(depth, Exit::Jump(j.clone()), |fx| {
                for (x, t) in &xs {
                    fx.owned.insert(x.clone(), t.clone());
                    fx.seg.flow.scope.push(x.clone());
                    fx.seg.flow.whole.insert(x.clone());
                }
                Ok(())
            })?;
            // Every arm has a binder list, so every arm moves the value
            // (RFC 0034), `V()` included.
            let binds = xs.into_iter().map(|(x, _)| x).collect();
            arms.push((v.clone(), (Some(binds), s.0)));
            children.push(s.1);
            arrivals.extend(a);
            written.extend(w);
        }
        let case = c::Stmt::Case {
            o: c::Operand::Move { p },
            h,
            arms,
        };
        self.seg.written.extend(written.iter().cloned());
        if arrivals.is_empty() {
            self.end_with(case, children);
            return Ok(());
        }
        let (flow, listed) = self.merge(&base.scope, &arrivals, &written);
        let rest = (
            case,
            vec![Origin {
                implicit_drop: false,
                node: self.at,
                children,
            }],
        );
        let params = self.join_params(&j);
        self.push(Frame::Join {
            j,
            listed,
            params,
            rest,
        });
        self.seg.flow = flow;
        Ok(())
    }

    /// End every local declared after the first `depth`, latest first.
    fn end_to(&mut self, depth: usize) -> R<()> {
        let xs: Vec<String> = self.seg.flow.scope[depth..].to_vec();
        for x in xs.iter().rev() {
            self.end(x)?;
        }
        Ok(())
    }

    /// End the temporaries declared after the first `depth`.
    fn end_temps(&mut self, depth: usize) -> R<()> {
        let xs: Vec<String> = self.seg.flow.scope[depth..]
            .iter()
            .filter(|x| is_temp(x) && !self.alias_temps.contains(*x))
            .cloned()
            .collect();
        for x in xs.iter().rev() {
            self.end(x)?;
        }
        Ok(())
    }

    /// Run `f` on a path of its own that starts from the current flow and
    /// whose code ends by `exit` where it does not end itself. Gives the
    /// path's statement, the flow it arrives with, and what it writes.
    fn arm(
        &mut self,
        depth: usize,
        exit: Exit,
        f: impl FnOnce(&mut Self) -> R<()>,
    ) -> R<(Closed, Option<Flow>, BTreeSet<String>)> {
        let child = Seg::new(self.seg.flow.clone());
        let parent = mem::replace(&mut self.seg, child);
        // a kept binding assigned on the path is a proof the path's own
        // scope holds: past its end, the binding is the earlier proof
        let kept = self.kept_now();
        let r = f(self).and_then(|()| {
            if self.ended() {
                return Ok(None);
            }
            if let Exit::Jump(j) = &exit {
                if self.kept_now() != kept {
                    return unsupported(self.at, "a kept binding assigned on some paths to a join");
                }
                self.drop_doomed(j)?;
            }
            self.end_to(depth)?;
            let s = match exit {
                Exit::Jump(j) => self.jump(j)?,
                Exit::Continue(i) => c::Stmt::Continue {
                    l: self.loops[i].l.clone(),
                    args: self.loop_args(i)?,
                },
            };
            let flow = self.seg.flow.clone();
            self.end_with(s, vec![]);
            Ok(Some(flow))
        });
        for (h, x) in kept {
            self.names[h.0 as usize] = x;
        }
        let mut child = mem::replace(&mut self.seg, parent);
        let arrives = r?;
        let tail = child.tail.take().expect("an arm ends");
        Ok((close(child.frames, tail), arrives, child.written))
    }

    /// The owned locals of `scope`, not plain, that some of `arrivals` have
    /// whole and others moved-out.
    fn doomed_at(&self, scope: &[String], arrivals: &[Flow]) -> Vec<String> {
        scope
            .iter()
            .filter(|x| {
                self.owned.get(*x).is_some_and(|ty| !self.plain(ty))
                    && arrivals.iter().any(|a| a.whole.contains(*x))
                    && arrivals
                        .iter()
                        .any(|a| !a.whole.contains(*x) && !a.open.contains_key(*x))
            })
            .cloned()
            .collect()
    }

    /// Drop the locals doomed at `j` that this path has whole, each moved
    /// to a temporary that the drop then ends, so that every path reaches
    /// `j` with them moved-out.
    fn drop_doomed(&mut self, j: &str) -> R<()> {
        let Some(xs) = self.doomed.get(j).cloned() else {
            return Ok(());
        };
        for x in xs.iter().rev() {
            if !self.seg.flow.whole.contains(x) {
                continue;
            }
            let ty = self.owned[x].clone();
            let t = self.temp(ty);
            self.write(
                c::Place::Loc { x: t.clone() },
                c::RVal::Use {
                    o: c::Operand::Move {
                        p: c::Place::Loc { x: x.clone() },
                    },
                },
            );
            self.seg.flow.whole.remove(x);
            self.end(&t)?;
        }
        Ok(())
    }

    /// Run `paths`, which builds the paths to the join point `j` and gives
    /// the flows that arrive there, and run it again with the locals it
    /// finds doomed at `j` dropped on the paths that have them whole.
    fn with_drops<T>(
        &mut self,
        j: &str,
        scope: &[String],
        mut paths: impl FnMut(&mut Self) -> R<(T, Vec<Flow>)>,
    ) -> R<(T, Vec<Flow>)> {
        let fresh = self.fresh;
        let marks: Vec<(usize, usize)> = self
            .loops
            .iter()
            .map(|l| (l.conts.len(), l.breaks.len()))
            .collect();
        let (out, arrivals) = paths(self)?;
        let doomed = self.doomed_at(scope, &arrivals);
        if doomed.is_empty() {
            return Ok((out, arrivals));
        }
        self.fresh = fresh;
        for (l, (c, b)) in self.loops.iter_mut().zip(marks) {
            l.conts.truncate(c);
            l.breaks.truncate(b);
        }
        self.doomed.insert(j.to_string(), doomed);
        paths(self)
    }

    /// The flow after a join of `arrivals` over the locals `base`: those
    /// whole at every arrival, and those open the same way at each
    /// (`values.open.join`); with the whole ones written on the way, each
    /// with a fresh name for its value.
    fn merge(
        &mut self,
        base: &[String],
        arrivals: &[Flow],
        written: &BTreeSet<String>,
    ) -> (Flow, Vec<(String, String)>) {
        let flow = agree(base, arrivals);
        let listed = base
            .iter()
            .filter(|x| flow.whole.contains(*x) && written.contains(*x))
            .map(|x| (x.clone(), self.fresh("v")))
            .collect();
        (flow, listed)
    }

    // -- statements ---------------------------------------------------------

    fn stmt(&mut self, s: &t::Stmt) -> R<()> {
        let held = self.holds.len();
        self.stmt_inner(s)?;
        // a `let` that names places an accessor call yields holds the call
        // to the end of the block (`elab.accessor-extent`)
        if let t::Stmt::Let { pat, .. } = s
            && binds_alias(pat)
        {
            let level = self.level;
            let named: Vec<String> = self.holds.drain(held..).collect();
            // the flow follows what the body does to the places: a tuple's
            // components are its fields
            for h in &named {
                if self.tuples.contains(h) {
                    self.seg.flow.open.insert(h.clone(), Opened::new());
                } else {
                    self.seg.flow.whole.insert(h.clone());
                }
            }
            self.alias_holds
                .extend(named.into_iter().map(|h| (level, h)));
        }
        self.released(held)
    }

    /// Release, innermost first, every accessor call an alias names that
    /// was bound at block depth `level` or deeper, at an exit from those
    /// blocks. The holds stay listed: each block forgets its own at its end.
    fn release_aliases(&mut self, level: usize) {
        if self.ended() {
            return;
        }
        let xs: Vec<String> = self
            .alias_holds
            .iter()
            .filter(|(l, _)| *l >= level)
            .map(|(_, h)| h.clone())
            .collect();
        for x in xs.into_iter().rev() {
            self.seg.flow.whole.remove(&x);
            self.seg.flow.open.remove(&x);
            self.release_accessor(x);
        }
    }

    /// Every accessor call held since `depth` is released by now: a place
    /// an accessor yields is only read here, so far (`elab.accessor-extent`).
    fn released(&self, depth: usize) -> R<()> {
        if self.holds.len() > depth {
            return unsupported(
                self.at,
                "a place an accessor yields, used other than by a read",
            );
        }
        Ok(())
    }

    fn stmt_inner(&mut self, s: &t::Stmt) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        let depth = self.seg.flow.scope.len();
        self.at = match s {
            t::Stmt::Let { pat, .. } => pat.node,
            t::Stmt::Expr(e) => e.node,
            t::Stmt::Rewrite { from, .. } => from.node,
        };
        match s {
            t::Stmt::Let {
                pat,
                init: Some(e),
                els: None,
                name: None,
            } if self.tys.is_step_call(e) => self.step_call(e, Some(pat))?,
            t::Stmt::Expr(e) if self.tys.is_step_call(e) => self.step_call(e, None)?,
            t::Stmt::Let {
                pat:
                    t::Pat {
                        kind:
                            t::PatKind::Bind {
                                local, sub: None, ..
                            },
                        ..
                    },
                init: Some(e),
                els: None,
                name: None,
            } if e.role == t::Role::Proof => {
                let x = self.local(*local);
                self.fact(x, e)?;
                // a logical local of the body from here on
                self.contract.push(*local);
                self.kept.insert(*local, self.loops.len());
            }
            // `let before = snap!(p);`: a logical value of the body, defined
            // where it stands (`core.ctx`), from here on a logical local
            t::Stmt::Let {
                pat:
                    t::Pat {
                        kind:
                            t::PatKind::Bind {
                                local, sub: None, ..
                            },
                        node,
                        ty,
                    },
                init: Some(e),
                els: None,
                name: None,
            } if e.role == t::Role::Term => {
                // A saved model or snapshot is a read at this point in
                // the body. Distinguish an unavailable owned local from
                // a local that still has present fields.
                if let t::ExprKind::Model(place) | t::ExprKind::Snap(place) = &e.kind
                    && let Some(x) = logic::named_local(place).map(|id| self.local(id))
                    && self.owned.contains_key(&x)
                    && !self.seg.flow.whole.contains(&x)
                    && !self.seg.flow.open.contains_key(&x)
                {
                    return Err(Unsupported {
                        node: place.node,
                        construct: "capturing an unavailable value",
                        diagnostic: Some(SourceError {
                            file: self.tys.d.file,
                            code: crate::codes::USED_MOVED.0,
                            message: "this value is no longer available to read",
                            help: "Save its model or snapshot while it still holds a value.".into(),
                        }),
                        internal: false,
                    });
                }
                let c::Ty::Logical { ty } = self.tys.ty(self.st, *node, *ty)? else {
                    return unsupported(e.node, "a logical value of a run-time type");
                };
                // a snapshot of a struct, enum or tuple is of its shape
                let ty = match &ty {
                    c::LogicalTy::Ty { r#type } => match c::tree::tree(self.st, *r#type) {
                        c::TmTree::ShapeTy { s } => c::LogicalTy::Snap {
                            s: c::tree::shape_id(self.st, &s),
                        },
                        _ => ty,
                    },
                    _ => ty,
                };
                let x = self.local(*local);
                let value = self.logic_term(e)?;
                let value = self.id(&value);
                self.push(Frame::LetE {
                    x,
                    ty,
                    value,
                    implicit_drop: false,
                });
                self.contract.push(*local);
            }
            t::Stmt::Expr(e) if e.role == t::Role::Proof && !self.is_kept_assign(e) => {
                let x = self.fresh("fact");
                self.fact(x, e)?;
            }
            t::Stmt::Let {
                pat,
                init,
                els,
                name,
            } => {
                let t::PatKind::Bind {
                    local,
                    mode: t::BindMode::ByValue,
                    sub: None,
                } = &pat.kind
                else {
                    let Some(e) = init else {
                        return unsupported(pat.node, "a `let` pattern with no value");
                    };
                    self.let_pattern(pat, e, els.as_ref(), *name)?;
                    if !self.ended() {
                        self.end_temps(depth)?;
                    }
                    return Ok(());
                };
                let x = self.local(*local);
                let ty = self.tys.ty(self.st, pat.node, pat.ty)?;
                self.declare(x.clone(), ty);
                if let Some(e) = init {
                    if !self.locals[local.0 as usize].mutable
                        && matches!(self.tys.d.ty(pat.ty), t::Ty::Int(_))
                        && let Some(n) = self.known_integer(e)
                    {
                        self.integer_literals.insert(*local, n);
                    }
                    self.remember_pointers(*local, e);
                    self.expr_into(e, Dest::Place(c::Place::Loc { x }, pat.node))?;
                } else if !self.locals[local.0 as usize].mutable {
                    self.seg.flow.once.insert(x, false);
                }
            }
            t::Stmt::Expr(e) => self.expr_into(e, Dest::Discard)?,
            t::Stmt::Rewrite { from, to, proof } => {
                self.rewrite(from, to, proof.as_deref())?;
            }
        }
        if !self.ended() {
            self.end_temps(depth)?;
        }
        Ok(())
    }

    fn block(&mut self, b: &t::Block, dest: Dest) -> R<()> {
        let depth = self.seg.flow.scope.len();
        self.level += 1;
        let level = self.level;
        let r = (|| {
            let tail = self.statements(b)?;
            let held = self.holds.len();
            match &tail {
                Some(e) => self.expr_into(e, dest)?,
                None => self.unit_into(dest),
            }
            self.released(held)
        })();
        // the accessor calls aliases in this block name end here, after
        // the block's value is read and before its locals end
        self.release_aliases(level);
        self.alias_holds.retain(|(l, _)| *l < level);
        self.level -= 1;
        r?;
        self.end_rewrites(level);
        if !self.ended() {
            self.end_to(depth)?;
        }
        Ok(())
    }

    /// `rewrite t => u using h;` in a run-time body (`logic.rewrite`):
    /// the fact `$rewrite{n} : t = u`, by `h` or a hole for it, in force
    /// to the end of the enclosing block. The search proves each goal
    /// after it with the goal and the facts read along the rewrites in
    /// force, in the order written (`search::rewrites`).
    fn rewrite(&mut self, from: &t::Expr, to: &t::Expr, proof: Option<&t::Expr>) -> R<()> {
        let prop = matches!(self.tys.d.ty(from.ty), t::Ty::Prop);
        // propositions are rewritten along an equation of them; `<==>`
        // would need propositional extensionality, which Core lacks
        if prop
            && let Some(p) = proof
            && let t::Ty::Proof(q) = self.tys.d.ty(p.ty)
            && matches!(
                self.tys.d.term(*q).kind,
                t::ExprKind::LogicOp {
                    op: t::LogicOp::Iff,
                    ..
                }
            )
        {
            return unsupported(from.node, "a rewrite of a proposition along `<==>`");
        }
        let ty = self.tys.logical_type(from.node, from.ty)?;
        let t = self.logic_term(from)?;
        let u = self.logic_term(to)?;
        let h = match proof {
            Some(p) => self.logic_term(p)?,
            None => {
                let id = self.next_id;
                self.next_id += 1;
                c::TmTree::Hole { id }
            }
        };
        let x = self.fresh("rewrite");
        self.let_fact(x.clone(), &c::tree::eq(ty, t, u), &h);
        self.rewrites.push((self.level, x));
        Ok(())
    }

    /// The rewrites of the block at `level` end with it.
    fn end_rewrites(&mut self, level: usize) {
        while let Some((l, x)) = self.rewrites.last()
            && *l >= level
        {
            let x = format!("{x}.end");
            self.rewrites.pop();
            if !self.ended() {
                self.let_fact(x, &c::tree::c("True", &[]), &c::tree::c("True.intro", &[]));
            }
        }
    }

    fn unit_into(&mut self, dest: Dest) {
        if let (Dest::Place(p, at), false) = (dest, self.ended()) {
            let unit = c::RVal::Use {
                o: c::Operand::Const { c: c::Const::Unit },
            };
            self.write_at(at, p, unit);
        }
    }

    // -- expressions --------------------------------------------------------

    /// Elaborate `e` and put its value in `dest`.
    fn expr_into(&mut self, e: &t::Expr, dest: Dest) -> R<()> {
        let outer = mem::replace(&mut self.at, e.node);
        let r = self.expr_at(e, dest);
        self.at = outer;
        r
    }

    fn expr_at(&mut self, e: &t::Expr, dest: Dest) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        use t::ExprKind as K;
        // `h = e` for a kept proof binding `h` (`logic.kept`)
        if let K::Assign { place, value } = &e.kind
            && let K::Local(h) = place.kind
            && self.kept.contains_key(&h)
        {
            self.kept_assign(h, value)?;
            self.unit_into(dest);
            return Ok(());
        }
        if self.tys.is_step_call(e) {
            self.step_call(e, None)?;
            self.unit_into(dest);
            return Ok(());
        }
        if e.role != t::Role::Runtime {
            return unsupported(e.node, "a logical expression");
        }
        // `v # (p)` returning `v`: the entries go to the return
        if let K::Giving { value, entries } = &e.kind {
            self.giving = Some(entries.clone());
            return self.expr_into(value, dest);
        }
        // the place an accessor yields, where it is not chosen by a branch
        if matches!(dest, Dest::Yield)
            && !matches!(
                e.kind,
                K::Block(_) | K::If { .. } | K::IfLet { .. } | K::Match { .. } | K::Return(_)
            )
        {
            // what does not return, `unreachable(_)`, ends the path
            if self.ty(e)? == c::Ty::Never {
                return self.expr_into(e, Dest::Discard);
            }
            // a tuple of places, each yielded in its own mode
            // (`fn.accessor.one`)
            if let K::Tuple(parts) = &e.kind
                && self.places > 1
                && parts.len() == self.places
            {
                let held = self.holds.len();
                let mut ps = vec![];
                for part in parts {
                    ps.push(self.place(part)?);
                }
                self.yield_places(ps)?;
                self.holds.truncate(held);
                return Ok(());
            }
            let held = self.holds.len();
            let p = self.place(e)?;
            // a tuple of places another accessor yields: its components
            let ps = match &p {
                c::Place::Loc { x } if self.places > 1 && self.tuples.contains(x) => (0..self
                    .places)
                    .map(|i| c::Place::Field {
                        p: Box::new(p.clone()),
                        f: i.to_string(),
                    })
                    .collect(),
                _ => vec![p],
            };
            self.yield_places(ps)?;
            // the accessor calls the place is reached through stay held
            self.holds.truncate(held);
            return Ok(());
        }
        match &e.kind {
            K::Block(b) => self.block(b, dest),
            K::If {
                cond,
                then,
                els,
                name,
            } => self.if_(cond, then, els.as_deref(), *name, dest, None),
            K::IfLet {
                links,
                then,
                els,
                name,
            } => self.if_let(links, then, els.as_deref(), *name, dest),
            K::WhileLet {
                label,
                links,
                body,
                name,
                gives,
                els,
                else_entries,
            } => {
                // with an `else` block the loop has a value (`ops.loop.gives`)
                let into = if els.is_some() {
                    dest.clone()
                } else {
                    Dest::Discard
                };
                self.loop_(label, into, gives, |fx, i| {
                    let ce = ChainEnd::While {
                        body,
                        i,
                        name: *name,
                        els: els.as_ref(),
                        else_entries,
                    };
                    fx.condition_chain(links, &ce, &mut vec![])
                })?;
                if els.is_none() {
                    self.unit_into(dest);
                }
                Ok(())
            }
            K::For {
                label,
                head,
                iter,
                item,
                next,
                step,
                gives,
                body,
                els,
                else_entries,
                within,
            } => self.for_loop(
                ForLoop {
                    label,
                    head,
                    iter: *iter,
                    item: *item,
                    next,
                    step,
                    gives,
                    body,
                    els: els.as_ref(),
                    else_entries,
                    within: within.as_deref(),
                },
                dest,
            ),
            K::Loop { label, body, gives } => self.loop_(label, dest, gives, |fx, i| {
                fx.block(body, Dest::Discard)?;
                fx.continue_(i)
            }),
            K::While {
                label,
                cond,
                body,
                name,
                gives,
                els,
                else_entries,
            } => {
                let into = if els.is_some() {
                    dest.clone()
                } else {
                    Dest::Discard
                };
                self.loop_(label, into, gives, |fx, i| {
                    fx.while_body(i, cond, body, *name, els.as_ref(), else_entries)
                })?;
                if els.is_none() {
                    self.unit_into(dest);
                }
                Ok(())
            }
            K::Break {
                label,
                value,
                entries,
            } => {
                let i = self.loop_of(e.node, label)?;
                let dest = self.loops[i].dest.clone();
                if let Some(v) = value {
                    self.expr_into(v, dest)?;
                } else {
                    // A bare break also supplies the loop's result.
                    // Its destination can be the enclosing fn's return.
                    self.unit_into(dest);
                }
                if self.ended() {
                    return Ok(());
                }
                self.exit_loop(i, entries, e.node)
            }
            K::Continue { label } => {
                let i = self.loop_of(e.node, label)?;
                self.continue_(i)?;
                Ok(())
            }
            K::Return(Some(v)) if self.accessor => self.expr_into(v, Dest::Yield),
            K::Return(v) => {
                let o = match v {
                    Some(v) => self.operand(v)?,
                    None => c::Operand::Const { c: c::Const::Unit },
                };
                if !self.ended() {
                    let ty = match v {
                        Some(v) => Some(self.ty(v)?),
                        None => None,
                    };
                    self.ret(o, ty)?;
                }
                Ok(())
            }
            // `abort()` borrows the root permission `Abort` the function
            // holds in its `needs` (`ops.abort.authority`,
            // `core.check.abort`).
            K::Abort => {
                let held = self
                    .perms
                    .iter()
                    .find(|(_, ty)| self.tys.root_of(*ty) == Some(c::RootPerm::Abort));
                let Some((x, _)) = held else {
                    return unsupported(e.node, "aborting without the `Abort` permission");
                };
                let k = self.names[x.0 as usize].clone();
                if !self.ended() {
                    self.end_with(c::Stmt::Abort { k }, vec![]);
                }
                Ok(())
            }
            // A call of the language item "abort" is Core's `abort &k`
            // itself, `k` the permission its `needs` entry lends, so the
            // path ends here (`core.check.abort`).
            K::Call { callee, needs, .. }
                if self.tys.env.abort_fns.contains(&self.tys.path(callee.item)) =>
            {
                let entries = self.entries(e.node, needs, &[], vec![])?;
                let [c::LArg::Perm { k, .. }] = entries.as_slice() else {
                    return unsupported(e.node, "an `abort` call without one permission");
                };
                if !self.ended() {
                    self.end_with(c::Stmt::Abort { k: k.clone() }, vec![]);
                }
                Ok(())
            }
            // A call of the language item "unreachable" is Core's
            // `absurd p`: its proof of `False` ends the path
            // (`core.check.absurd`, `logic.unreachable`).
            K::Call { callee, args, .. }
                if self
                    .tys
                    .env
                    .unreachable_fns
                    .contains(&self.tys.path(callee.item)) =>
            {
                let [p] = args.as_slice() else {
                    return unsupported(e.node, "an `unreachable` call without one proof");
                };
                let t = self.logic_id(p)?;
                if !self.ended() {
                    self.end_with(c::Stmt::Absurd { t }, vec![]);
                }
                Ok(())
            }
            K::Match { scrutinee, arms } => self.match_(scrutinee, arms, dest),
            K::Matches {
                scrutinee,
                pat,
                guard,
            } => self.matches_(e, scrutinee, pat, guard.as_deref(), dest),
            K::Assign { place, value } if self.holds_accessor(place) => {
                self.assign_through_accessor(e, place, value, dest)
            }
            K::Assign { place, value } => {
                let p = self.place(place)?;
                let x = match &p {
                    c::Place::Loc { x } => {
                        if let Some(written) = self.seg.flow.once.get_mut(x) {
                            if *written {
                                return Err(Unsupported {
                                    node: place.node,
                                    construct: "a second assignment to an immutable local",
                                    diagnostic: Some(SourceError {
                                        file: self.tys.d.file,
                                        code: 302,
                                        message: "an immutable local may already have been assigned",
                                        help: "Assign it once on each path, or declare it with `let mut`.".into(),
                                    }),
                                    internal: false,
                                });
                            }
                            *written = true;
                        }
                        x
                    }
                    _ => return self.assign_field(e, place, p, value, dest),
                };
                if !self.seg.flow.whole.contains(x) && !self.seg.flow.open.contains_key(x) {
                    self.expr_into(value, Dest::Place(p, e.node))?;
                } else {
                    // `elab.overwrite`: the new value first, then the old
                    // one ends, then the place is initialized.
                    let mut o = self.operand(value)?;
                    if self.ended() {
                        return Ok(());
                    }
                    if let c::Operand::Copy { p: q } | c::Operand::Move { p: q } = &o
                        && root(q) == root(&p)
                    {
                        let ty = self.ty(value)?;
                        let t = self.temp(ty.clone());
                        self.write(c::Place::Loc { x: t.clone() }, c::RVal::Use { o });
                        let tp = c::Place::Loc { x: t.clone() };
                        o = if self.copy(&ty) {
                            c::Operand::Copy { p: tp }
                        } else {
                            self.seg.flow.whole.remove(&t);
                            c::Operand::Move { p: tp }
                        };
                    }
                    let ty = self.ty(place)?;
                    // A move in the RHS can itself open the destination
                    // or consume it entirely. Consult the state afterwards.
                    let old = self.seg.flow.open.remove(x).map(Part::Open);
                    if old.is_some() || self.seg.flow.whole.contains(x) {
                        self.end_for_assignment(&p, &ty, old)?;
                    }
                    self.write_at(e.node, p, c::RVal::Use { o });
                }
                self.unit_into(dest);
                Ok(())
            }
            _ => {
                let held = self.holds.len();
                let r = self.rval(e)?;
                if self.ended() {
                    return Ok(());
                }
                match dest {
                    Dest::Yield => return unsupported(e.node, "a value where a place is yielded"),
                    Dest::Place(p, at) => self.write_at(at, p, r),
                    Dest::Discard => {
                        let effect = !matches!(
                            r,
                            c::RVal::Use {
                                o: c::Operand::Const { .. } | c::Operand::Copy { .. }
                            }
                        );
                        if effect {
                            let ty = self.ty(e)?;
                            let x = self.temp(ty);
                            self.write(c::Place::Loc { x }, r);
                        }
                    }
                }
                if matches!(e.kind, K::Call { .. } | K::CallPtr { .. } | K::Len { .. }) {
                    self.release_since(held);
                }
                Ok(())
            }
        }
    }

    /// Go back to the head of loop `i`, where the path has not ended.
    fn continue_(&mut self, i: usize) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        self.release_aliases(self.loops[i].level + 1);
        self.end_to(self.loops[i].depth)?;
        let args = self.loop_args(i)?;
        self.loops[i].conts.push(self.seg.flow.clone());
        let l = self.loops[i].l.clone();
        self.end_with(c::Stmt::Continue { l, args }, vec![]);
        Ok(())
    }

    /// The exit of loop `i` where its condition is false: `h` of
    /// `while h: c` proves `!c` there, and the `else` block gives the
    /// loop's value (`ops.loop.named`, `ops.loop.gives`).
    fn false_exit(
        &mut self,
        i: usize,
        name: Option<(t::LocalId, t::NodeId)>,
        els: Option<&t::Block>,
        entries: &[t::Entry],
    ) -> R<()> {
        if let Some((h, at)) = name {
            self.named_fact(h, at, false)?;
        }
        // the block's scope ends with the loop's, after its tail's entries
        // are made where they can name the block's proofs
        if let Some(b) = els {
            let dest = self.loops[i].dest.clone();
            let tail = self.statements(b)?;
            match &tail {
                Some(e) => self.expr_into(e, dest)?,
                None => self.unit_into(dest),
            }
            if self.ended() {
                return Ok(());
            }
        }
        self.exit_loop(i, entries, self.at)
    }

    /// Leave loop `i` with its `gives` entries: those written, or holes
    /// the search fills where the exit stands, before its temporaries end.
    fn exit_loop(&mut self, i: usize, entries: &[t::Entry], at: t::NodeId) -> R<()> {
        let gives = self.loops[i].gives.clone();
        if !entries.is_empty() && entries.len() != gives.len() {
            return unsupported(at, "a `break` with the wrong number of entries");
        }
        let mut args = vec![];
        for (k, p) in gives.into_iter().enumerate() {
            let t = match entries.get(k) {
                Some(t::Entry::Given(p)) => self.logic_term(p)?,
                Some(t::Entry::Perm { .. }) => {
                    return unsupported(at, "a permission passed to a loop's exit");
                }
                Some(t::Entry::Hole) | None => {
                    let r#type = self.logic_term(self.tys.d.term(p))?;
                    let id = self.next_id;
                    self.next_id += 1;
                    let x = self.fresh("q");
                    self.let_fact(x.clone(), &r#type, &c::TmTree::Hole { id });
                    c::TmTree::Var { x }
                }
            };
            let t = self.id(&t);
            args.push(c::LArg::Term { t });
        }
        for x in self.kept_names(i) {
            let t = self.id(&c::TmTree::Var { x });
            args.push(c::LArg::Term { t });
        }
        self.release_aliases(self.loops[i].level + 1);
        self.end_to(self.loops[i].depth)?;
        let l = self.loops[i].l.clone();
        self.jump_records(&format!("{l}.exit"), &mut args)?;
        self.loops[i].breaks.push(self.seg.flow.clone());
        self.end_with(c::Stmt::Break { l, args }, vec![]);
        Ok(())
    }

    fn loop_of(&self, node: t::NodeId, label: &Option<String>) -> R<usize> {
        let found = self
            .loops
            .iter()
            .rposition(|cx| label.is_none() || cx.label == *label);
        match found {
            Some(i) => Ok(i),
            None => unsupported(node, "a `break` or `continue` outside a loop"),
        }
    }

    fn if_(
        &mut self,
        cond: &t::Expr,
        then: &t::Block,
        els: Option<&t::Expr>,
        name: Option<t::LocalId>,
        dest: Dest,
        repair: Option<&repair::Repack<'_>>,
    ) -> R<()> {
        if let t::ExprKind::Matches {
            scrutinee,
            pat,
            guard,
        } = &cond.kind
        {
            return self.if_matches(scrutinee, pat, guard.as_deref(), then, els, name, dest);
        }
        if name.is_none()
            && let Some(split) = short_circuit(cond, then, els)
        {
            let (first, then, els) = split;
            return self.if_(first, &then, els.as_ref(), None, dest, repair);
        }
        let o = self.operand(cond)?;
        if self.ended() {
            return Ok(());
        }
        // `if h: c` (`ops.match.named`): `h` proves `c` in `then` and `!c`
        // after it, each a fact whose proof the search finds there
        let named = match name {
            Some(h) => {
                let t::Ty::Proof(p) = self.tys.d.ty(self.f_local_ty(h)) else {
                    return unsupported(cond.node, "a named branch of this type");
                };
                let prop = self.logic_term(self.tys.d.term(*p))?;
                self.contract.push(h);
                Some((self.local(h), prop))
            }
            None => None,
        };
        let name_fact = |fx: &mut Self, holds: bool| {
            if let Some((x, prop)) = &named {
                let id = fx.next_id;
                fx.next_id += 1;
                let r#type = if holds {
                    prop.clone()
                } else {
                    c::tree::not_prop(prop.clone())
                };
                fx.let_fact(x.clone(), &r#type, &c::TmTree::Hole { id });
            }
        };
        let j = self.fresh("j");
        let h = self.fresh("h");
        self.result_join(&j, &dest);
        let base = self.seg.flow.clone();
        let depth = base.scope.len();
        let (((s1, w1), (s2, w2)), arrivals) = self.with_drops(&j, &base.scope, |fx| {
            let (s1, a1, w1) = fx.arm(depth, Exit::Jump(j.clone()), |fx| {
                name_fact(fx, true);
                fx.block(then, dest.clone())?;
                if let Some(restore) = repair {
                    fx.repack(restore)?;
                }
                Ok(())
            })?;
            let (s2, a2, w2) = fx.arm(depth, Exit::Jump(j.clone()), |fx| {
                name_fact(fx, false);
                match els {
                    Some(e) => fx.expr_into(e, dest.clone()),
                    None => {
                        fx.unit_into(dest.clone());
                        Ok(())
                    }
                }?;
                if let Some(restore) = repair {
                    fx.repack(restore)?;
                }
                Ok(())
            })?;
            Ok((((s1, w1), (s2, w2)), a1.into_iter().chain(a2).collect()))
        })?;
        let case = c::Stmt::Case {
            o,
            h,
            arms: vec![
                ("true".into(), (None, s1.0)),
                ("false".into(), (None, s2.0)),
            ],
        };
        let children = vec![s1.1, s2.1];
        let written: BTreeSet<String> = w1.union(&w2).cloned().collect();
        self.seg.written.extend(written.iter().cloned());
        if arrivals.is_empty() {
            self.end_with(case, children);
            return Ok(());
        }
        let (flow, listed) = self.merge(&base.scope, &arrivals, &written);
        let rest = (
            case,
            vec![Origin {
                implicit_drop: false,
                node: self.at,
                children,
            }],
        );
        let params = self.join_params(&j);
        self.push(Frame::Join {
            j,
            listed,
            params,
            rest,
        });
        self.seg.flow = flow;
        Ok(())
    }

    /// A loop whose body `body` builds, on the path of the loop's own:
    /// the locals whole at its head are found by running it again until
    /// the arrivals agree with what it assumed.
    /// `for x in e { b }` is `let mut it = e;` then a loop whose every pass
    /// calls `it.next()` and runs `b` when it gives `Some(x)` (`ops.for.iter`);
    /// the place form `&mut it` steps `it` itself (`ops.for.place`). The loop
    /// knows where `it` has been from where it started: `within(it₁, it)`,
    /// made by `within_start(it₁)` before the loop and carried round, each
    /// pass making the next by `within_step` after its call of `next`
    /// (`gen.std.iter.within`).
    fn for_loop(&mut self, f: ForLoop<'_>, dest: Dest) -> R<()> {
        let depth = self.seg.flow.scope.len();
        let (node, ty) = (f.head.node, f.head.ty);
        let it = match f.iter {
            Some(it) => {
                let x = self.local(it);
                let core_ty = self.tys.ty(self.st, node, ty)?;
                self.declare(x.clone(), core_ty);
                self.expr_into(f.head, Dest::Place(c::Place::Loc { x: x.clone() }, node))?;
                if self.ended() {
                    return Ok(());
                }
                Some(x)
            }
            None => match self.place(f.head)? {
                c::Place::Loc { x } => Some(x),
                _ => None,
            },
        };
        // it₁, `within(it₁, it₁)` and the functions the passes apply
        let mut facts = None;
        let mut carried = None;
        if let Some(wi) = f.within {
            let Some(it) = &it else {
                return unsupported(node, "a `for` loop stepping a place that is not a local");
            };
            // a run-time body is in no trait member's signature
            let within = self.tys.member_fn(node, &wi.within, None)?;
            let start = self.tys.member_fn(node, &wi.start, None)?;
            let step = self.tys.member_fn(node, &wi.step, None)?;
            let model_ty = self.tys.model_type(node, ty)?;
            // it₁: the model of the iterator's value before the loop, named
            // once by a `let` that keeps its value (`core.ctx`), so that
            // every pass's `within` speaks of the same origin and proofs
            // in the body see what it was
            let now = self.now(it);
            let entry = self.tys.model_at(node, ty, now)?;
            let origin = self.fresh("origin");
            self.let_fact(origin.clone(), &model_ty, &entry);
            let at_origin = || c::TmTree::Var { x: origin.clone() };
            // `within_start(it₁)`, at the type its signature states: an
            // implementation restates it with `within` unfolded
            // (`gen.trait.contract.restate`), which is what proofs see
            let w0 = self.fresh("within");
            let start = c::tree::apps(start, vec![at_origin()]);
            let stated = self
                .tys
                .call_result("", &start)
                .unwrap_or_else(|| c::tree::apps(within.clone(), vec![at_origin(), at_origin()]));
            self.let_fact(w0.clone(), &stated, &start);
            // the iterator's value at the loop's head, which each pass
            // steps from
            let head = self.fresh("v");
            let param = match wi.w {
                Some(w) => {
                    if !self.contract.contains(&w) {
                        self.contract.push(w);
                    }
                    self.local(w)
                }
                None => self.fresh("within"),
            };
            if let Some(st) = wi.st
                && !self.contract.contains(&st)
            {
                self.contract.push(st);
            }
            carried = Some(Carried {
                origin: origin.clone(),
                param: param.clone(),
                within: within.clone(),
                local: it.clone(),
                head: head.clone(),
                node,
                ty,
                init: c::TmTree::Var { x: w0 },
            });
            facts = Some(PassFacts {
                it: it.clone(),
                origin,
                within,
                step,
                head,
                param,
                st: wi.st,
            });
        }
        let into = if f.els.is_some() {
            dest.clone()
        } else {
            Dest::Discard
        };
        self.loop_carrying(f.label, into, f.gives, carried, |fx, i| {
            fx.for_pass(&f, facts.as_ref(), i)
        })?;
        if f.els.is_none() {
            self.unit_into(dest);
        }
        if !self.ended() {
            self.end_to(depth)?;
        }
        Ok(())
    }

    /// One pass of a `for` loop: it₀, `item = it.next()` with the step its
    /// `gives` proves, `within(it₁, it)` by `within_step`, then the body on
    /// `Some(x)` and the `else` block on `None`.
    fn for_pass(&mut self, f: &ForLoop<'_>, facts: Option<&PassFacts>, i: usize) -> R<()> {
        let (node, ty) = (f.head.node, f.head.ty);
        // it₀: the iterator's value at the head, which the head names
        let before = match facts {
            Some(p) => {
                let at = c::TmTree::Var { x: p.head.clone() };
                Some(self.tys.model_at(node, ty, at)?)
            }
            None => None,
        };
        let x = self.local(f.item);
        let item_ty = self.tys.ty(self.st, f.next.node, f.next.ty)?;
        self.declare(x.clone(), item_ty);
        let mut rv = self.rval(f.next)?;
        let mut step_proof = None;
        if let c::RVal::Call { binds, .. } = &mut rv {
            if let (Some(st), Some(b)) = (facts.and_then(|p| p.st), binds.first_mut()) {
                *b = self.names[st.0 as usize].clone();
            }
            step_proof = binds.first().cloned();
        }
        self.write_at(f.next.node, c::Place::Loc { x: x.clone() }, rv);
        if self.ended() {
            return Ok(());
        }
        if let (Some(p), Some(before)) = (facts, before) {
            let Some(st) = step_proof else {
                return unsupported(f.next.node, "an iterator whose `next` gives no step");
            };
            let now = self.now(&p.it);
            let after = self.tys.model_at(node, ty, now)?;
            let now = self.now(&p.it);
            let after_again = self.tys.model_at(node, ty, now)?;
            let now = self.now(&x);
            let item = self.tys.model_at(f.next.node, f.next.ty, now)?;
            let w = self.fresh("within");
            let origin = c::TmTree::Var {
                x: p.origin.clone(),
            };
            // at the type `within_step`'s signature states, as `within_start`
            let step = c::tree::apps(
                p.step.clone(),
                vec![
                    origin.clone(),
                    before,
                    item,
                    after_again,
                    c::TmTree::Var { x: p.param.clone() },
                    c::TmTree::Var { x: st },
                ],
            );
            let stated = self
                .tys
                .call_result("", &step)
                .unwrap_or_else(|| c::tree::apps(p.within.clone(), vec![origin, after]));
            self.let_fact(w.clone(), &stated, &step);
            self.loops[i].carry = vec![w];
        }
        let ce = ChainEnd::While {
            body: f.body,
            i,
            name: None,
            els: f.els,
            else_entries: f.else_entries,
        };
        self.condition_chain(std::slice::from_ref(f.step), &ce, &mut vec![])
    }

    /// A term for the value `x` holds here, which the checker reads.
    fn now(&mut self, x: &str) -> c::TmTree {
        let id = self.next_id;
        self.next_id += 1;
        c::TmTree::Now {
            id,
            x: x.to_string(),
        }
    }

    fn loop_(
        &mut self,
        label: &Option<String>,
        dest: Dest,
        gives: &[t::LoopGive],
        body: impl Fn(&mut Self, usize) -> R<()>,
    ) -> R<()> {
        self.loop_carrying(label, dest, gives, None, body)
    }

    fn loop_carrying(
        &mut self,
        label: &Option<String>,
        dest: Dest,
        gives: &[t::LoopGive],
        carried: Option<Carried>,
        body: impl Fn(&mut Self, usize) -> R<()>,
    ) -> R<()> {
        // what the loop gives: its exit's parameters, which the code after
        // it knows, by the names a `let` binds or fresh ones
        // (`ops.loop.gives`)
        let mut gives_params = vec![];
        let mut gives_terms = vec![];
        for g in gives {
            let t::Ty::Proof(p) = self.tys.d.ty(g.ty) else {
                return unsupported(self.at, "a loop that gives this");
            };
            gives_terms.push(*p);
            let r#type = self.logic_term(self.tys.d.term(*p))?;
            let x = match g.local {
                Some(h) => {
                    if !self.contract.contains(&h) {
                        self.contract.push(h);
                    }
                    self.local(h)
                }
                None => self.fresh("e"),
            };
            gives_params.push((x, r#type));
        }
        let l = self.fresh("l");
        let base = self.seg.flow.clone();
        let fresh = self.fresh;
        let mut record_inits = vec![];
        self.jump_records(&l, &mut record_inits)?;
        let mut head = self.seg.flow.clone();
        // the proofs of the kept bindings on entry: the body is run again
        // with a parameter for each kept binding it is found to assign
        let names = self.names.clone();
        let mut kept: Vec<t::LocalId> = vec![];
        let (stmt, cx, written, kept_params) = loop {
            self.fresh = fresh;
            self.names = names.clone();
            self.loops.push(LoopCx {
                label: label.clone(),
                l: l.clone(),
                dest: dest.clone(),
                depth: base.scope.len(),
                level: self.level,
                conts: vec![],
                breaks: vec![],
                gives: gives_terms.clone(),
                carry: vec![],
                kept: kept.clone(),
                kept_written: BTreeSet::new(),
            });
            let i = self.loops.len() - 1;
            let child = Seg::new(head.clone());
            let parent = mem::replace(&mut self.seg, child);
            // each kept binding at the head: a parameter proving its
            // template at the head's values
            let mut params = vec![];
            let r = kept
                .iter()
                .try_for_each(|h| {
                    let r#type = self.declared_prop(*h)?;
                    let r#type = self.id(&r#type);
                    let x = self.fresh(&self.local(*h));
                    params.push((x.clone(), c::LogicalTy::Ty { r#type }));
                    self.names[h.0 as usize] = x;
                    Ok(())
                })
                .and_then(|()| body(self, i));
            let mut child = mem::replace(&mut self.seg, parent);
            let cx = self.loops.pop().expect("the loop's context");
            r?;
            let mut seen = vec![head.clone()];
            seen.extend(cx.conts.iter().cloned());
            let next = agree(&base.scope, &seen);
            let more: Vec<t::LocalId> = cx
                .kept_written
                .iter()
                .filter(|h| !kept.contains(h))
                .copied()
                .collect();
            if next == head && more.is_empty() {
                let tail = child.tail.take().expect("a loop body ends");
                break (close(child.frames, tail), cx, child.written, params);
            }
            kept.extend(more);
            head = next;
        };
        // the loop enters with each kept binding's proof before it; after
        // it, each is its exit's parameter
        let kept_inits: Vec<c::LArg> = kept
            .iter()
            .map(|h| c::LArg::Term {
                t: c::tree::id(
                    self.st,
                    &c::TmTree::Var {
                        x: names[h.0 as usize].clone(),
                    },
                ),
            })
            .collect();
        self.names = names;
        let mut kept_exit = vec![];
        if !cx.breaks.is_empty() {
            for h in &kept {
                let r#type = self.declared_prop(*h)?;
                let x = self.fresh(&self.local(*h));
                kept_exit.push((x.clone(), r#type));
                self.names[h.0 as usize] = x;
            }
        }
        self.seg.written.extend(written.iter().cloned());
        // the carried iterator's value at the head has the name its
        // passes already use
        let listed: Vec<(String, String)> = base
            .scope
            .iter()
            .filter(|x| head.whole.contains(*x) && written.contains(*x))
            .map(|x| match &carried {
                Some(cr) if *x == cr.local => (x.clone(), cr.head.clone()),
                _ => (x.clone(), self.fresh("v")),
            })
            .collect();
        let (flow, exit_listed) = self.merge(&base.scope, &cx.breaks, &written);
        // No `break` leaves the loop, so its exit takes a proof of `False`
        // that nothing can give, and the code after it is that dead end.
        let never = cx.breaks.is_empty().then(|| self.fresh("never"));
        let mut exit_params: Vec<_> = gives_params
            .into_iter()
            .chain(kept_exit)
            .chain(never.iter().map(|z| {
                let r#type = c::TmTree::Const {
                    name: "False".into(),
                    levels: vec![],
                };
                (z.clone(), r#type)
            }))
            .map(|(x, r#type)| {
                let r#type = c::tree::id(self.st, &r#type);
                (x, c::LogicalTy::Ty { r#type })
            })
            .collect();
        // the carried proof's proposition, at the head's value of its local
        // the origin, then `within(origin, it)` at the head's value of the
        // iterator
        let (mut params, mut inits) = match carried {
            Some(cr) => {
                if !listed.iter().any(|(x, _)| *x == cr.local) {
                    return unsupported(cr.node, "a loop that does not step its iterator");
                }
                let m = self
                    .tys
                    .model_at(cr.node, cr.ty, c::TmTree::Var { x: cr.head })?;
                let origin = c::TmTree::Var {
                    x: cr.origin.clone(),
                };
                let within = self.id(&c::tree::apps(cr.within, vec![origin, m]));
                let init = self.id(&cr.init);
                (
                    vec![(cr.param, c::LogicalTy::Ty { r#type: within })],
                    vec![c::LArg::Term { t: init }],
                )
            }
            None => (vec![], vec![]),
        };
        params.extend(kept_params);
        inits.extend(kept_inits);
        params.extend(self.join_params(&l));
        inits.extend(record_inits);
        exit_params.extend(self.join_params(&format!("{l}.exit")));
        self.push(Frame::Loop {
            l,
            listed,
            exit_listed,
            exit_params,
            params,
            inits,
            body: stmt,
        });
        self.seg.flow = flow;
        if let Some(z) = never {
            let t = self.id(&c::TmTree::Var { x: z });
            self.end_with(c::Stmt::Absurd { t }, vec![]);
        }
        Ok(())
    }

    /// `while c { b } else { e }` is `loop { if c { b } else { e; break } }`;
    /// `while h: c` names `c` in `b` and `!c` in `e` (`ops.loop.named`).
    fn while_body(
        &mut self,
        i: usize,
        cond: &t::Expr,
        body: &t::Block,
        name: Option<t::LocalId>,
        els: Option<&t::Block>,
        else_entries: &[t::Entry],
    ) -> R<()> {
        let o = self.operand(cond)?;
        if self.ended() {
            return Ok(());
        }
        let depth = self.loops[i].depth;
        let at = cond.node;
        let (s1, a1, w1) = self.arm(depth, Exit::Continue(i), |fx| {
            if let Some(h) = name {
                fx.named_fact(h, at, true)?;
            }
            fx.block(body, Dest::Discard)
        })?;
        self.seg.written.extend(w1);
        if let Some(a) = a1 {
            self.loops[i].conts.push(a);
        }
        let mut exit = Seg::new(self.seg.flow.clone());
        mem::swap(&mut self.seg, &mut exit);
        let r = self.false_exit(i, name.map(|h| (h, at)), els, else_entries);
        mem::swap(&mut self.seg, &mut exit);
        r?;
        self.seg.written.extend(exit.written.iter().cloned());
        let tail = exit.tail.take().expect("a loop's exit ends");
        let s2 = close(exit.frames, tail);
        let h = self.fresh("h");
        let case = c::Stmt::Case {
            o,
            h,
            arms: vec![
                ("true".into(), (None, s1.0)),
                ("false".into(), (None, s2.0)),
            ],
        };
        self.end_with(case, vec![s1.1, s2.1]);
        Ok(())
    }

    /// A value that needs no statement of its own, or a temporary that
    /// holds it.
    fn operand(&mut self, e: &t::Expr) -> R<c::Operand> {
        use t::ExprKind as K;
        match &e.kind {
            // `v # (p)` returning `v`: the entries go to the return
            K::Giving { value, entries } => {
                self.giving = Some(entries.clone());
                self.operand(value)
            }
            K::Lit(lit) => Ok(c::Operand::Const {
                c: self.lit(e, lit)?,
            }),
            K::Use { mode, place } if self.holds_accessor(place) => self.read_held(e, *mode, place),
            K::Use { mode, place } => {
                let p = self.place(place)?;
                Ok(match mode {
                    t::UseMode::Copy => c::Operand::Copy { p },
                    t::UseMode::Move => {
                        let p = if self.partial_expansion {
                            consumed_array_path(p)
                        } else {
                            p
                        };
                        self.moved(e.node, &p)?;
                        c::Operand::Move { p }
                    }
                })
            }
            K::FnItem(callee) => {
                let f = self.target(e.node, callee)?;
                match f.callee {
                    c::Callee::Fn { g } => Ok(c::Operand::FnAddr {
                        g,
                        types: f.types,
                        indices: f.indices,
                    }),
                    c::Callee::Member { .. } => {
                        unsupported(e.node, "a trait member as a function value")
                    }
                }
            }
            _ => {
                let ty = self.ty(e)?;
                if ty == c::Ty::Never {
                    // It does not end, so its value is never read.
                    self.expr_into(e, Dest::Discard)?;
                    return Ok(c::Operand::Const { c: c::Const::Unit });
                }
                let copy = self.copy(&ty);
                let x = self.temp(ty);
                let p = c::Place::Loc { x: x.clone() };
                self.expr_into(e, Dest::Place(p.clone(), e.node))?;
                Ok(if copy {
                    c::Operand::Copy { p }
                } else {
                    self.seg.flow.whole.remove(&x);
                    c::Operand::Move { p }
                })
            }
        }
    }

    /// The body's tail `e`, a form with arms, into a temporary whose joins
    /// carry the `gives` (`Body::join_proofs`), so that each arm proves
    /// them with its own facts.
    fn result_operand(&mut self, e: &t::Expr) -> R<c::Operand> {
        let ty = self.ty(e)?;
        if ty == c::Ty::Never {
            return self.operand(e);
        }
        let copy = self.copy(&ty);
        let x = self.temp(ty);
        self.result_temp = Some(x.clone());
        let p = c::Place::Loc { x: x.clone() };
        self.expr_into(e, Dest::Place(p.clone(), e.node))?;
        Ok(if copy {
            c::Operand::Copy { p }
        } else {
            self.seg.flow.whole.remove(&x);
            c::Operand::Move { p }
        })
    }

    /// Where `dest` is the body's result, make the join point `j` carry
    /// the `gives` at the result's value there.
    fn result_join(&mut self, j: &str, dest: &Dest) {
        let (Dest::Place(c::Place::Loc { x }, _), Some(r), Some(rg)) =
            (dest, &self.result_temp, &self.result_gives)
        else {
            return;
        };
        if x != r {
            return;
        }
        let ResultGives { values, gives } = rg.clone();
        let mut params = vec![];
        let mut named = vec![];
        for (g, a) in gives {
            // each value is the content of its local at the jump
            let mut subst: Vec<(String, c::Tm)> = vec![];
            for (v, local) in values.iter() {
                let id = self.next_id;
                self.next_id += 1;
                let x = if local.is_empty() { x } else { local };
                let now = self.id(&c::TmTree::Now { id, x: x.clone() });
                subst.push((v.clone(), now));
            }
            subst.extend(named.iter().cloned());
            let y = self.fresh("gives");
            params.push((y.clone(), a.subst(self.st, &subst)));
            let v = self.id(&c::TmTree::Var { x: y });
            named.push((g, v));
        }
        self.join_proofs.insert(j.to_string(), params);
    }

    /// A jump to `j`, with a hole for each proof it carries.
    fn jump(&mut self, j: String) -> R<c::Stmt> {
        let n = self.join_proofs.get(&j).map_or(0, Vec::len);
        let mut args = (0..n)
            .map(|_| {
                let id = self.next_id;
                self.next_id += 1;
                c::LArg::Term {
                    t: c::tree::id(self.st, &c::TmTree::Hole { id }),
                }
            })
            .collect();
        self.jump_records(&j, &mut args)?;
        Ok(c::Stmt::Jump { j, args })
    }

    fn operands(&mut self, es: &[t::Expr]) -> R<Vec<c::Operand>> {
        es.iter().map(|e| self.operand(e)).collect()
    }

    fn lit(&mut self, e: &t::Expr, lit: &t::Lit) -> R<c::Const> {
        Ok(match lit {
            t::Lit::Int(digits) => {
                let c::Ty::Int {
                    width,
                    signed,
                    size,
                } = self.ty(e)?
                else {
                    return unsupported(e.node, "a non-integer numeric literal");
                };
                let Ok(value) = digits.parse::<c::Integer>() else {
                    return unsupported(e.node, "an integer literal beyond 128 bits");
                };
                c::Const::Int {
                    value,
                    width,
                    signed,
                    size,
                }
            }
            t::Lit::Bool(b) => c::Const::Bool { value: *b },
            t::Lit::Char(scalar) => c::Const::Char { scalar: *scalar },
            t::Lit::Unit => c::Const::Unit,
            t::Lit::Float(_) => return unsupported(e.node, "a floating-point literal"),
            t::Lit::Str(_) => return unsupported(e.node, "a string literal"),
        })
    }

    /// The place `e` names; a value that is not a place is put in a
    /// temporary first.
    fn place(&mut self, e: &t::Expr) -> R<c::Place> {
        use t::ExprKind as K;
        match &e.kind {
            K::Call {
                callee,
                args,
                needs,
            } if self.tys.env.accessors.contains(&self.tys.path(callee.item)) => {
                self.hold_call(e, callee, args, needs)
            }
            K::Local(l) => Ok(match self.aliases.get(l).cloned() {
                // each use of an alias of an element proves its bound anew
                Some(p) => self.fresh_bounds(p),
                None => c::Place::Loc { x: self.local(*l) },
            }),
            K::Static(p) => Ok(c::Place::Stat {
                x: self.tys.path(*p),
            }),
            K::Field { base, field } => Ok(c::Place::Field {
                p: Box::new(self.place(base)?),
                f: field.clone(),
            }),
            K::Deref { base, via: None } => {
                if let t::Ty::Ptr(_) = self.tys.d.ty(base.ty) {
                    return unsupported(e.node, "dereferencing a pointer");
                }
                self.place(base)
            }
            K::Deref { .. } => unsupported(e.node, "an overloaded dereference"),
            // `a[i]` of a built-in array or slice: the element place, its
            // bound a hole the checker fills from the facts in scope
            // (`core.check.element`).
            K::Index {
                base,
                index,
                via: None,
            } => {
                if !matches!(
                    self.tys.d.ty(base.ty),
                    t::Ty::Array { .. } | t::Ty::Slice(_)
                ) {
                    return unsupported(e.node, "an index into this type");
                }
                let p = self.place(base)?;
                let index = self.operand(index)?;
                let id = self.next_id;
                self.next_id += 1;
                let proof = self.id(&c::TmTree::Hole { id });
                Ok(c::Place::Elem {
                    p: Box::new(p),
                    index: Box::new(index),
                    proof,
                })
            }
            K::Index { .. } => unsupported(e.node, "an overloaded index"),
            // A missing start is zero. Read the current length for
            // an omitted end on a slice or a const-parameter array.
            // Core checks lo <= hi <= len (`core.check.element`).
            K::IndexRange { base, start, end } => {
                let length = match self.tys.d.ty(base.ty) {
                    t::Ty::Array {
                        len: t::LenKey::Lit(n),
                        ..
                    } => Some(*n),
                    t::Ty::Array { .. } | t::Ty::Slice(_) => None,
                    _ => return unsupported(e.node, "a range of this type"),
                };
                let width = self.tys.env.pointer_width;
                let constant = |n: u64| c::Operand::Const {
                    c: c::Const::Int {
                        value: c::Integer::new(false, n.into()).expect("a length fits"),
                        width,
                        signed: false,
                        size: true,
                    },
                };
                let p = self.place(base)?;
                let lo = match start {
                    Some(start) => self.operand(start)?,
                    None => constant(0),
                };
                let hi = match (end, length) {
                    (Some(end), _) => self.operand(end)?,
                    (None, Some(n)) => constant(n),
                    (None, None) => {
                        let x = self.temp(c::Ty::Int {
                            width,
                            signed: false,
                            size: true,
                        });
                        let dest = c::Place::Loc { x };
                        self.write(dest.clone(), c::RVal::Len { p: p.clone() });
                        c::Operand::Copy { p: dest }
                    }
                };
                let id = self.next_id;
                self.next_id += 1;
                let proof = self.id(&c::TmTree::Hole { id });
                Ok(c::Place::Range {
                    p: Box::new(p),
                    lo: Box::new(lo),
                    hi: Box::new(hi),
                    proof,
                })
            }
            _ => {
                let ty = self.ty(e)?;
                let x = self.temp(ty);
                let p = c::Place::Loc { x };
                self.expr_into(e, Dest::Place(p.clone(), e.node))?;
                Ok(p)
            }
        }
    }

    /// A call's generic logical arguments: each written one, and each left
    /// out found where the callee's proof parameters' propositions meet the
    /// proof arguments' (first-order, no unfolding; the checker checks the
    /// call).
    fn call_indices(
        &mut self,
        node: t::NodeId,
        callee: &t::Callee,
        args: &[t::Expr],
        needs: &[t::Entry],
    ) -> R<Vec<c::TmTree>> {
        if !callee
            .logical
            .iter()
            .any(|a| matches!(a.kind, t::ExprKind::Hole))
        {
            return self.indices(callee);
        }
        let path = self.tys.path(callee.item);
        let records = self.tys.env.record_requests.get(&path);
        let (generics, props) = match self.tys.env.fn_proofs.get(&path) {
            Some((generics, props)) => (generics, props.as_slice()),
            None if let Some(req) = records => (&req.generics, &[][..]),
            None => return unsupported(node, "a generic logical argument left to infer"),
        };
        let mut solved: Vec<(String, Option<c::TmTree>)> = vec![];
        for (g, a) in generics.iter().zip(&callee.logical) {
            let known = match a.kind {
                t::ExprKind::Hole => None,
                _ => Some(self.logic_term(a)?),
            };
            solved.push((g.clone(), known));
        }
        let proofs = args
            .iter()
            .filter(|a| matches!(self.tys.d.ty(a.ty), t::Ty::Proof(_)));
        for (a, pattern) in proofs.zip(props) {
            let parts = self.alias_parts();
            let mut s = logic::Scope::in_body(&self.contract, &self.names, self.next_id);
            s.parts = parts;
            let (given, _) = self.tys.entry_type(a.node, a.ty, &mut s)?;
            self.next_id = s.next_id.unwrap_or(self.next_id);
            if let logic::Entry::Ty(r#type) = given {
                logic::first_order_match(pattern, &r#type, &mut solved);
            }
        }
        if let Some(req) = records {
            self.solve_record_indices(req, args, needs, &mut solved)?;
        }
        solved
            .into_iter()
            .map(|(name, t)| match t {
                Some(t) => Ok(t),
                None if records.is_some() => Err(Unsupported {
                    node,
                    construct: "a missing logical argument in a permission contract",
                    diagnostic: Some(SourceError {
                        file: self.tys.d.file,
                        code: crate::codes::PERMISSION_NOT_IN_SCOPE.0,
                        message: "this call must fix the index before looking up a permission",
                        help: format!("write the generic argument {name} at the call"),
                    }),
                    internal: false,
                }),
                None => unsupported(
                    node,
                    "a generic logical argument this call does not determine",
                ),
            })
            .collect()
    }

    fn indices(&self, callee: &t::Callee) -> R<Vec<c::TmTree>> {
        callee
            .logical
            .iter()
            .map(|a| match a.kind {
                t::ExprKind::Hole => {
                    unsupported(a.node, "a generic logical argument left to infer")
                }
                _ => self
                    .tys
                    .term(a, &mut logic::Scope::new(&self.contract, &[], &self.names)),
            })
            .collect()
    }

    fn target(&mut self, node: t::NodeId, callee: &t::Callee) -> R<c::Target> {
        let indices = self.indices(callee)?;
        self.target_at(node, callee, indices)
    }

    /// The callee at its type and logical arguments.
    fn target_at(
        &mut self,
        node: t::NodeId,
        callee: &t::Callee,
        indices: Vec<c::TmTree>,
    ) -> R<c::Target> {
        let indices: Vec<c::Tm> = indices.iter().map(|t| self.id(t)).collect();
        let path = self.tys.path(callee.item);
        let types = callee
            .types
            .iter()
            .map(|t| self.tys.ty(self.st, node, *t))
            .collect::<R<Vec<_>>>()?;
        Ok(match self.tys.env.members.get(&path) {
            Some(m) => {
                if types.len() < m.trait_arity {
                    return unsupported(node, "a trait member call without its trait's types");
                }
                let (args, own) = types.split_at(m.trait_arity);
                if indices.len() < m.trait_indices {
                    return unsupported(node, "a trait member call without its trait's indices");
                }
                let mut indices = indices;
                let own_indices = indices.split_off(m.trait_indices);
                // a call that selects a (non-generic) implementation calls
                // its own fn, and so sees its signature as it wrote it
                // (`gen.trait.contract.restate`)
                if let Some(t::ImplRef::Impl { path, args, .. }) = callee.impls.first()
                    && args.is_empty()
                    && let Some(f) = self
                        .tys
                        .env
                        .impl_members
                        .get(self.tys.d.path_of(*path))
                        .and_then(|ms| ms.get(&m.name))
                {
                    return Ok(c::Target {
                        callee: c::Callee::Fn { g: f.clone() },
                        types: own.to_vec(),
                        indices: own_indices,
                    });
                }
                c::Target {
                    callee: c::Callee::Member {
                        r#trait: m.r#trait.clone(),
                        args: args.to_vec(),
                        m: m.name.clone(),
                        indices,
                    },
                    types: own.to_vec(),
                    indices: own_indices,
                }
            }
            None => c::Target {
                callee: c::Callee::Fn { g: path },
                types,
                indices,
            },
        })
    }

    /// A call of the primitive operation `prim` on `args`; a proved one
    /// passes the proof written with `by`, or a hole the checker fills.
    fn prim_call(
        &mut self,
        (g, sig): (String, c::FnSig),
        args: &[t::Expr],
        proof: Option<&t::Expr>,
    ) -> R<c::RVal> {
        let proved = !sig.needs.is_empty();
        self.prims.insert(g.clone(), sig);
        let args = self
            .operands(args)?
            .into_iter()
            .map(|o| c::Arg::Val { o })
            .collect();
        // `(e by p)` passes `p`; with no `by` the proof is a hole.
        let largs = match (proved, proof) {
            (false, _) => vec![],
            (true, Some(p)) => vec![c::LArg::Term {
                t: self.logic_id(p)?,
            }],
            (true, None) => {
                let id = self.next_id;
                self.next_id += 1;
                vec![c::LArg::Term {
                    t: c::tree::id(self.st, &c::TmTree::Hole { id }),
                }]
            }
        };
        Ok(c::RVal::Call {
            f: c::Target {
                callee: c::Callee::Fn { g },
                types: vec![],
                indices: vec![],
            },
            args,
            largs,
            binds: vec![],
            apart: vec![],
        })
    }

    /// Two types of the declaration are the same: one type, or a struct,
    /// enum or permission of one path whose arguments are the same and
    /// whose index terms are written alike (`Alive(k)` twice).
    fn same_ty(&self, a: t::TyId, b: t::TyId) -> bool {
        if a == b {
            return true;
        }
        let d = self.tys.d;
        match (d.ty(a), d.ty(b)) {
            (
                t::Ty::Adt {
                    path: p,
                    args: xs,
                    indices: is,
                },
                t::Ty::Adt {
                    path: q,
                    args: ys,
                    indices: js,
                },
            ) => {
                d.path_of(*p) == d.path_of(*q)
                    && xs.len() == ys.len()
                    && is.len() == js.len()
                    && xs.iter().zip(ys).all(|(x, y)| self.same_ty(*x, *y))
                    && is.iter().zip(js).all(|(i, j)| {
                        let (e, f) = (d.term(*i), d.term(*j));
                        e.kind == f.kind && self.same_ty(e.ty, f.ty)
                    })
            }
            _ => false,
        }
    }

    /// The logical arguments of a call, one per entry of the callee's
    /// `needs`: a written proof is its term; a permission is the caller's
    /// own entry of that exact type (`fn.contract.find`).
    fn entries(
        &mut self,
        node: t::NodeId,
        needs: &[t::Entry],
        requests: &[(usize, c::LogicalTy)],
        mut out: Vec<c::LArg>,
    ) -> R<Vec<c::LArg>> {
        // Reserve explicit contract arguments even when a preceding
        // entry is omitted. Core receives them in declaration order.
        let mut written: Vec<(usize, c::LArg)> = Vec::new();
        for (at, ty) in requests {
            if let Some(t::Entry::Given(p)) = needs.get(*at) {
                if let Some(loan) = self.borrow_record_field(p)? {
                    written.push((*at, loan));
                    continue;
                }
                let (x, mode) = contracts::written_record(p)?;
                let reserved = out.iter().chain(written.iter().map(|(_, arg)| arg));
                let arg = self.take_record(p.node, ty, mode, Some(x), reserved)?;
                written.push((*at, arg));
            }
        }
        for (at, q) in needs.iter().enumerate() {
            if let Some((_, arg)) = written.iter().find(|(i, _)| *i == at) {
                out.push(arg.clone());
                continue;
            }
            out.push(match q {
                t::Entry::Perm {ty, mode: m} if self.tys.record_ty(*ty) => {
                    let Some((_, indices)) = requests.iter().find(|(i, _)| *i == at) else {
                        return unsupported(node, "a record without a checked contract type");
                    };
                    self.take_record(node, indices, mode(*m), None, out.iter().chain(written.iter().map(|(_,arg)|arg)))?
                }
                t::Entry::Given(p) => c::LArg::Term {
                    t: self.logic_id(p)?,
                },
                t::Entry::Hole => {
                    let id = self.next_id;
                    self.next_id += 1;
                    c::LArg::Term {
                        t: c::tree::id(self.st, &c::TmTree::Hole { id }),
                    }
                }
                // the unit permission holds nothing: its value
                t::Entry::Perm { ty, .. }
                    if matches!(self.tys.d.ty(*ty), t::Ty::Tuple(parts) if parts.is_empty()) =>
                {
                    c::LArg::Term {
                        t: c::tree::id(self.st, &c::tree::c("PUnit.unit", &[1])),
                    }
                }
                // A shared entry of a type that is no permission type the
                // core knows and is known (a `u32`) is a logical value of
                // the callee's signature, as `entry_type` reads it: the
                // caller's own entry of that type is passed as a term. One
                // of a type not yet known is opaque and passed as a
                // permission is (`core.entry.held`).
                t::Entry::Perm {
                    ty,
                    mode: t::Mode::Shr,
                } if !self.tys.perm_ty(*ty) && !self.tys.held_ty(*ty) => {
                    match self.perms.iter().find(|(_, u)| self.same_ty(*u, *ty)) {
                        Some((x, _)) => c::LArg::Term {
                            t: c::tree::id(
                                self.st,
                                &c::TmTree::Var {
                                    x: self.names[x.0 as usize].clone(),
                                },

                            ),
                        },
                        None => {
                            return unsupported(node, "a permission the caller does not hold");
                        }
                    }
                }
                // the unit permission holds nothing: its value
                t::Entry::Perm { ty, .. }
                    if matches!(self.tys.d.ty(*ty), t::Ty::Tuple(parts) if parts.is_empty()) =>
                {
                    c::LArg::Term {
                        t: c::kernel::c(self.st, "PUnit.unit", &[1]),
                    }
                }
                t::Entry::Perm { ty, mode: m } => match self.perms.iter().find(|(_, u)| self.same_ty(*u, *ty)) {
                    Some((x, _)) => c::LArg::Perm {
                        k: self.names[x.0 as usize].clone(),
                        mode: mode(*m),
                    },
                    None => return unsupported(node, "a permission the caller does not hold"),
                },
            });
        }
        Ok(out)
    }

    /// A proof as a fact of the rest of the block: `prove!(P)` alone is a
    /// hole for `P` (`logic.prove`); any other proof is its term, at its
    /// proposition.
    fn fact(&mut self, x: String, e: &t::Expr) -> R<()> {
        let (prop, value) = match &e.kind {
            t::ExprKind::Prove(p) => {
                let prop = self.logic_term(p)?;
                let id = self.next_id;
                self.next_id += 1;
                (prop, c::TmTree::Hole { id })
            }
            _ => {
                let t::Ty::Proof(p) = self.tys.d.ty(e.ty) else {
                    return unsupported(e.node, "a proof of this type");
                };
                let value = self.logic_term(e)?;
                let prop = match self.tys.lemma_statement(e, *p, &value)? {
                    Some(statement) => statement,
                    None if matches!(self.tys.d.term(*p).kind, t::ExprKind::Hole)
                        && let Some(statement) = self.tys.projection_statement(
                            self.st,
                            &self.seg.flow.records,
                            &value,
                        ) =>
                    {
                        statement
                    }
                    None => self.logic_term(self.tys.d.term(*p))?,
                };
                (prop, value)
            }
        };
        self.let_fact(x, &prop, &value);
        Ok(())
    }

    /// Return every permission exactly once and discharge the proofs
    /// as holes (`fn.contract.return`).
    fn give_holes(&mut self) -> R<Vec<c::LArg>> {
        let mut gives = Vec::with_capacity(self.gives);
        for i in 0..self.gives {
            if let Some((_, ty)) = self.record_outputs.iter().find(|(at, _)| *at == i) {
                let ty = ty.clone();
                gives.push(self.take_record(self.at, &ty, c::Mode::Val, None, gives.iter())?);
            } else {
                let id = self.next_id;
                self.next_id += 1;
                gives.push(c::LArg::Term {
                    t: c::tree::id(self.st, &c::TmTree::Hole { id }),
                });
            }
        }
        Ok(gives)
    }

    /// A logical term of the body, its current values numbered on.
    /// Each `Nat` quotient it writes gives its facts, which join `L` here,
    /// before the term's use (see [`logic::quotients`]).
    fn logic_term(&mut self, e: &t::Expr) -> R<c::TmTree> {
        let parts = self.alias_parts();
        let mut s = logic::Scope::in_body(&self.contract, &self.names, self.next_id);
        s.parts = parts;
        let t = self.tys.term(e, &mut s)?;
        self.next_id = s.next_id.unwrap_or(self.next_id);
        for (a, m) in logic::quotients(&t) {
            for (prop, proof) in logic::quotient_gives(&a, &m) {
                // The fact stands before the term: its current values are
                // numbered again, for where it stands.
                let mut ids = BTreeMap::new();
                let r#type = self.renumber_now(&prop, &mut ids);
                let value = self.renumber_now(&proof, &mut ids);
                let x = self.fresh("given");
                self.let_fact(x, &r#type, &value);
            }
        }
        Ok(t)
    }

    /// `t` with each current value `Now` given a fresh number, the same for
    /// the same number in `ids`.
    fn renumber_now(&mut self, t: &c::TmTree, ids: &mut BTreeMap<u32, u32>) -> c::TmTree {
        match t {
            c::TmTree::Now { id, x } => {
                let id = *ids.entry(*id).or_insert_with(|| {
                    self.next_id += 1;
                    self.next_id - 1
                });
                c::TmTree::Now { id, x: x.clone() }
            }
            c::TmTree::App { f, a } => c::TmTree::App {
                f: Box::new(self.renumber_now(f, ids)),
                a: Box::new(self.renumber_now(a, ids)),
            },
            c::TmTree::Lam { domain, body } => c::TmTree::Lam {
                domain: Box::new(self.renumber_now(domain, ids)),
                body: Box::new(self.renumber_now(body, ids)),
            },
            c::TmTree::Pi { domain, body } => c::TmTree::Pi {
                domain: Box::new(self.renumber_now(domain, ids)),
                body: Box::new(self.renumber_now(body, ids)),
            },
            c::TmTree::Field { t, f } => c::TmTree::Field {
                t: Box::new(self.renumber_now(t, ids)),
                f: f.clone(),
            },
            t => t.clone(),
        }
    }

    fn explicit_arguments<'e>(
        &mut self,
        args: &'e [t::Expr],
    ) -> R<(Vec<c::LArg>, Vec<&'e t::Expr>)> {
        let mut largs = vec![];
        let mut runtime = vec![];
        for a in args {
            if matches!(self.tys.d.ty(a.ty), t::Ty::Proof(_)) {
                largs.push(c::LArg::Term {
                    t: self.logic_id(a)?,
                });
            } else if self.tys.record_ty(a.ty) {
                if let Some(loan) = self.borrow_record_field(a)? {
                    largs.push(loan);
                    continue;
                }
                let (x, mode) = contracts::written_record(a)?;
                let k = self
                    .seg
                    .flow
                    .records
                    .iter()
                    .find(|r| r.binding == Some(x))
                    .map(|r| r.name.clone())
                    .unwrap_or_else(|| self.names[x.0 as usize].clone());
                if mode == c::Mode::Val {
                    self.seg.flow.records.retain(|r| r.name != k);
                }
                largs.push(c::LArg::Perm { k, mode });
            } else {
                runtime.push(a);
            }
        }
        Ok((largs, runtime))
    }

    fn args<'e>(&mut self, es: impl IntoIterator<Item = &'e t::Expr>) -> R<Vec<c::Arg>> {
        let mut args = vec![];
        for e in es {
            args.push(match &e.kind {
                t::ExprKind::Borrow { mode, place } => {
                    let p = self.place(place)?;
                    match mode {
                        t::Mode::Shr => c::Arg::Shr { p },
                        t::Mode::Mut => {
                            if let Some(x) = root(&p) {
                                self.seg.written.insert(x.to_string());
                            }
                            c::Arg::Mut { p }
                        }
                        t::Mode::Val => return unsupported(e.node, "a borrow by value"),
                    }
                }
                t::ExprKind::PlaceTuple { mode, places } => {
                    let ps = places
                        .iter()
                        .map(|p| self.place(p))
                        .collect::<R<Vec<_>>>()?;
                    match mode {
                        t::Mode::Shr => c::Arg::Shrs { ps },
                        t::Mode::Mut => {
                            for p in &ps {
                                if let Some(x) = root(p) {
                                    self.seg.written.insert(x.to_string());
                                }
                            }
                            c::Arg::Muts { ps }
                        }
                        t::Mode::Val => return unsupported(e.node, "a borrow by value"),
                    }
                }
                _ => c::Arg::Val {
                    o: self.operand(e)?,
                },
            });
        }
        Ok(args)
    }

    /// The right-hand side that computes `e`.
    fn rval(&mut self, e: &t::Expr) -> R<c::RVal> {
        use t::ExprKind as K;
        Ok(match &e.kind {
            K::Lit(_) | K::Use { .. } | K::FnItem(_) => c::RVal::Use {
                o: self.operand(e)?,
            },
            K::Tuple(es) => c::RVal::Tuple {
                elems: self.operands(es)?,
            },
            K::Array(es) => {
                let c::Ty::Array { elem, .. } = self.ty(e)? else {
                    return unsupported(e.node, "an array of this type");
                };
                c::RVal::Array {
                    elem: *elem,
                    elems: self.operands(es)?,
                }
            }
            K::PartialEmpty => {
                let ty = self.ty(e)?;
                match &ty {
                    c::Ty::Assoc { r#trait, name, .. }
                        if r#trait == c::kernel::PARTIBLE && name == "Partial" =>
                    {
                        c::RVal::PartialEmpty { ty }
                    }
                    c::Ty::Named { name, .. } if self.tys.env.slot_type.as_ref() == Some(name) => {
                        c::RVal::Variant {
                            ty,
                            v: "Empty".into(),
                            fields: vec![],
                            logical: vec![],
                        }
                    }
                    _ => {
                        return unsupported(
                            e.node,
                            "an empty construction without a Partible companion",
                        );
                    }
                }
            }
            K::PartialConvert { value, opening } => {
                let ty = self.ty(e)?;
                let from = self.ty(value)?;
                let slots = if *opening { &ty } else { &from };
                let projected = matches!(slots,c::Ty::Assoc {r#trait,name,..}
                    if r#trait == c::kernel::PARTIBLE && name == "Partial");
                if !projected
                    && !matches!(slots,c::Ty::Array {elem,..}
                    if matches!(elem.as_ref(),c::Ty::Named{name,..} if self.tys.env.slot_type.as_ref()==Some(name)))
                {
                    return unsupported(e.node, "an array conversion without the standard Slot");
                }
                let o = self.operand(value)?;
                let proof = (!*opening).then(|| {
                    let id = self.next_id;
                    self.next_id += 1;
                    self.id(&c::TmTree::Hole { id })
                });
                if projected {
                    c::RVal::Partible { o, ty, proof }
                } else {
                    c::RVal::SlotArray { o, ty, proof }
                }
            }
            // A repeated empty slot is one symbolic construction.
            // Core requires the exact nullary variant and independently
            // checks there is no obligation in it. Never copy a payload.
            K::Repeat { value, len }
                if !matches!(len, t::LenKey::Lit(1))
                    && let elem = self.ty(value)?
                    && !self.copy(&elem)
                    && !self.empty_slot_literal(&elem, value) =>
            {
                return Err(Unsupported {
                    node: e.node,
                    construct: "a repeated non-Copy value",
                    diagnostic: Some(SourceError {
                        file: self.tys.d.file,
                        code: proverb_types::codes::GENERIC_REQUIREMENT.0,
                        message: "repeating this value requires Copy",
                        help: "Construct each element separately. An array of empty slots can use [Slot::Empty; n].".into(),
                    }),
                    internal: false,
                });
            }
            K::Repeat { value, len } => c::RVal::Repeated {
                o: self.operand(value)?,
                n: Types::length(len),
            },
            K::Struct { fields, base } => {
                if base.is_some() {
                    return unsupported(e.node, "struct update syntax");
                }
                let ty = self.ty(e)?;
                let c::Ty::Named { name, .. } = &ty else {
                    return unsupported(e.node, "a struct of this type");
                };
                let Some(decl) = self.tys.env.structs.get(name) else {
                    return unsupported(e.node, "a struct of this type");
                };
                // A permission must be transferred by put. A pure
                // struct term may only contain logical observations.
                if fields.iter().any(|(_, v)| self.tys.record_ty(v.ty)) {
                    let x = self.temp(ty.clone());
                    let p = c::Place::Loc { x };
                    self.push(Frame::Unpack { p: p.clone() });
                    for (f, logical) in &decl.fields {
                        let Some((_, v)) = fields.iter().find(|(g, _)| g == f) else {
                            return unsupported(e.node, "a struct with a field left out");
                        };
                        let field = c::Place::Field {
                            p: Box::new(p.clone()),
                            f: f.clone(),
                        };
                        if self.tys.record_ty(v.ty) {
                            let k = self.install_record(v)?;
                            let at = mem::replace(&mut self.at, v.node);
                            self.push(Frame::Put { p: field, k });
                            self.at = at;
                        } else if *logical {
                            return unsupported(v.node, "a proof alongside a permission field");
                        } else {
                            self.expr_into(v, Dest::Place(field, v.node))?;
                            if self.ended() {
                                return Ok(c::RVal::Use {
                                    o: c::Operand::Move { p },
                                });
                            }
                        }
                    }
                    self.push(Frame::Pack { p: p.clone() });
                    return Ok(c::RVal::Use {
                        o: c::Operand::Move { p },
                    });
                }
                // Run-time fields are operands, logical ones terms, each
                // in declaration order (`core.syntax.rvalues`).
                let mut ordered = vec![];
                let mut logical = vec![];
                for (f, is_logical) in &decl.fields {
                    let Some((_, v)) = fields.iter().find(|(g, _)| g == f) else {
                        return unsupported(e.node, "a struct with a field left out");
                    };
                    if *is_logical {
                        logical.push((f.clone(), self.logic_id(v)?));
                    } else {
                        ordered.push((f.clone(), self.operand(v)?));
                    }
                }
                c::RVal::Struct {
                    ty,
                    fields: ordered,
                    logical,
                }
            }
            K::Variant { variant, fields } => c::RVal::Variant {
                ty: self.ty(e)?,
                v: variant.clone(),
                fields: self.operands(fields)?,
                logical: vec![],
            },
            // a call of an accessor read for its value: the place it yields,
            // copied out while held
            K::Call { callee, .. }
                if self.tys.env.accessors.contains(&self.tys.path(callee.item)) =>
            {
                let o = self.read_held(e, t::UseMode::Copy, e)?;
                c::RVal::Use { o }
            }
            K::Call {
                callee,
                args,
                needs,
            } => {
                let indices = self.call_indices(e.node, callee, args, needs)?;
                let requests = self.instantiate_requests(callee, args, &indices)?;
                let f = self.target_at(e.node, callee, indices)?;
                // proof arguments first, as the callee's `needs` entries
                let (explicit, args) = self.explicit_arguments(args)?;
                let largs = self.entries(e.node, needs, &requests.needs, explicit)?;
                // A name for each fact the callee gives, which joins `L`
                // for what follows the call.
                let gives = self.tys.env.gives.get(&self.tys.path(callee.item)).copied();
                let mut binds: Vec<_> = (0..gives.unwrap_or(0))
                    .map(|_| self.fresh("given"))
                    .collect();
                let args = self.args(args)?;
                self.returned_records(e.node, callee, requests, &mut binds)?;
                let apart = (0..apart_pairs(&args, &largs))
                    .map(|_| {
                        let id = self.next_id;
                        self.next_id += 1;
                        self.id(&c::TmTree::Hole { id })
                    })
                    .collect();
                c::RVal::Call {
                    f,
                    args,
                    largs,
                    binds,
                    apart,
                }
            }
            K::Prim { op, args, proof } => {
                let ins = args.iter().map(|a| self.ty(a)).collect::<R<Vec<_>>>()?;
                let ret = self.ty(e)?;
                let Some(prim) = prim_sig(self.st, *op, &ins, &ret) else {
                    return unsupported(e.node, "this operator on these operands");
                };
                self.prim_call(prim, args, proof.as_deref())?
            }
            K::Cast { value } => {
                let (from, to) = (self.ty(value)?, self.ty(e)?);
                let Some(prim) = convert_sig(self.st, &from, &to) else {
                    return unsupported(e.node, "a cast between these types");
                };
                self.prim_call(prim, std::slice::from_ref(&**value), None)?
            }
            K::CallPtr { f, args } => c::RVal::CallPtr {
                o: self.operand(f)?,
                args: self.args(args)?,
            },
            K::Local(_) | K::Field { .. } | K::Deref { .. } | K::Static(_) => {
                return unsupported(e.node, "a place read without a move or a copy");
            }
            K::Closure(_) => return unsupported(e.node, "a closure"),
            K::Using { .. } => return unsupported(e.node, "a `using` block"),
            K::Try { .. } => return unsupported(e.node, "the `?` operator"),
            K::Index { .. } | K::IndexRange { .. } => {
                return unsupported(e.node, "a place read without a move or a copy");
            }
            // the length of a built-in array or slice place
            K::ConstLen(n) => c::RVal::ConstLen {
                n: Types::length(n),
            },
            K::Len { base } => c::RVal::Len {
                p: self.place(base)?,
            },
            K::Borrow { .. } | K::PlaceTuple { .. } => {
                return unsupported(e.node, "a borrow outside a call");
            }
            K::Builtin { .. } => return unsupported(e.node, "this built-in form"),
            _ => return unsupported(e.node, "a logical expression"),
        })
    }
}

// ---------------------------------------------------------------------------
// Matches
//
// One match compiler for every `match`: a decision tree over places. Each
// row is an arm's pattern split into columns, a column a place and the
// pattern it must match there. The first column of the first row picks the
// next step: a tuple or struct pattern splits its place into its fields in
// every row; a variant or `bool` pattern is a `case` on the place, and each
// arm of the case goes on with the rows that agree with its variant. A row
// with no column left matches: its bindings are made, its guard tested, and
// a failing guard goes on with the rows after it. A place is tested at most
// once on any path.
//
// A scrutinee read by move is matched by value: each `case` moves the
// place and binds its payload to fresh locals, which the rows then test
// and bind from. Any other scrutinee is matched in place: `case` on the
// place, payload as places, bindings by copy.

/// A place being matched, and whether it is matched by value.
#[derive(Debug, Clone, PartialEq)]
struct Col<'e> {
    place: c::Place,
    by_value: bool,
    ty: t::TyId,
    pat: &'e t::Pat,
    /// For an integer or `char` place tested by comparisons: the values it
    /// may still hold on this path (`None`: all of its type).
    known: Option<Values>,
    /// A temporary holding a copy of an array element (`Step::Elems`):
    /// it can be read, but not bound by reference.
    copied: bool,
}

/// How a pattern's name is bound (`ops.pat.modes`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Binding {
    /// Moved or copied out of a place matched by value.
    Value,
    /// Copied out of a place matched by `&` or `&mut`.
    Read,
    /// By `&` or `&mut`: the name stands for the place.
    Alias(bool),
}

#[derive(Debug, Clone)]
struct Row<'e> {
    cols: Vec<Col<'e>>,
    /// Source locals and the place each is bound from, by value or not;
    /// a binding by `&` or `&mut` is an alias of its place.
    binds: Vec<(t::LocalId, c::Place, Binding)>,
    arm: usize,
}

/// An arm of a decision tree: the pattern it was written with, its guard,
/// and what it runs once it matches.
struct ArmRef<'e> {
    node: t::NodeId,
    pat: Option<&'e t::Pat>,
    guard: Option<&'e t::Expr>,
    code: ArmCode<'e>,
    /// `h: p =>` (`ops.match.named`): the proof local of a named arm,
    /// and whether it proves its proposition (`false`: its negation, the
    /// `else` of `if h: matches!(..)`).
    name: Option<(t::LocalId, bool)>,
}

/// What a matched arm runs.
#[derive(Clone)]
enum ArmCode<'e> {
    /// A `match` arm's body, then the end of the match.
    Expr(&'e t::Expr),
    /// The links of a condition after a `let` link, then where the
    /// condition leads.
    Chain(&'e [t::Link], ChainEnd<'e>),
    /// A link of the condition failed.
    Fail(ChainEnd<'e>),
    /// A `let` pattern matched: the path goes on after the `let`, by a
    /// join point the arm's exit names.
    Bound,
    /// The `else` of `let .. else`, which does not finish.
    Diverge(&'e t::Block),
}

/// Where the condition of an `if` or `while` with `let` links leads
/// (`ops.match.if-let`).
#[derive(Clone)]
enum ChainEnd<'e> {
    /// The first branch into `dest`, then the join point `end`; a failed
    /// link jumps to the join point `els`, which runs the `else`.
    If {
        then: &'e t::Block,
        dest: Dest,
        end: String,
        els: String,
        depth: usize,
        /// `if h: let ..`: `h` proves the links in `then`.
        name: Option<t::LocalId>,
    },
    /// The body of loop `i`, then its head; a failed link runs the
    /// `else` block and leaves it.
    While {
        body: &'e t::Block,
        i: usize,
        /// `while h: let ..`: `h` proves the links in `body`.
        name: Option<t::LocalId>,
        els: Option<&'e t::Block>,
        else_entries: &'e [t::Entry],
    },
}

/// How a matched path reaches its arm's body.
enum ArmExit {
    /// The body is elaborated where the path matches.
    Inline,
    /// The body is a join point the path jumps to, its bindings declared
    /// before the match.
    Join(String),
}

impl<'a> Body<'a> {
    fn match_(&mut self, scrutinee: &t::Expr, arms: &[t::Arm], dest: Dest) -> R<()> {
        // `match p {}` on a proof of `False` ends the path
        // (`core.check.absurd`, `logic.unreachable`).
        if arms.is_empty() && matches!(self.tys.d.ty(scrutinee.ty), t::Ty::Proof(_)) {
            let t = self.logic_id(scrutinee)?;
            self.end_with(c::Stmt::Absurd { t }, vec![]);
            return Ok(());
        }
        let names: Vec<_> = arms.iter().map(|a| a.name.map(|h| (h, true))).collect();
        self.match_named(scrutinee, arms, &names, dest)
    }

    /// A `match` whose arms carry the given names.
    fn match_named(
        &mut self,
        scrutinee: &t::Expr,
        arms: &[t::Arm],
        names: &[Option<(t::LocalId, bool)>],
        dest: Dest,
    ) -> R<()> {
        let (place, by_value) = self.matched(scrutinee)?;
        if self.ended() {
            return Ok(());
        }
        let refs: Vec<ArmRef> = arms
            .iter()
            .zip(names)
            .map(|(a, name)| ArmRef {
                node: a.pat.node,
                pat: Some(&a.pat),
                guard: a.guard.as_ref(),
                code: ArmCode::Expr(&a.body),
                name: *name,
            })
            .collect();
        let rows: Vec<Row> = arms
            .iter()
            .enumerate()
            .map(|(i, a)| Row {
                cols: vec![Col {
                    place: place.clone(),
                    by_value,
                    ty: scrutinee.ty,
                    pat: &a.pat,
                    known: None,
                    copied: false,
                }],
                binds: vec![],
                arm: i,
            })
            .collect();
        self.match_rows(rows, &refs, dest)
    }

    /// `if matches!(e, p if g) { a } else { b }` (`ops.matches`): the
    /// `match` `match e { p if g => a, _ => b }`, so that each branch
    /// knows how `e` matched; `if h: matches!(..)` names the proposition
    /// in `a` and its negation in `b`.
    #[allow(clippy::too_many_arguments)]
    fn if_matches(
        &mut self,
        scrutinee: &t::Expr,
        pat: &t::Pat,
        guard: Option<&t::Expr>,
        then: &t::Block,
        els: Option<&t::Expr>,
        name: Option<t::LocalId>,
        dest: Dest,
    ) -> R<()> {
        let block = |b: &t::Block| t::Expr {
            node: b.node,
            ty: b.ty,
            role: t::Role::Runtime,
            kind: t::ExprKind::Block(b.clone()),
        };
        let other = match els {
            Some(e) => e.clone(),
            None => block(&t::Block {
                node: then.node,
                ty: then.ty,
                stmts: vec![],
                tail: None,
            }),
        };
        let arms = [
            t::Arm {
                pat: pat.clone(),
                guard: guard.cloned(),
                body: block(then),
                name: None,
            },
            t::Arm {
                pat: t::Pat {
                    node: pat.node,
                    ty: pat.ty,
                    kind: t::PatKind::Wild,
                },
                guard: None,
                body: other,
                name: None,
            },
        ];
        let names = [name.map(|h| (h, true)), name.map(|h| (h, false))];
        self.match_named(scrutinee, &arms, &names, dest)
    }

    /// `matches!(e, p if g)` at run time (`ops.matches`): the `match`
    /// `match e { p if g => true, _ => false }`.
    fn matches_(
        &mut self,
        whole: &t::Expr,
        scrutinee: &t::Expr,
        pat: &t::Pat,
        guard: Option<&t::Expr>,
        dest: Dest,
    ) -> R<()> {
        let lit = |b| t::Expr {
            node: whole.node,
            ty: whole.ty,
            role: t::Role::Runtime,
            kind: t::ExprKind::Lit(t::Lit::Bool(b)),
        };
        let wild = t::Pat {
            node: pat.node,
            ty: pat.ty,
            kind: t::PatKind::Wild,
        };
        let arms = [
            t::Arm {
                pat: pat.clone(),
                guard: guard.cloned(),
                body: lit(true),
                name: None,
            },
            t::Arm {
                pat: wild,
                guard: None,
                body: lit(false),
                name: None,
            },
        ];
        self.match_(scrutinee, &arms, dest)
    }

    /// The place a `match` or a `let` takes apart, and whether it is the
    /// matched value's own (a temporary, or a local moved in).
    fn matched(&mut self, scrutinee: &t::Expr) -> R<(c::Place, bool)> {
        use t::ExprKind as K;
        Ok(match &scrutinee.kind {
            // An owned `!Discard` struct taken apart by a pattern is taken
            // apart by value, which consumes it (`values.open.owned`).
            K::Local(x)
                if self.linear_struct(&scrutinee.ty)
                    && self.owned.contains_key(&self.names[x.0 as usize]) =>
            {
                (self.place(scrutinee)?, true)
            }
            // A range is an unsized place. The hold captures its base
            // and length when it starts, including for dynamic bounds.
            K::Local(_)
            | K::Field { .. }
            | K::Deref { .. }
            | K::Static(_)
            | K::IndexRange { .. } => (self.place(scrutinee)?, false),
            // an element: its index is read once, where it is matched or
            // bound, so a later write to the index's local does not move a
            // binding by reference (`values.alias`)
            K::Index {
                index, via: None, ..
            } => {
                let place = self.place(scrutinee)?;
                let ty = self.ty(index)?;
                let place = self.frozen_index(place, ty);
                self.note_element(scrutinee, &place)?;
                (place, false)
            }
            // the places an accessor call yields (`values.alias.tuple`)
            K::Call { callee, .. }
                if self.tys.env.accessors.contains(&self.tys.path(callee.item)) =>
            {
                (self.place(scrutinee)?, false)
            }
            K::Use {
                mode: t::UseMode::Copy,
                place,
            } => (self.place(place)?, false),
            K::Use {
                mode: t::UseMode::Move,
                place,
            } if matches!(place.kind, K::Local(_)) => (self.place(place)?, true),
            _ => {
                let ty = self.ty(scrutinee)?;
                let x = self.temp(ty);
                let p = c::Place::Loc { x };
                self.expr_into(scrutinee, Dest::Place(p.clone(), scrutinee.node))?;
                (p, true)
            }
        })
    }

    /// The decision tree for `rows`, the code each arm runs, and the code
    /// after them.
    fn match_rows<'e>(&mut self, rows: Vec<Row<'e>>, arms: &[ArmRef<'e>], dest: Dest) -> R<()> {
        let rows = self.normalize(rows)?;
        let rows = self.hoist(rows)?;
        let leaves = self.count_leaves(rows.clone(), arms)?;

        // The code after the match, and a join point for each arm reached
        // on more than one path.
        let end = self.fresh("j");
        self.result_join(&end, &dest);
        let base = self.seg.flow.clone();
        let depth = base.scope.len();
        let mut exits = vec![];
        // The binders of an arm reached on more than one path, declared
        // inside the match: every arm ends them before the code after it.
        let mut shared = vec![];
        for (i, a) in arms.iter().enumerate() {
            // an arm whose code is a literal or a local is copied at each
            // path that reaches it, so each copy keeps that path's facts
            // (as `short_circuit` copies such an arm)
            let copied = a.guard.is_none()
                && a.name.is_none()
                && matches!(a.code, ArmCode::Expr(e) if plain_expr(e));
            // Each arm with path holds has its own lexical roots. The
            // body must live inside those holds even for an or-pattern.
            let borrowed = matches!(a.code, ArmCode::Expr(_)) && a.pat.is_some_and(binds_alias);
            if leaves[i] > 1 && !copied && !borrowed {
                for x in a.pat.map(pat_locals).unwrap_or_default() {
                    let ty = self.tys.ty(self.st, a.node, self.f_local_ty(x))?;
                    let x = self.local(x);
                    self.owned.insert(x.clone(), ty.clone());
                    self.seg.flow.scope.push(x.clone());
                    shared.push((x, ty));
                }
                exits.push(ArmExit::Join(self.fresh("j")));
            } else {
                exits.push(ArmExit::Inline);
            }
        }
        let inner = self.seg.flow.clone();
        let inner_depth = inner.scope.len();
        self.match_depths.push(depth);
        let r = self.with_drops(&end, &base.scope, |fx| {
            let mut arrivals = vec![];
            let mut written = BTreeSet::new();

            // The tree, on a path of its own that ends in jumps.
            let (tree, tree_arrives, tree_written) = {
                let child = Seg::new(inner.clone());
                let parent = mem::replace(&mut fx.seg, child);
                let r = fx.tree(
                    rows.clone(),
                    arms,
                    &exits,
                    &end,
                    inner_depth,
                    &dest,
                    &mut arrivals,
                );
                let mut child = mem::replace(&mut fx.seg, parent);
                r?;
                let tail = child.tail.take().expect("a match tree ends");
                (close(child.frames, tail), (), child.written)
            };
            let () = tree_arrives;
            written.extend(tree_written);

            // Each arm's join point: its body, then the end.
            let mut rest = tree;
            for (i, exit) in exits.iter().enumerate().rev() {
                let ArmExit::Join(j) = exit else { continue };
                let entries: Vec<Flow> = arrivals
                    .iter()
                    .filter(|(a, _)| a == j)
                    .map(|(_, f)| f.clone())
                    .collect();
                let (flow, listed) = fx.merge(&inner.scope, &entries, &written);
                let at = fx.at;
                let child = Seg::new(flow);
                let parent = mem::replace(&mut fx.seg, child);
                fx.at = arms[i].node;
                let r = fx.arm_code(
                    &arms[i].code,
                    inner_depth,
                    depth,
                    &end,
                    &dest,
                    &mut arrivals,
                );
                let mut child = mem::replace(&mut fx.seg, parent);
                fx.at = at;
                r?;
                written.extend(child.written.iter().cloned());
                let tail = child.tail.take().expect("an arm ends");
                let body = close(child.frames, tail);
                let node = fx.at;
                rest = (
                    c::Stmt::Join {
                        j: j.clone(),
                        listed,
                        params: vec![],
                        body: Box::new(body.0),
                        rest: Box::new(rest.0),
                    },
                    vec![Origin {
                        implicit_drop: false,
                        node,
                        children: vec![body.1, rest.1],
                    }],
                );
            }
            let ends: Vec<Flow> = arrivals
                .iter()
                .filter(|(a, _)| *a == end)
                .map(|(_, f)| f.clone())
                .collect();
            Ok(((rest, written), ends))
        });
        self.match_depths.pop();
        let ((mut rest, written), ends) = r?;
        for (x, ty) in shared.into_iter().rev() {
            rest.0 = c::Stmt::Var {
                x,
                ty,
                rest: Box::new(rest.0),
            };
        }
        self.seg.written.extend(written.iter().cloned());
        self.seg.flow = inner;
        if ends.is_empty() {
            self.seg.tail = Some(rest);
            return Ok(());
        }
        let (flow, listed) = self.merge(&base.scope, &ends, &written);
        let params = self.join_params(&end);
        self.push(Frame::Join {
            j: end,
            listed,
            params,
            rest,
        });
        self.seg.flow = flow;
        Ok(())
    }

    /// The code of a matched arm, then the end of what the tree decides:
    /// `inner` and `outer` are the depths `leave_to` ends to.
    fn arm_code(
        &mut self,
        code: &ArmCode,
        inner: usize,
        outer: usize,
        end: &str,
        dest: &Dest,
        arrivals: &mut Vec<(String, Flow)>,
    ) -> R<()> {
        match code {
            ArmCode::Expr(body) => {
                self.expr_into(body, dest.clone())?;
                self.leave_to(inner, outer, end, arrivals)
            }
            ArmCode::Chain(links, ce) => self.chain(links, ce, arrivals),
            ArmCode::Fail(ce) => self.chain_fail(ce, arrivals),
            ArmCode::Bound => unsupported(self.at, "a `let` whose pattern is matched inline"),
            ArmCode::Diverge(b) => {
                self.block(b, Dest::Discard)?;
                if !self.ended() {
                    return unsupported(b.node, "an `else` of `let` that finishes");
                }
                Ok(())
            }
        }
    }

    /// `if` with `let` links: the links on their own paths, each failure
    /// jumping to one join point that runs the `else`, and the join point
    /// after both branches.
    fn if_let(
        &mut self,
        links: &[t::Link],
        then: &t::Block,
        els: Option<&t::Expr>,
        name: Option<t::LocalId>,
        dest: Dest,
    ) -> R<()> {
        let end = self.fresh("j");
        self.result_join(&end, &dest);
        let je = self.fresh("j");
        let base = self.seg.flow.clone();
        let depth = base.scope.len();
        let ((rest, written), ends) = self.with_drops(&end, &base.scope, |fx| {
            let ce = ChainEnd::If {
                then,
                dest: dest.clone(),
                end: end.clone(),
                els: je.clone(),
                depth,
                name,
            };
            let ((chain, mut arrivals, mut written), entries) =
                fx.with_drops(&je, &base.scope, |fx| {
                    let mut arrivals = vec![];
                    let (chain, written) =
                        fx.path_w(|fx| fx.condition_chain(links, &ce, &mut arrivals))?;
                    let entries: Vec<Flow> = arrivals
                        .iter()
                        .filter(|(a, _)| *a == je)
                        .map(|(_, f)| f.clone())
                        .collect();
                    Ok(((chain, arrivals, written), entries))
                })?;
            let rest = if entries.is_empty() {
                chain
            } else {
                let (flow, listed) = fx.merge(&base.scope, &entries, &written);
                let child = Seg::new(flow);
                let parent = mem::replace(&mut fx.seg, child);
                let r = (|| {
                    match els {
                        Some(e) => fx.expr_into(e, dest.clone())?,
                        None => fx.unit_into(dest.clone()),
                    }
                    fx.leave_to(depth, depth, &end, &mut arrivals)
                })();
                let mut child = mem::replace(&mut fx.seg, parent);
                r?;
                written.extend(child.written.iter().cloned());
                let tail = child.tail.take().expect("an `else` ends");
                let body = close(child.frames, tail);
                (
                    c::Stmt::Join {
                        j: je.clone(),
                        listed,
                        params: vec![],
                        body: Box::new(body.0),
                        rest: Box::new(chain.0),
                    },
                    vec![Origin {
                        implicit_drop: false,
                        node: fx.at,
                        children: vec![body.1, chain.1],
                    }],
                )
            };
            let ends: Vec<Flow> = arrivals
                .iter()
                .filter(|(a, _)| *a == end)
                .map(|(_, f)| f.clone())
                .collect();
            Ok(((rest, written), ends))
        })?;
        self.seg.written.extend(written.iter().cloned());
        if ends.is_empty() {
            self.seg.tail = Some(rest);
            return Ok(());
        }
        let (flow, listed) = self.merge(&base.scope, &ends, &written);
        let params = self.join_params(&end);
        self.push(Frame::Join {
            j: end,
            listed,
            params,
            rest,
        });
        self.seg.flow = flow;
        Ok(())
    }

    /// A borrowed link holds its place through the remaining tests
    /// and the successful body. Earlier links end on any failed test.
    fn condition_chain(
        &mut self,
        links: &[t::Link],
        ce: &ChainEnd,
        arrivals: &mut Vec<(String, Flow)>,
    ) -> R<()> {
        self.level += 1;
        let result = self.chain(links, ce, arrivals);
        self.level -= 1;
        result
    }

    /// The links of a condition from the first, then where it leads.
    fn chain(
        &mut self,
        links: &[t::Link],
        ce: &ChainEnd,
        arrivals: &mut Vec<(String, Flow)>,
    ) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        let Some((link, rest)) = links.split_first() else {
            return match ce {
                ChainEnd::If {
                    then,
                    dest,
                    end,
                    depth,
                    name,
                    ..
                } => {
                    if let Some(h) = name {
                        self.named_fact(*h, then.node, true)?;
                    }
                    self.block(then, dest.clone())?;
                    self.release_aliases(self.level);
                    self.leave_to(*depth, *depth, end, arrivals)
                }
                ChainEnd::While { body, i, name, .. } => {
                    if let Some(h) = name {
                        self.named_fact(*h, body.node, true)?;
                    }
                    self.block(body, Dest::Discard)?;
                    self.continue_(*i)
                }
            };
        };
        match link {
            // `(h: c)` (`logic.facts.flow.named`): a test whose passing
            // path knows `h`, for the links after it
            t::Link::Test(cond) | t::Link::Named { test: cond, .. } => {
                let name = match link {
                    t::Link::Named { local, .. } => Some(*local),
                    _ => None,
                };
                let o = self.operand(cond)?;
                if self.ended() {
                    return Ok(());
                }
                let pass = self.path(|fx| {
                    if let Some(h) = name {
                        fx.named_fact(h, cond.node, true)?;
                    }
                    fx.chain(rest, ce, arrivals)
                })?;
                let fail = self.path(|fx| fx.chain_fail(ce, arrivals))?;
                let h = self.fresh("h");
                let at = mem::replace(&mut self.at, cond.node);
                self.end_with(
                    c::Stmt::Case {
                        o,
                        h,
                        arms: vec![
                            ("true".into(), (None, pass.0)),
                            ("false".into(), (None, fail.0)),
                        ],
                    },
                    vec![pass.1, fail.1],
                );
                self.at = at;
                Ok(())
            }
            t::Link::Let { pat, value } => {
                let (place, by_value) = self.matched(value)?;
                if self.ended() {
                    return Ok(());
                }
                let arms = [
                    ArmRef {
                        node: pat.node,
                        pat: Some(pat),
                        guard: None,
                        code: ArmCode::Chain(rest, ce.clone()),
                        name: None,
                    },
                    ArmRef {
                        node: pat.node,
                        pat: None,
                        guard: None,
                        code: ArmCode::Fail(ce.clone()),
                        name: None,
                    },
                ];
                let rows = vec![
                    Row {
                        cols: vec![Col {
                            place,
                            by_value,
                            ty: value.ty,
                            pat,
                            known: None,
                            copied: false,
                        }],
                        binds: vec![],
                        arm: 0,
                    },
                    Row {
                        cols: vec![],
                        binds: vec![],
                        arm: 1,
                    },
                ];
                let rows = self.normalize(rows)?;
                let leaves = self.count_leaves(rows.clone(), &arms)?;
                if leaves[0] <= 1 || binds_alias(pat) {
                    let depth = self.seg.flow.scope.len();
                    let exits = [ArmExit::Inline, ArmExit::Inline];
                    return self.tree(rows, &arms, &exits, "", depth, &Dest::Discard, arrivals);
                }
                // Reached on more than one path (alternatives): the rest of
                // the chain is a join point, its bindings declared first.
                let ty_of = |fx: &mut Self, x| {
                    let id = fx.f_local_ty(x);
                    fx.tys.ty(fx.st, pat.node, id)
                };
                for x in pat_locals(pat) {
                    let ty = ty_of(self, x)?;
                    self.declare(self.local(x), ty);
                }
                let scope = self.seg.flow.scope.clone();
                let depth = scope.len();
                let jc = self.fresh("j");
                let exits = [ArmExit::Join(jc.clone()), ArmExit::Inline];
                let mut here = vec![];
                let (tree, written) = self.path_w(|fx| {
                    fx.tree(rows, &arms, &exits, "", depth, &Dest::Discard, &mut here)
                })?;
                let entries: Vec<Flow> = here
                    .iter()
                    .filter(|(a, _)| *a == jc)
                    .map(|(_, f)| f.clone())
                    .collect();
                arrivals.extend(here.into_iter().filter(|(a, _)| *a != jc));
                if entries.is_empty() {
                    self.seg.tail = Some(tree);
                    return Ok(());
                }
                let (flow, listed) = self.merge(&scope, &entries, &written);
                self.push(Frame::Join {
                    j: jc,
                    listed,
                    params: vec![],
                    rest: tree,
                });
                self.seg.flow = flow;
                self.chain(rest, ce, arrivals)
            }
        }
    }

    /// A link failed: to the `else`, or out of the loop.
    fn chain_fail(&mut self, ce: &ChainEnd, arrivals: &mut Vec<(String, Flow)>) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        match ce {
            ChainEnd::If { els, depth, .. } => {
                self.release_aliases(self.level);
                self.drop_doomed(els)?;
                self.end_to(*depth)?;
                arrivals.push((els.clone(), self.seg.flow.clone()));
                self.end_with(
                    c::Stmt::Jump {
                        j: els.clone(),
                        args: vec![],
                    },
                    vec![],
                );
            }
            ChainEnd::While {
                i,
                els,
                else_entries,
                ..
            } => {
                // the name of `while h: let ..` is the body's alone
                self.release_aliases(self.level);
                let outer = self
                    .alias_holds
                    .partition_point(|(level, _)| *level < self.level);
                let ended = self.alias_holds.split_off(outer);
                let result = self.false_exit(*i, None, *els, else_entries);
                self.alias_holds.extend(ended);
                result?;
            }
        }
        Ok(())
    }

    fn hold_path(&mut self, local: t::LocalId, place: c::Place, exclusive: bool) -> String {
        // Releasing an exclusive path writes its final snapshot back to
        // the parent, even on a link that fails before the first write.
        if exclusive && let Some(parent) = root(&place) {
            self.seg.written.insert(parent.to_string());
        }
        let x = self.fresh(&HELD[1..]);
        self.push(Frame::Hold {
            x: x.clone(),
            exclusive,
            p: place,
        });
        self.aliases.insert(local, c::Place::Loc { x: x.clone() });
        x
    }

    /// `let p = e`, or `let p = e else { b }`, with a pattern that is not
    /// a name: its bindings are declared first, the tree on a path of its
    /// own, and the code after the `let` a join point a match jumps to.
    fn let_pattern(
        &mut self,
        pat: &t::Pat,
        init: &t::Expr,
        els: Option<&t::Block>,
        name: Option<t::LocalId>,
    ) -> R<()> {
        let (place, by_value) = self.matched(init)?;
        if self.ended() {
            return Ok(());
        }
        // A flat owned pattern can take its permissions directly into
        // the continuation. Ordinary locals cannot hold permissions.
        if by_value
            && name.is_none()
            && els.is_none()
            && let t::PatKind::Struct { fields, .. } = &pat.kind
            && fields.iter().any(|(_, f)| self.tys.record_ty(f.ty))
        {
            return self.take_fields(pat, init, place, fields);
        }
        // A simple reference binding always succeeds. Emit the borrow
        // here, outside any decision-tree join, so it surrounds the
        // continuation and uses the same exit paths as accessor holds.
        if let t::PatKind::Bind {
            local,
            mode,
            sub: None,
        } = &pat.kind
            && *mode != t::BindMode::ByValue
            && name.is_none()
            && els.is_none()
        {
            let x = self.hold_path(*local, place, *mode == t::BindMode::ByRefMut);
            self.holds.push(x);
            return Ok(());
        }
        for x in pat_locals(pat) {
            let ty = self.tys.ty(self.st, pat.node, self.f_local_ty(x))?;
            self.declare(self.local(x), ty);
        }
        let scope = self.seg.flow.scope.clone();
        let depth = scope.len();
        let jk = self.fresh("j");
        let mut arms = vec![ArmRef {
            node: pat.node,
            pat: Some(pat),
            guard: None,
            code: ArmCode::Bound,
            name: name.map(|h| (h, true)),
        }];
        let mut rows = vec![Row {
            cols: vec![Col {
                place,
                by_value,
                ty: init.ty,
                pat,
                known: None,
                copied: false,
            }],
            binds: vec![],
            arm: 0,
        }];
        if let Some(b) = els {
            arms.push(ArmRef {
                node: b.node,
                pat: None,
                guard: None,
                code: ArmCode::Diverge(b),
                name: None,
            });
            rows.push(Row {
                cols: vec![],
                binds: vec![],
                arm: 1,
            });
        }
        let rows = self.normalize(rows)?;
        let rows = self.hoist(rows)?;
        let scope = self.seg.flow.scope.clone();
        let exits = [ArmExit::Join(jk.clone()), ArmExit::Inline];
        let mut arrivals = vec![];
        let (tree, written) = self.path_w(|fx| {
            fx.tree(
                rows,
                &arms,
                &exits,
                "",
                depth,
                &Dest::Discard,
                &mut arrivals,
            )
        })?;
        let entries: Vec<Flow> = arrivals.into_iter().map(|(_, f)| f).collect();
        if entries.is_empty() {
            self.seg.tail = Some(tree);
            return Ok(());
        }
        let (flow, listed) = self.merge(&scope, &entries, &written);
        // `h: let p = e else {..};`: each path where `p` matched passes
        // the proof that it did (`ops.match.named.let`)
        let params = match name {
            Some(h) => {
                let prop = self.named_prop(h, pat.node, true)?;
                vec![(
                    self.local(h),
                    c::LogicalTy::Ty {
                        r#type: self.id(&prop),
                    },
                )]
            }
            None => vec![],
        };
        self.push(Frame::Join {
            j: jk,
            listed,
            params,
            rest: tree,
        });
        self.seg.flow = flow;
        // Every successful path agrees on a place for each alias. Begin
        // the holds at the common continuation, after the decision tree
        // has finished reading the scrutinee and before any use.
        for (x, mode) in pat_bindings(pat) {
            if mode != t::BindMode::ByValue {
                let Some(place) = self.aliases.get(&x).cloned() else {
                    return unsupported(pat.node, "a reference pattern without a matched place");
                };
                let h = self.hold_path(x, place, mode == t::BindMode::ByRefMut);
                self.holds.push(h);
            }
        }
        Ok(())
    }

    fn f_local_ty(&self, x: t::LocalId) -> t::TyId {
        self.locals[x.0 as usize].ty
    }

    /// End what the path declared since the match's arms' join points
    /// and jump to the end, declared since the match began.
    fn leave_to(
        &mut self,
        inner: usize,
        outer: usize,
        end: &str,
        arrivals: &mut Vec<(String, Flow)>,
    ) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        self.drop_doomed(end)?;
        self.end_to(inner)?;
        self.end_to(outer)?;
        let jump = self.jump(end.to_string())?;
        arrivals.push((end.to_string(), self.seg.flow.clone()));
        self.end_with(jump, vec![]);
        Ok(())
    }

    /// Split or-patterns, drop wildcards, pass through dereferences, and
    /// record bindings, until each column is a test or a product.
    fn normalize<'e>(&self, rows: Vec<Row<'e>>) -> R<Vec<Row<'e>>> {
        let mut out = vec![];
        let mut work: Vec<Row<'e>> = rows.into_iter().rev().collect();
        while let Some(mut row) = work.pop() {
            let mut i = 0;
            let mut split = None;
            while i < row.cols.len() {
                let col = row.cols[i].clone();
                match &col.pat.kind {
                    t::PatKind::Wild => {
                        row.cols.remove(i);
                    }
                    t::PatKind::Deref(inner) => {
                        row.cols[i].pat = inner;
                    }
                    t::PatKind::Bind { local, mode, sub } => {
                        let how = match mode {
                            t::BindMode::ByValue if col.by_value => Binding::Value,
                            t::BindMode::ByValue => Binding::Read,
                            _ if col.copied => {
                                return unsupported(
                                    col.pat.node,
                                    "a binding by reference to an element of an array",
                                );
                            }
                            t::BindMode::ByRefMut => Binding::Alias(true),
                            t::BindMode::ByRef => Binding::Alias(false),
                        };
                        row.binds.push((*local, col.place.clone(), how));
                        match sub {
                            Some(p) => row.cols[i].pat = p,
                            None => {
                                row.cols.remove(i);
                            }
                        }
                    }
                    t::PatKind::Or(alts) => {
                        split = Some((i, alts));
                        break;
                    }
                    t::PatKind::Lit(_)
                    | t::PatKind::Range { .. }
                    | t::PatKind::Variant { .. }
                    | t::PatKind::Tuple(_)
                    | t::PatKind::Struct { .. }
                    | t::PatKind::Slice { .. } => i += 1,
                }
            }
            match split {
                None => out.push(row),
                Some((i, alts)) => {
                    for alt in alts.iter().rev() {
                        let mut r = row.clone();
                        r.cols[i].pat = alt;
                        work.push(r);
                    }
                }
            }
        }
        Ok(out)
    }

    /// How many paths of the tree reach each arm, found by building the
    /// tree's shape without writing it.
    fn count_leaves(&mut self, rows: Vec<Row>, arms: &[ArmRef]) -> R<Vec<usize>> {
        let mut counts = vec![0; arms.len()];
        let mut work = vec![rows];
        while let Some(rows) = work.pop() {
            let Some(first) = rows.first() else { continue };
            if first.cols.is_empty() {
                counts[first.arm] += 1;
                if arms[first.arm].guard.is_some() {
                    work.push(rows[1..].to_vec());
                }
                continue;
            }
            let col = first.cols[0].clone();
            match self.step(&col)? {
                Step::Product(fields) => work.push(self.expand(rows, &col, &fields)?),
                Step::Elems(n) => {
                    let proof = self.id(&c::TmTree::Hole { id: 0 });
                    work.push(
                        self.expand_elems(rows, &col, n, |i| elem_place(&col.place, i, 0, proof))?,
                    )
                }
                Step::Test(ctors) => {
                    for (v, n) in &ctors {
                        work.push(
                            self.specialize(&rows, &col, v, *n, |i| {
                                payload_place(&col.place, v, i)
                            })?,
                        );
                    }
                }
                Step::Compare => match self.compare_split(&rows, &col)? {
                    Split::Matched(rows) => work.push(rows),
                    Split::Test { yes, no, .. } => {
                        work.push(yes);
                        work.push(no);
                    }
                },
            }
        }
        Ok(counts)
    }

    /// Write the tree for `rows` on the current path.
    #[allow(clippy::too_many_arguments)]
    fn tree<'e>(
        &mut self,
        rows: Vec<Row<'e>>,
        arms: &[ArmRef<'e>],
        exits: &[ArmExit],
        end: &str,
        depth: usize,
        dest: &Dest,
        arrivals: &mut Vec<(String, Flow)>,
    ) -> R<()> {
        let Some(first) = rows.first() else {
            // No row matches here: the match is exhaustive, so no value
            // reaches this path.
            return unsupported(self.at, "a match whose last case is unreachable");
        };
        if first.cols.is_empty() {
            return self.leaf(rows, arms, exits, end, depth, dest, arrivals);
        }
        let col = first.cols[0].clone();
        match self.step(&col)? {
            Step::Product(fields) => {
                if col.by_value {
                    self.open_product(&col)?;
                }
                let rows = self.expand(rows, &col, &fields)?;
                self.tree(rows, arms, exits, end, depth, dest, arrivals)
            }
            Step::Elems(n) => {
                let rows = self.copy_elems(rows, &col, n)?;
                self.tree(rows, arms, exits, end, depth, dest, arrivals)
            }
            Step::Compare => match self.compare_split(&rows, &col)? {
                Split::Matched(rows) => self.tree(rows, arms, exits, end, depth, dest, arrivals),
                Split::Test { op, value, yes, no } => {
                    let ty = self.tys.ty(self.st, col.pat.node, col.ty)?;
                    let at = mem::replace(&mut self.at, col.pat.node);
                    let r = (|| {
                        let Some(k) = ranges::decode(&ty, value) else {
                            return unsupported(col.pat.node, "a literal pattern of this type");
                        };
                        let Some((g, sig)) =
                            prim_sig(self.st, op, &[ty.clone(), ty.clone()], &c::Ty::Bool)
                        else {
                            return unsupported(col.pat.node, "a literal pattern of this type");
                        };
                        self.prims.insert(g.clone(), sig);
                        let b = self.temp(c::Ty::Bool);
                        self.write(
                            c::Place::Loc { x: b.clone() },
                            c::RVal::Call {
                                f: c::Target {
                                    callee: c::Callee::Fn { g },
                                    types: vec![],
                                    indices: vec![],
                                },
                                args: vec![
                                    c::Arg::Val {
                                        o: c::Operand::Copy {
                                            p: col.place.clone(),
                                        },
                                    },
                                    c::Arg::Val {
                                        o: c::Operand::Const { c: k },
                                    },
                                ],
                                largs: vec![],
                                binds: vec![],
                                apart: vec![],
                            },
                        );
                        Ok(b)
                    })();
                    self.at = at;
                    let b = r?;
                    let pass =
                        self.path(|fx| fx.tree(yes, arms, exits, end, depth, dest, arrivals))?;
                    let fail =
                        self.path(|fx| fx.tree(no, arms, exits, end, depth, dest, arrivals))?;
                    let h = self.fresh("h");
                    let at = mem::replace(&mut self.at, col.pat.node);
                    self.end_with(
                        c::Stmt::Case {
                            o: c::Operand::Copy {
                                p: c::Place::Loc { x: b },
                            },
                            h,
                            arms: vec![
                                ("true".into(), (None, pass.0)),
                                ("false".into(), (None, fail.0)),
                            ],
                        },
                        vec![pass.1, fail.1],
                    );
                    self.at = at;
                    Ok(())
                }
            },
            Step::Test(ctors) => {
                let ty = self.tys.ty(self.st, col.pat.node, col.ty)?;
                if self.is_union(&ty) {
                    return self
                        .union_test(rows, &col, &ctors, arms, exits, end, depth, dest, arrivals);
                }
                let h = self.fresh("h");
                let is_bool = ty == c::Ty::Bool;
                let mut outs = vec![];
                let mut origins = vec![];
                let operand = if col.by_value && !is_bool {
                    Some(c::Operand::Move {
                        p: col.place.clone(),
                    })
                } else if is_bool {
                    Some(c::Operand::Copy {
                        p: col.place.clone(),
                    })
                } else {
                    // A case on a place keeps its content (`core.check.case`).
                    None
                };
                // By value, an arm moves the place where a row reads its
                // payload. Where one arm moves a value that is not plain,
                // every arm moves it (`values.match.move`), binding the whole
                // payload; what no row reads is dropped as the arm ends.
                let by_value = operand.is_some() && !is_bool;
                let mut plans = Vec::new();
                for (v, n) in &ctors {
                    let binds: Vec<String> = if by_value {
                        (0..*n).map(|_| self.fresh("p")).collect()
                    } else {
                        vec![]
                    };
                    let read = by_value
                        && self
                            .specialize(&rows, &col, v, *n, |i| c::Place::Loc {
                                x: binds[i].clone(),
                            })
                            .is_ok_and(|sub| {
                                sub.iter().any(|r| {
                                    r.binds
                                        .iter()
                                        .any(|c| binds.iter().any(|b| mentions(&c.1, b)))
                                })
                            });
                    plans.push((v, *n, binds, read));
                }
                let every = by_value && plans.iter().any(|p| p.3) && !self.plain(&ty);
                // Where no arm moves the value, a case on its place tests it
                // and keeps it whole for what the arms bind
                // (`core.check.case`).
                let operand = if by_value && !plans.iter().any(|p| p.3) {
                    None
                } else {
                    operand
                };
                for (v, n, mut binds, read) in plans {
                    let moving = read || every;
                    let sub = if moving {
                        self.specialize(&rows, &col, v, n, |i| c::Place::Loc {
                            x: binds[i].clone(),
                        })?
                    } else {
                        binds.clear();
                        self.specialize(&rows, &col, v, n, |i| payload_place(&col.place, v, i))?
                    };
                    let mut flow = self.seg.flow.clone();
                    if moving {
                        if let c::Place::Loc { x } = &col.place {
                            flow.whole.remove(x);
                        }
                        // What the arm leaves of the payload is dropped as it
                        // ends (`values.match.move`).
                        for (x, u) in binds.iter().zip(self.payload_tys(&ty, v, n)?) {
                            self.owned.insert(x.clone(), u);
                        }
                    }
                    for x in &binds {
                        flow.scope.push(x.clone());
                        flow.whole.insert(x.clone());
                    }
                    let child = Seg::new(flow);
                    let parent = mem::replace(&mut self.seg, child);
                    let r = self.tree(sub, arms, exits, end, depth, dest, arrivals);
                    let mut child = mem::replace(&mut self.seg, parent);
                    r?;
                    self.seg.written.extend(child.written.iter().cloned());
                    let tail = child.tail.take().expect("a case arm ends");
                    let (stmt, chain) = close(child.frames, tail);
                    origins.push(chain);
                    outs.push((v.clone(), moving.then_some(binds), stmt));
                }
                let stmt = match operand {
                    Some(o) => c::Stmt::Case {
                        o,
                        h,
                        // A moving arm lists its binders, `V()` included
                        // (RFC 0034); one that leaves the value is `V =>`.
                        arms: outs.into_iter().map(|(v, b, s)| (v, (b, s))).collect(),
                    },
                    None => c::Stmt::CasePlace {
                        exclusive: false,
                        p: col.place.clone(),
                        h,
                        arms: outs.into_iter().map(|(v, _, s)| (v, s)).collect(),
                    },
                };
                let at = mem::replace(&mut self.at, col.pat.node);
                self.end_with(stmt, origins);
                self.at = at;
                Ok(())
            }
        }
    }

    /// A union type (`types.union`): an enum whose tag is logical.
    fn is_union(&self, ty: &c::Ty) -> bool {
        matches!(ty, c::Ty::Named { name, .. }
            if self.tys.env.adts.1.iter().any(|e| e.name == *name && e.union))
    }

    /// Whether an arm's code is `unreachable(_)`: a call of the language
    /// item "unreachable" whose proof is left to find.
    fn unreachable_arm(&self, code: &ArmCode<'_>) -> bool {
        let ArmCode::Expr(e) = code else {
            return false;
        };
        matches!(&e.kind, t::ExprKind::Call { callee, args, .. }
            if self.tys.env.unreachable_fns.contains(&self.tys.path(callee.item))
                && matches!(args.as_slice(), [p] if matches!(p.kind, t::ExprKind::Hole)))
    }

    /// The test of a union's variant (`ops.union`): a union has no tag to
    /// branch on, so every variant but one must lead only to
    /// `unreachable(_)` arms. The one left is fixed by `select`, its proof
    /// a hole the search fills from the facts in scope; by value, the
    /// union moves into its payload's locals (`core.check.select`).
    #[allow(clippy::too_many_arguments)]
    fn union_test<'e>(
        &mut self,
        rows: Vec<Row<'e>>,
        col: &Col<'e>,
        ctors: &[(String, usize)],
        arms: &[ArmRef<'e>],
        exits: &[ArmExit],
        end: &str,
        depth: usize,
        dest: &Dest,
        arrivals: &mut Vec<(String, Flow)>,
    ) -> R<()> {
        let ty = self.tys.ty(self.st, col.pat.node, col.ty)?;
        let mut reachable = vec![];
        for (v, n) in ctors {
            let sub = self.specialize(&rows, col, v, *n, |i| payload_place(&col.place, v, i))?;
            if !sub.iter().all(|r| self.unreachable_arm(&arms[r.arm].code)) {
                reachable.push((v.clone(), *n));
            }
        }
        let [(v, n)] = reachable.as_slice() else {
            return unsupported(
                col.pat.node,
                "a match on a union with more than one arm that is not `unreachable(_)`",
            );
        };
        let (v, n) = (v.clone(), *n);
        let id = self.next_id;
        self.next_id += 1;
        let proof = self.id(&c::TmTree::Hole { id });
        let at = mem::replace(&mut self.at, col.pat.node);
        let sub = if col.by_value {
            let binds: Vec<String> = (0..n).map(|_| self.fresh("p")).collect();
            let h = self.fresh("h");
            self.push(Frame::SelectVal {
                implicit_drop: false,
                o: c::Operand::Move {
                    p: col.place.clone(),
                },
                v: v.clone(),
                proof,
                h,
                binds: binds.clone(),
            });
            if let c::Place::Loc { x } = &col.place {
                self.seg.flow.whole.remove(x);
            }
            // What the arm leaves of the payload is dropped as it ends
            // (`values.match.move`).
            for (x, u) in binds.iter().zip(self.payload_tys(&ty, &v, n)?) {
                self.owned.insert(x.clone(), u);
                self.seg.flow.scope.push(x.clone());
                self.seg.flow.whole.insert(x.clone());
            }
            self.specialize(&rows, col, &v, n, |i| c::Place::Loc {
                x: binds[i].clone(),
            })?
        } else {
            self.push(Frame::Select {
                p: col.place.clone(),
                v: v.clone(),
                proof,
            });
            self.specialize(&rows, col, &v, n, |i| payload_place(&col.place, &v, i))?
        };
        self.at = at;
        self.tree(sub, arms, exits, end, depth, dest, arrivals)
    }

    /// The runtime payload types of variant `v` of the enum type `ty`.
    fn payload_tys(&self, ty: &c::Ty, v: &str, n: usize) -> R<Vec<c::Ty>> {
        let c::Ty::Named { name, args, .. } = ty else {
            return unsupported(self.at, "matching a value of this type");
        };
        let Some(e) = self.tys.env.adts.1.iter().find(|e| e.name == *name) else {
            return unsupported(self.at, "matching a value of this type");
        };
        let sigma: Vec<(String, c::Ty)> = e
            .type_params
            .iter()
            .map(|q| q.name.clone())
            .zip(args.iter().cloned())
            .collect();
        let us: Vec<c::Ty> = e
            .variants
            .iter()
            .find(|(w, _)| w == v)
            .map(|(_, us)| {
                us.iter()
                    .filter(|u| !u.is_logical())
                    .map(|u| u.subst_types(&sigma))
                    .collect()
            })
            .unwrap_or_default();
        if us.len() != n {
            return unsupported(self.at, "matching a value of this type");
        }
        Ok(us)
    }

    /// The first row matches: bind, test its guard, and go to its body.
    #[allow(clippy::too_many_arguments)]
    fn leaf<'e>(
        &mut self,
        rows: Vec<Row<'e>>,
        arms: &[ArmRef<'e>],
        exits: &[ArmExit],
        end: &str,
        depth: usize,
        dest: &Dest,
        arrivals: &mut Vec<(String, Flow)>,
    ) -> R<()> {
        let row = &rows[0];
        let arm = &arms[row.arm];
        let at = mem::replace(&mut self.at, arm.node);
        let bound_from = self.seg.flow.scope.len();
        let outer_holds = self.alias_holds.len();
        let chain_scope = matches!(arm.code, ArmCode::Chain(..));
        let arm_scope = matches!(arm.code, ArmCode::Expr(_))
            && row
                .binds
                .iter()
                .any(|(_, _, b)| matches!(b, Binding::Alias(_)));
        if arm_scope {
            self.level += 1;
        }
        for (x, place, how) in &row.binds {
            if let Binding::Alias(exclusive) = how {
                if arm_scope || chain_scope {
                    let h = self.hold_path(*x, place.clone(), *exclusive);
                    self.seg.flow.whole.insert(h.clone());
                    self.alias_holds.push((self.level, h));
                    continue;
                }
                // the same place on every path to the arm
                match self.aliases.get(x) {
                    Some(p) if p != place => {
                        return unsupported(
                            arm.node,
                            "a binding by reference to different places on different paths",
                        );
                    }
                    _ => self.aliases.insert(*x, place.clone()),
                };
                continue;
            }
            let name = self.local(*x);
            let ty = self.tys.ty(self.st, arm.node, self.f_local_ty(*x))?;
            let o = if self.copy(&ty) {
                c::Operand::Copy { p: place.clone() }
            } else if *how == Binding::Value {
                self.moved(arm.node, place)?;
                c::Operand::Move { p: place.clone() }
            } else {
                return unsupported(arm.node, "moving a value out of a matched place");
            };
            if let ArmExit::Inline = exits[row.arm] {
                self.declare(name.clone(), ty);
            }
            self.write(c::Place::Loc { x: name }, c::RVal::Use { o });
        }
        // a named `let .. else` passes its proof to the join point after it
        let passed = matches!(arm.code, ArmCode::Bound) && arm.name.is_some();
        if let (Some((h, holds)), false) = (arm.name, passed) {
            if let ArmExit::Join(_) = exits[row.arm] {
                return unsupported(arm.node, "a named arm reached on more than one path");
            }
            // with a guard, the name proves it too: its fact is where the
            // guard has held (`ops.match.named`)
            if arm.guard.is_none() {
                self.named_fact(h, arm.node, holds)?;
            }
        }
        self.at = at;
        let go = |fx: &mut Self, arrivals: &mut Vec<(String, Flow)>| -> R<()> {
            match &exits[row.arm] {
                ArmExit::Inline => {
                    let outer = fx.match_depths.last().copied().unwrap_or(depth);
                    if arm_scope && let ArmCode::Expr(body) = &arm.code {
                        fx.expr_into(body, dest.clone())?;
                        fx.release_aliases(fx.level);
                        fx.leave_to(depth, outer.min(depth), end, arrivals)?;
                    } else {
                        fx.arm_code(&arm.code, depth, outer.min(depth), end, dest, arrivals)?;
                    }
                }
                ArmExit::Join(j) => {
                    if !fx.ended() {
                        // the proof is found where the match's facts
                        // still stand, before its temporaries end
                        let args = match arm.name {
                            Some((h, holds)) if passed => {
                                fx.named_fact(h, arm.node, holds)?;
                                let x = fx.local(h);
                                vec![c::LArg::Term {
                                    t: fx.id(&c::TmTree::Var { x }),
                                }]
                            }
                            _ => vec![],
                        };
                        fx.end_to(depth)?;
                        arrivals.push((j.clone(), fx.seg.flow.clone()));
                        fx.end_with(c::Stmt::Jump { j: j.clone(), args }, vec![]);
                    }
                }
            }
            Ok(())
        };
        let leave_arm = |fx: &mut Self| {
            if arm_scope || chain_scope {
                fx.alias_holds.truncate(outer_holds);
            }
            if arm_scope {
                fx.level -= 1;
            }
        };
        let Some(guard) = arm.guard else {
            let result = go(self, arrivals);
            leave_arm(self);
            return result;
        };
        let o = self.operand(guard)?;
        if self.ended() {
            leave_arm(self);
            return Ok(());
        }
        let h = self.fresh("h");
        let pass = {
            let child = Seg::new(self.seg.flow.clone());
            let parent = mem::replace(&mut self.seg, child);
            let r = match arm.name {
                Some((h, holds)) => self
                    .named_fact(h, arm.node, holds)
                    .and_then(|()| go(self, arrivals)),
                None => go(self, arrivals),
            };
            let mut child = mem::replace(&mut self.seg, parent);
            r?;
            self.seg.written.extend(child.written.iter().cloned());
            let tail = child.tail.take().expect("a guarded arm ends");
            close(child.frames, tail)
        };
        let fail = {
            let child = Seg::new(self.seg.flow.clone());
            let parent = mem::replace(&mut self.seg, child);
            if arm_scope {
                self.release_aliases(self.level);
            }
            leave_arm(self);
            let r = self.end_to(bound_from).and_then(|()| {
                self.tree(rows[1..].to_vec(), arms, exits, end, depth, dest, arrivals)
            });
            let mut child = mem::replace(&mut self.seg, parent);
            r?;
            self.seg.written.extend(child.written.iter().cloned());
            let tail = child.tail.take().expect("a failed guard goes on");
            close(child.frames, tail)
        };
        let at = mem::replace(&mut self.at, guard.node);
        self.end_with(
            c::Stmt::Case {
                o,
                h,
                arms: vec![
                    ("true".into(), (None, pass.0)),
                    ("false".into(), (None, fail.0)),
                ],
            },
            vec![pass.1, fail.1],
        );
        self.at = at;
        Ok(())
    }

    /// A named arm's proof (`ops.match.named`): a fact `h` of the arm's
    /// proposition, its proof a hole the search fills where the arm's
    /// bindings and the match's case facts are known.
    fn named_fact(&mut self, h: t::LocalId, at: t::NodeId, holds: bool) -> R<()> {
        let r#type = self.named_prop(h, at, holds)?;
        let id = self.next_id;
        self.next_id += 1;
        self.let_fact(self.local(h), &r#type, &c::TmTree::Hole { id });
        Ok(())
    }

    /// The proposition a name proves (`holds`) or refutes, and the name
    /// a logical one from here on.
    fn named_prop(&mut self, h: t::LocalId, at: t::NodeId, holds: bool) -> R<c::TmTree> {
        let t::Ty::Proof(p) = self.tys.d.ty(self.f_local_ty(h)) else {
            return unsupported(at, "a name of this type");
        };
        let prop = self.logic_term(self.tys.d.term(*p))?;
        if !self.contract.contains(&h) {
            self.contract.push(h);
        }
        Ok(if holds { prop } else { c::tree::not_prop(prop) })
    }

    /// Take apart a product the tree matches by value: a `!Discard`
    /// struct is destructed, which consumes it (`core.check.destruct`);
    /// any other is opened.
    fn open_product(&mut self, col: &Col) -> R<()> {
        let at = mem::replace(&mut self.at, col.pat.node);
        let p = col.place.clone();
        if self.linear_struct(&col.ty) {
            let c::Place::Loc { x } = &p else {
                self.at = at;
                return unsupported(
                    col.pat.node,
                    "taking apart a `!Discard` struct inside another value",
                );
            };
            // It is open now, every field whole.
            if self.seg.flow.whole.remove(x) {
                self.seg.flow.open.insert(x.clone(), Opened::new());
            }
            self.push(Frame::Destruct { p });
        } else {
            self.open_place(&p);
        }
        self.at = at;
        Ok(())
    }

    /// Take apart, before the join points of a tree are declared, the
    /// products its first row starts with: they are taken apart on every
    /// path, so each arrival has them as the join point does.
    fn hoist<'e>(&mut self, mut rows: Vec<Row<'e>>) -> R<Vec<Row<'e>>> {
        loop {
            let Some(col) = rows.first().and_then(|r| r.cols.first()).cloned() else {
                return Ok(rows);
            };
            let Step::Product(fields) = self.step(&col)? else {
                return Ok(rows);
            };
            if col.by_value {
                self.open_product(&col)?;
            }
            rows = self.expand(rows, &col, &fields)?;
        }
    }

    /// How the first row's literal or range at `col` splits `rows`: by
    /// `==` for a literal, else by the end of its range that the values
    /// still possible do not already meet.
    fn compare_split<'e>(&mut self, rows: &[Row<'e>], col: &Col<'e>) -> R<Split<'e>> {
        let ty = self.tys.ty(self.st, col.pat.node, col.ty)?;
        let Some(all) = Values::of(&ty) else {
            return unsupported(col.pat.node, "a literal pattern of this type");
        };
        let known = col.known.clone().unwrap_or_else(|| all.clone());
        let Some((lo, hi)) = ranges::interval(&ty, &all, &col.pat.kind) else {
            return unsupported(col.pat.node, "a literal pattern of this type");
        };
        if known.inside(lo, hi) {
            return Ok(Split::Matched(self.refine(rows, col, &ty, &all, &known)?));
        }
        let (op, value, yes, no) = if lo == hi {
            (
                t::PrimOp::Eq,
                lo,
                known.within(lo, hi),
                known.outside(lo, hi),
            )
        } else if known.min().is_some_and(|m| lo > m) {
            (
                t::PrimOp::Ge,
                lo,
                known.within(lo, u128::MAX),
                known.outside(lo, u128::MAX),
            )
        } else {
            (t::PrimOp::Le, hi, known.within(0, hi), known.outside(0, hi))
        };
        Ok(Split::Test {
            op,
            value,
            yes: self.refine(rows, col, &ty, &all, &yes)?,
            no: self.refine(rows, col, &ty, &all, &no)?,
        })
    }

    /// The rows that may match where the place of `col` holds one of
    /// `known`: a row whose literal or range there covers all of them no
    /// longer tests it, one that covers none of them is dropped.
    fn refine<'e>(
        &self,
        rows: &[Row<'e>],
        col: &Col<'e>,
        ty: &c::Ty,
        all: &Values,
        known: &Values,
    ) -> R<Vec<Row<'e>>> {
        let mut out = vec![];
        for row in rows {
            let mut row = row.clone();
            if let Some(i) = row.cols.iter().position(|c| c.place == col.place) {
                let p = row.cols[i].pat;
                let Some((a, b)) = ranges::interval(ty, all, &p.kind) else {
                    return unsupported(p.node, "a literal pattern of this type");
                };
                if known.within(a, b).is_empty() {
                    continue;
                }
                if known.inside(a, b) {
                    row.cols.remove(i);
                } else {
                    row.cols[i].known = Some(known.clone());
                }
            }
            out.push(row);
        }
        Ok(out)
    }

    /// Run `f` on a path of its own from the current flow, which it ends.
    fn path(&mut self, f: impl FnOnce(&mut Self) -> R<()>) -> R<Closed> {
        Ok(self.path_w(f)?.0)
    }

    /// The same, with the locals of enclosing scopes the path writes.
    fn path_w(&mut self, f: impl FnOnce(&mut Self) -> R<()>) -> R<(Closed, BTreeSet<String>)> {
        let child = Seg::new(self.seg.flow.clone());
        let parent = mem::replace(&mut self.seg, child);
        let r = f(self);
        let mut child = mem::replace(&mut self.seg, parent);
        r?;
        self.seg.written.extend(child.written.iter().cloned());
        let tail = child.tail.take().expect("a path ends");
        Ok((close(child.frames, tail), child.written))
    }

    /// What the column's pattern asks of its place.
    fn step(&mut self, col: &Col) -> R<Step> {
        Ok(match &col.pat.kind {
            t::PatKind::Tuple(ps) => Step::Product((0..ps.len()).map(|i| i.to_string()).collect()),
            t::PatKind::Struct { .. } => {
                let c::Ty::Named { name, .. } = self.tys.ty(self.st, col.pat.node, col.ty)? else {
                    return unsupported(col.pat.node, "a struct pattern of this type");
                };
                let Some(d) = self.tys.env.structs.get(&name) else {
                    return unsupported(col.pat.node, "a struct pattern of this type");
                };
                Step::Product(d.fields.iter().map(|f| f.0.clone()).collect())
            }
            t::PatKind::Slice { .. } => {
                let t::Ty::Array {
                    elem,
                    len: t::LenKey::Lit(n),
                } = self.tys.d.ty(col.ty)
                else {
                    return unsupported(col.pat.node, "a slice pattern on a slice");
                };
                let elem = self.tys.ty(self.st, col.pat.node, *elem)?;
                if !self.tys.env.classes(&self.scope).copy(&elem) {
                    return unsupported(
                        col.pat.node,
                        "a slice pattern on an array whose elements are not `Copy`",
                    );
                }
                Step::Elems(*n)
            }
            t::PatKind::Lit(t::Lit::Bool(_)) => {
                Step::Test(vec![("true".into(), 0), ("false".into(), 0)])
            }
            t::PatKind::Lit(_) | t::PatKind::Range { .. } => Step::Compare,
            t::PatKind::Variant { .. } => {
                let c::Ty::Named { name, .. } = self.tys.ty(self.st, col.pat.node, col.ty)? else {
                    return unsupported(col.pat.node, "a variant pattern of this type");
                };
                let Some(vs) = self.tys.env.enums.get(&name) else {
                    return unsupported(col.pat.node, "a variant pattern of this type");
                };
                Step::Test(vs.clone())
            }
            _ => return unsupported(col.pat.node, "this pattern"),
        })
    }

    /// Split the place of `col` into its fields in every row.
    fn expand<'e>(&self, rows: Vec<Row<'e>>, col: &Col<'e>, fields: &[String]) -> R<Vec<Row<'e>>> {
        let mut out = vec![];
        for mut row in rows {
            if let Some(i) = row.cols.iter().position(|c| c.place == col.place) {
                let c0 = row.cols.remove(i);
                let subs: Vec<(String, &'e t::Pat)> = match &c0.pat.kind {
                    t::PatKind::Tuple(ps) => ps
                        .iter()
                        .enumerate()
                        .map(|(i, p)| (i.to_string(), p))
                        .collect(),
                    t::PatKind::Struct { fields: fs, .. } => {
                        fs.iter().map(|(f, p)| (f.clone(), p)).collect()
                    }
                    _ => return unsupported(c0.pat.node, "this pattern"),
                };
                let mut new = vec![];
                for f in fields {
                    if let Some((_, p)) = subs.iter().find(|s| &s.0 == f) {
                        new.push(Col {
                            place: c::Place::Field {
                                p: Box::new(c0.place.clone()),
                                f: f.clone(),
                            },
                            by_value: col.by_value,
                            ty: p.ty,
                            pat: p,
                            known: None,
                            copied: c0.copied,
                        });
                    }
                }
                row.cols.splice(i..i, new);
            }
            out.push(row);
        }
        self.normalize(out)
    }

    /// The indices of an array of `n` elements that the slice patterns at
    /// the place of `col` name, each with the pattern a row gives it.
    fn elem_subs<'e>(
        &self,
        row: &Row<'e>,
        col: &Col<'e>,
        n: u64,
    ) -> R<Option<Vec<(u64, &'e t::Pat)>>> {
        let Some(c0) = row.cols.iter().find(|c| c.place == col.place) else {
            return Ok(None);
        };
        let t::PatKind::Slice {
            prefix,
            rest,
            suffix,
        } = &c0.pat.kind
        else {
            return unsupported(c0.pat.node, "this pattern");
        };
        if let Some(r) = rest
            && !matches!(r.kind, t::PatKind::Wild)
        {
            return unsupported(r.node, "binding the rest of an array");
        }
        let after = n - suffix.len() as u64;
        Ok(Some(
            (0..).zip(prefix).chain((after..).zip(suffix)).collect(),
        ))
    }

    /// Split the array place of `col` into the elements at `place(i)`.
    fn expand_elems<'e>(
        &self,
        rows: Vec<Row<'e>>,
        col: &Col<'e>,
        n: u64,
        place: impl Fn(u64) -> c::Place,
    ) -> R<Vec<Row<'e>>> {
        let mut out = vec![];
        for mut row in rows {
            if let Some(subs) = self.elem_subs(&row, col, n)? {
                let i = row
                    .cols
                    .iter()
                    .position(|c| c.place == col.place)
                    .expect("found");
                row.cols.remove(i);
                let new = subs.into_iter().map(|(k, p)| Col {
                    place: place(k),
                    by_value: true,
                    ty: p.ty,
                    pat: p,
                    known: None,
                    copied: true,
                });
                row.cols.splice(i..i, new);
            }
            out.push(row);
        }
        self.normalize(out)
    }

    /// Copy each element some row names out of the array place of `col`
    /// into a temporary of its own, its bound a hole
    /// (`core.check.element`), and split the rows onto them: an element
    /// place is only ever copied, so what the rows test or bind is a
    /// copy.
    fn copy_elems<'e>(&mut self, rows: Vec<Row<'e>>, col: &Col<'e>, n: u64) -> R<Vec<Row<'e>>> {
        let mut named = BTreeSet::new();
        for row in &rows {
            if let Some(subs) = self.elem_subs(row, col, n)? {
                named.extend(subs.iter().map(|s| s.0));
            }
        }
        let t::Ty::Array { elem, .. } = self.tys.d.ty(col.ty) else {
            return unsupported(col.pat.node, "a slice pattern on a slice");
        };
        let elem = self.tys.ty(self.st, col.pat.node, *elem)?;
        let width = self.tys.env.pointer_width;
        let at = mem::replace(&mut self.at, col.pat.node);
        let mut temps = BTreeMap::new();
        for k in named {
            let x = self.temp(elem.clone());
            let id = self.next_id;
            self.next_id += 1;
            let proof = self.id(&c::TmTree::Hole { id });
            let p = elem_place(&col.place, k, width, proof);
            self.write(
                c::Place::Loc { x: x.clone() },
                c::RVal::Use {
                    o: c::Operand::Copy { p },
                },
            );
            temps.insert(k, c::Place::Loc { x });
        }
        self.at = at;
        self.expand_elems(rows, col, n, |k| temps[&k].clone())
    }

    /// The rows that agree with variant `v` at the place of `col`, its
    /// payload's fields at the places `field` names.
    fn specialize<'e>(
        &self,
        rows: &[Row<'e>],
        col: &Col<'e>,
        v: &str,
        n: usize,
        field: impl Fn(usize) -> c::Place,
    ) -> R<Vec<Row<'e>>> {
        let by_value = col.by_value && !matches!(col.pat.kind, t::PatKind::Lit(_));
        let mut out = vec![];
        for row in rows {
            let mut row = row.clone();
            if let Some(i) = row.cols.iter().position(|c| c.place == col.place) {
                let c0 = row.cols.remove(i);
                match &c0.pat.kind {
                    t::PatKind::Lit(t::Lit::Bool(b)) => {
                        if (*b && v != "true") || (!*b && v != "false") {
                            continue;
                        }
                    }
                    t::PatKind::Variant { variant, fields } => {
                        if variant != v {
                            continue;
                        }
                        if fields.len() != n {
                            return unsupported(c0.pat.node, "a variant with logical fields");
                        }
                        let new: Vec<Col> = fields
                            .iter()
                            .enumerate()
                            .map(|(k, p)| Col {
                                place: field(k),
                                by_value,
                                ty: p.ty,
                                pat: p,
                                known: None,
                                copied: c0.copied,
                            })
                            .collect();
                        row.cols.splice(i..i, new);
                    }
                    _ => return unsupported(c0.pat.node, "this pattern"),
                }
            }
            out.push(row);
        }
        self.normalize(out)
    }
}

enum Step {
    Product(Vec<String>),
    /// A slice pattern on an array of `n` `Copy` elements: the elements it
    /// names are copied out, each at an index shown in bounds.
    Elems(u64),
    Test(Vec<(String, usize)>),
    /// A literal or range on an integer or `char`: tested by comparisons.
    Compare,
}

/// What a comparison column does with the rows: the first row's pattern
/// holds of every value the place may still have, or one comparison of
/// the place with `value` splits them.
enum Split<'e> {
    Matched(Vec<Row<'e>>),
    Test {
        op: t::PrimOp,
        value: u128,
        yes: Vec<Row<'e>>,
        no: Vec<Row<'e>>,
    },
}

/// The place is the local `x` or a part of it.
fn mentions(p: &c::Place, x: &str) -> bool {
    root(p) == Some(x)
}

/// How many pairs of a call's places need a proof that they are apart
/// (`core.check.apart`): pairs not both shared whose paths first part at
/// two elements or ranges of one sequence, in the checker's order. Each
/// is a hole the checker hands to search with the wanted proposition.
fn apart_pairs(args: &[c::Arg], largs: &[c::LArg]) -> usize {
    let mut uses: Vec<(&c::Place, bool)> = vec![];
    for a in args {
        match a {
            c::Arg::Val {
                o: c::Operand::Copy { p },
            } => uses.push((p, false)),
            c::Arg::Val {
                o: c::Operand::Move { p },
            } => uses.push((p, true)),
            c::Arg::Val { .. } => {}
            c::Arg::Shr { p } => uses.push((p, false)),
            c::Arg::Mut { p } => uses.push((p, true)),
            c::Arg::Shrs { ps } => uses.extend(ps.iter().map(|p| (p, false))),
            c::Arg::Muts { ps } => uses.extend(ps.iter().map(|p| (p, true))),
        }
    }
    for a in largs {
        if let c::LArg::Place { p, exclusive } = a {
            uses.push((p, *exclusive));
        }
    }
    let mut n = 0;
    for (i, (p, pw)) in uses.iter().enumerate() {
        for (q, qw) in &uses[i + 1..] {
            if (*pw || *qw) && parted_at_elements(p, q) {
                n += 1;
            }
        }
    }
    n
}

/// Whether two places of one root first differ at two elements or ranges
/// (`PathSep`'s `Given` case).
fn parted_at_elements(p: &c::Place, q: &c::Place) -> bool {
    fn path(p: &c::Place, out: &mut Vec<c::Place>) -> Option<c::Place> {
        let base = match p {
            c::Place::Loc { .. } | c::Place::Stat { .. } => return Some(p.clone()),
            c::Place::Field { p: b, .. }
            | c::Place::Elem { p: b, .. }
            | c::Place::Range { p: b, .. }
            | c::Place::Payload { p: b, .. }
            | c::Place::AnyPayload { p: b } => b,
        };
        let root = path(base, out);
        out.push(p.clone());
        root
    }
    let (mut ps, mut qs) = (vec![], vec![]);
    if path(p, &mut ps) != path(q, &mut qs) {
        return false;
    }
    // A step compared without its proof, as the checker compares the
    // evaluated steps.
    let same = |a: &c::Place, b: &c::Place| match (a, b) {
        (c::Place::Elem { index: i, .. }, c::Place::Elem { index: j, .. }) => i == j,
        (c::Place::Range { lo: l1, hi: h1, .. }, c::Place::Range { lo: l2, hi: h2, .. }) => {
            l1 == l2 && h1 == h2
        }
        (c::Place::Field { f: f1, .. }, c::Place::Field { f: f2, .. }) => f1 == f2,
        (c::Place::Payload { variant: v1, .. }, c::Place::Payload { variant: v2, .. }) => v1 == v2,
        (c::Place::AnyPayload { .. }, c::Place::AnyPayload { .. }) => true,
        _ => false,
    };
    let sequence = |a: &c::Place| matches!(a, c::Place::Elem { .. } | c::Place::Range { .. });
    for (a, b) in ps.iter().zip(&qs) {
        if !same(a, b) {
            return sequence(a) && sequence(b);
        }
    }
    false
}

/// `p[i; proof]`, `i` a `usize` of `width` bits.
fn elem_place(p: &c::Place, i: u64, width: u32, proof: c::Tm) -> c::Place {
    c::Place::Elem {
        p: Box::new(p.clone()),
        index: Box::new(c::Operand::Const {
            c: c::Const::Int {
                value: c::Integer::new(false, i.into()).expect("an index fits"),
                width,
                signed: false,
                size: true,
            },
        }),
        proof,
    }
}

fn payload_place(p: &c::Place, v: &str, i: usize) -> c::Place {
    c::Place::Field {
        p: Box::new(c::Place::Payload {
            p: Box::new(p.clone()),
            variant: v.to_string(),
        }),
        f: i.to_string(),
    }
}

/// All the bindings, including those inside another binding. Alternatives
/// name the same locals, so each appears just once.
fn pat_bindings(p: &t::Pat) -> Vec<(t::LocalId, t::BindMode)> {
    let mut out = vec![];
    fn go(p: &t::Pat, out: &mut Vec<(t::LocalId, t::BindMode)>) {
        match &p.kind {
            t::PatKind::Bind { local, sub, mode } => {
                if !out.iter().any(|(x, _)| x == local) {
                    out.push((*local, *mode));
                }
                if let Some(s) = sub {
                    go(s, out);
                }
            }
            t::PatKind::Tuple(ps) | t::PatKind::Variant { fields: ps, .. } | t::PatKind::Or(ps) => {
                ps.iter().for_each(|p| go(p, out))
            }
            t::PatKind::Struct { fields, .. } => fields.iter().for_each(|(_, p)| go(p, out)),
            t::PatKind::Slice {
                prefix,
                rest,
                suffix,
            } => {
                prefix.iter().chain(suffix).for_each(|p| go(p, out));
                if let Some(r) = rest {
                    go(r, out);
                }
            }
            t::PatKind::Deref(p) => go(p, out),
            t::PatKind::Wild | t::PatKind::Lit(_) | t::PatKind::Range { .. } => {}
        }
    }
    go(p, &mut out);
    out
}

fn binds_alias(p: &t::Pat) -> bool {
    pat_bindings(p)
        .iter()
        .any(|(_, mode)| *mode != t::BindMode::ByValue)
}

fn pat_locals(p: &t::Pat) -> Vec<t::LocalId> {
    pat_bindings(p)
        .into_iter()
        .filter_map(|(x, mode)| (mode == t::BindMode::ByValue).then_some(x))
        .collect()
}

/// `if a && b {T} else {E}` as `if a { if b {T} else {E} } else {E}`, and
/// `if a || b {T} else {E}` as `if a {T} else { if b {T} else {E} }`, so
/// each arm is reached by branches that give it the operands' facts
/// (`logic.facts.flow`) instead of a joined Bool that forgets them. The arm
/// reached twice is copied, so this applies only when that arm is a
/// literal, a local or nothing.
fn short_circuit<'e>(
    cond: &'e t::Expr,
    then: &t::Block,
    els: Option<&t::Expr>,
) -> Option<(&'e t::Expr, t::Block, Option<t::Expr>)> {
    let t::ExprKind::If {
        cond: first,
        then: inner_then,
        els: Some(inner_els),
        name: None,
    } = &cond.kind
    else {
        return None;
    };
    let lit = |e: &t::Expr| match &e.kind {
        t::ExprKind::Lit(t::Lit::Bool(v)) => Some(*v),
        _ => None,
    };
    fn only(b: &t::Block) -> Option<&t::Expr> {
        match (&b.stmts[..], &b.tail) {
            ([], Some(e)) => Some(e.as_ref()),
            _ => None,
        }
    }
    let nested = |second: &t::Expr| t::Expr {
        node: cond.node,
        ty: then.ty,
        role: t::Role::Runtime,
        kind: t::ExprKind::If {
            cond: Box::new(second.clone()),
            then: then.clone(),
            els: els.map(|e| Box::new(e.clone())),
            name: None,
        },
    };
    let second = only(inner_then)?;
    if lit(inner_els) == Some(false) && els.is_none_or(plain_expr) {
        // `a && b`
        let e = nested(second);
        let block = t::Block {
            node: then.node,
            ty: then.ty,
            stmts: vec![],
            tail: Some(Box::new(e)),
        };
        return Some((first, block, els.cloned()));
    }
    if lit(second) == Some(true)
        && then.stmts.is_empty()
        && then.tail.as_deref().is_none_or(plain_expr)
    {
        // `a || b`
        return Some((first, then.clone(), Some(nested(inner_els))));
    }
    None
}

/// Code that is a literal, a local or nothing: copied, it adds no work.
fn plain_expr(e: &t::Expr) -> bool {
    match &e.kind {
        t::ExprKind::Lit(_) | t::ExprKind::Local(_) => true,
        t::ExprKind::Use { place, .. } => matches!(place.kind, t::ExprKind::Local(_)),
        t::ExprKind::Block(b) => b.stmts.is_empty() && b.tail.as_deref().is_none_or(plain_expr),
        _ => false,
    }
}
