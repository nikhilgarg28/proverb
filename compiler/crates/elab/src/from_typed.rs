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

use proverb_core::chapter13::List;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use proverb_core::chapter13::lookup::{Named, declared, name_key};
use proverb_core::layered::{Keyed, LayeredMap, LayeredSet, LayeredVec};
use proverb_core::proof_kernel::{Certified, CheckedLogicEnv, Definition, Definitions};
use proverb_core::shared::{SharedTerm, SharedTm};
use proverb_work::graph::components;
use std::fmt;
use std::mem;
use std::sync::{Arc, OnceLock};

use proverb_core::chapter13 as c;
use proverb_core::chapter13::error::{Unfound, Why};
use proverb_core::chapter13::snaps::Eliminator;
use proverb_core::proof_kernel::Level;
use proverb_store::terms::Store;
use proverb_typed as t;

mod apart;
mod arrays;
mod binding;
mod by_form;
mod common;
mod computes;
mod conditions;
mod deciders;
mod deciding;
mod decision;
mod decisions;
mod declared;
mod derived;
mod embedded;
mod equations;

mod fuel;
mod holes;
mod index_bound;
mod laws;

mod linear;
mod live;
mod records;
mod restate;
pub use live::{ElaborationCache, Exported};
pub(crate) use live::{Replay, Tree};
mod cycles;
mod entries;
mod evidence;
mod exact;
mod found;
mod logic;
mod model_params;
mod no_snapshot;
mod open_bodies;
mod opening;
mod order;
mod pointers;
mod powers;
mod projection;
mod props;
mod quotient;
mod ranges;
mod readings;
mod results;
mod rows;
mod said;
mod search;
mod sizes;
mod snaps;
mod strategy;
mod table;
mod telescope;
mod term;
mod trees;
mod type_levels;
mod unused;
mod used_params;
mod visit;
mod writes;

use apart::{Parts as HeldParts, PlaceGroup};
use found::{Found, Matched};
use ranges::Values;
use rows::Rows;
pub use search::FactSearch;
use snaps::SnapShape;
pub use unused::{UNUSED_NEED, Unused};
use writes::Writes;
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
    #[serde(default)]
    ambient: bool,
    /// `Merged` (`perm.merged`).
    #[serde(default)]
    merged: bool,
    /// Its index parameters not typed by an opaque index type, which
    /// only a written annotation can supply.
    #[serde(default)]
    value_indices: usize,
    /// All its index parameters, opaque ones included: a Core type of
    /// it names each (`types.logical.opaque`).
    #[serde(default)]
    indices: usize,
    /// The module that alone builds it (`core.check.sealed`).
    #[serde(default)]
    sealed: Option<String>,
    pub fields: Vec<(String, bool)>,
}

mod image;
use image::Table;
const PRED: &str = "$pointerWidthPred";

/// The concrete signature is used by Core. A width-dependent lemma
/// also retains its source signature for explicit proof arguments.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct LogicSignature {
    concrete: c::TmTree,
    symbolic: Option<Box<c::TmTree>>,
    /// Of a fn that is in a cycle ([`Env::logic_cycles`]), what the others
    /// need for its calls.
    #[serde(default)]
    measured: Option<Box<fuel::Shape>>,
}

impl LogicSignature {
    fn at(&self, symbolic: bool) -> &c::TmTree {
        if symbolic && let Some(ty) = &self.symbolic {
            return ty;
        }
        &self.concrete
    }
}

/// The two sets of result binders are a single dependency. Moving a
/// fact between them invalidates callers even if the total stays fixed.
#[derive(Debug, Default, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct GiveCounts {
    immediate: usize,
    release: usize,
    /// The logical results, bound first (`core.check.logical-results`).
    #[serde(default)]
    results: usize,
    /// Whether those are the whole result, so that a call has no value.
    #[serde(default)]
    only_results: bool,
    /// The logical entries, by position, that an implementation's member
    /// states written out rather than as a call of the trait's predicate
    /// (`gen.trait.contract.restate`).
    #[serde(default)]
    open: u64,
    /// What the place an accessor yields wraps, where it states so.
    #[serde(default)]
    wraps: Option<Wraps>,
}

/// Whether the logical results of `f` are its whole result
/// (`fn.result.logical`).
fn only_logical(d: &t::TypedDecl, f: &t::FnDecl) -> bool {
    !f.logical_results.is_empty()
        && f.result.is_none()
        && f.result_parts.is_empty()
        && matches!(d.ty(f.ret), t::Ty::Tuple(parts) if parts.is_empty())
}

/// An accessor's entry `@(view.f === p)`: the field `f` of the place it
/// yields is its parameter `p`, as `lend` states of its view (`life.lend`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct Wraps {
    /// The entry among the immediate ones.
    entry: usize,
    field: String,
    param: usize,
}

/// What elaborating one declaration may know of the others: built once
/// from their headers before any body is elaborated, and frozen.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Env {
    /// The width of `usize` and `isize` on the target.
    pub pointer_width: u32,
    /// How the target aligns scalars.
    pub scalar_align: proverb_target::ScalarAlign,
    pub members: LayeredMap<String, Member>,
    pub structs: LayeredMap<String, StructFields>,
    /// Permission types, by path: values of these types are logical.
    pub perms: LayeredSet<String>,
    /// Each enum's variants in declaration order, with the number of
    /// runtime fields of each.
    pub enums: LayeredMap<String, Vec<(String, usize)>>,
    /// The structs and enums as Core declares them, for deciding which
    /// values need a drop (`core.ctx.drop`).
    pub adts: (LayeredVec<c::StructDecl>, LayeredVec<c::EnumDecl>),
    /// The `drop` of the trait `Drop` and of each implementation, by path
    /// (`core.check.drop-def`).
    pub drop_fns: LayeredSet<String>,
    /// Which parameters can vary in level, and which affect the result.
    pub type_levels: LayeredMap<String, type_levels::Signature>,
    /// Proof-only aggregates containing a typed snapshot record, transitively.
    pub large_types: BTreeSet<String>,
    /// The logical structs and enums, by path (`core.decl.inductive`).
    pub logical_adts: LayeredMap<String, LogicalAdt>,
    /// The models of runtime structs and enums, by the declaration's path:
    /// an inductive type over the models of the type parameters, with the
    /// declaration's variants (`mk` for a struct), each field's model in
    /// place of the field (`logic.model`). A recursive declaration, or one
    /// with a field whose model is not represented, has none.
    pub models: LayeredMap<String, LogicalAdt>,
    /// The runtime structs and enums whose model may still come, while the
    /// environment is made. A type that names the model of one waits for
    /// it: read before, it would name the snapshot instead.
    #[serde(skip)]
    awaited: BTreeSet<String>,
    pub model_inductives: LayeredVec<proverb_core::proof_kernel::Inductive>,
    /// Each logic fn's type and value as Core terms, by path, lowered once:
    /// its definition, and what `unfold!` of a call of it unfolds to
    /// (`logic.unfold`).
    pub logic_fns: Table<LogicDef>,
    /// Each logic fn's type, lowered before any body.
    logic_types: Table<LogicSignature>,
    /// The logic fns std declares without a body, by path: the prelude
    /// definition each one is. Known from the headers, so a signature and
    /// a body name such a fn alike.
    #[serde(default)]
    prelude_fns: LayeredMap<String, String>,
    /// How many entries each function's `gives` has, by path: a call binds
    /// a name for each (`core.check.call`).
    pub gives: LayeredMap<String, GiveCounts>,
    /// The accessors, by path: a call of one is a hold
    /// (`elab.accessor-extent`).
    #[serde(default)]
    pub accessors: LayeredSet<String>,
    /// The logic fns marked `#[decidable]`, by path: a call of one is decided
    /// by the decider written from its body (`logic.decide.fn`).
    decidable: LayeredSet<String>,
    /// The proof that `#[decidable(p)]` names for each other marked one.
    decided_by: LayeredMap<String, String>,
    #[serde(default)]
    element_projections: LayeredSet<String>,
    /// The accessors that yield a tuple of places (`fn.accessor.one`): a
    /// call of one holds a tuple whose components are the places.
    #[serde(default)]
    pub tuple_accessors: LayeredSet<String>,
    /// The language item "unreachable": a call of it is Core's `absurd`.
    pub unreachable_fns: LayeredSet<String>,
    /// Each static, by path.
    #[serde(default)]
    pub statics: LayeredMap<String, Static>,
    /// The logic fn that is the language item "logic.pow": the power Core
    /// states shifts with (`Lang.pow`).
    pub pow_fn: Option<String>,
    /// The trait `DecidableEq` (language item `logic.decidable_eq`).
    decidable_eq: Option<String>,
    /// Logical indexing of an array or slice model uses the same element
    /// snapshot as an indexed place.
    #[serde(default)]
    pub list_get: Option<String>,
    pub funext_fn: Option<String>,
    /// The permission class with structural evidence for roots, proofs,
    /// shares and tuples (`perm.fungible.builtin`).
    #[serde(default)]
    pub fungible: Option<String>,
    /// The trait that is the language item "scope", `std::lifetime::Scope`,
    /// which a `using` block enters (`core.check.enter`).
    #[serde(default)]
    pub scope_trait: Option<String>,
    /// The trait that is the language item "scope_mut", `ScopeMut`.
    pub scope_trait_mut: Option<String>,
    /// The traits that are the language items "during" and "during_mut",
    /// `During` and `DuringMut` (`ops.using.period`).
    pub during_trait: Option<String>,
    pub during_trait_mut: Option<String>,
    /// The trait that is the language item "period", `Period`.
    pub period_trait: Option<String>,
    /// The struct that is the language item "one_thread", `OneThread`: what
    /// reaches it stays on one thread (`types.class.send`).
    #[serde(default)]
    pub one_thread: Option<String>,
    /// Supertraits without arguments bring their own where-bound witnesses.
    #[serde(default)]
    pub simple_supers: LayeredMap<String, Vec<String>>,
    /// What each trait requires as Core lists it, by path: a bound's
    /// evidence names a requirement by its position (`elab.evidence`,
    /// `core.check.evidence`).
    #[serde(default)]
    pub trait_bounds: LayeredMap<String, TraitBounds>,
    /// The traits of the bounds of each type parameter of each function,
    /// implementation, struct and enum, by its path, in declaration order,
    /// as the type
    /// checker writes what meets them (`elab.evidence`).
    #[serde(default)]
    pub bound_traits: LayeredMap<String, Vec<Vec<String>>>,
    /// The interface of each trait with logical members, by the trait's
    /// path (`core.check.trait`).
    pub interfaces: LayeredMap<String, Interface>,
    /// The logical members that the contracts of each trait's members call,
    /// by the trait's path and the member's name: what an implementation
    /// may write out (`gen.trait.contract.restate`).
    #[serde(default)]
    contract_calls: LayeredMap<String, BTreeMap<String, restate::Calls<restate::Input>>>,
    /// The paths of the logic fns, a trait's logical members included.
    pub logic_decls: LayeredSet<String>,
    /// Each implementation's members, by its path: member name to the
    /// path of the item that implements it.
    pub impl_members: Table<BTreeMap<String, String>>,
    /// The index parameters of each implementation of a trait that has
    /// some (`impl<key: Asset<R>> Tr for Right<R>(key)`), by its path, in
    /// declaration order.
    pub impl_indices: LayeredMap<String, Vec<ImplIndex>>,
    /// The type parameters of an implementation that its logic fns take
    /// as a run-time function takes them, by each logic fn's path: a
    /// snapshot type, a model type, a model function and a layout, as the trait's
    /// interface sees the receiver's and arguments' snapshots apart from
    /// their models (`core.check.trait`). A parameter that is logical, or
    /// has bounds, stays one variable standing for its model.
    pub runtime_params: LayeredMap<String, Vec<String>>,
    /// What a logic fn uses of its run-time type parameters, where it does
    /// not use all of them: it takes no more of their variables
    /// ([`used_params`]).
    pub used_params: LayeredMap<String, used_params::UsedParams>,
    /// Whether the snapshot type of a run-time struct, enum or union names the
    /// exact types of its type arguments ([`used_params`]).
    pub exact_params: LayeredMap<String, used_params::ExactParams>,
    /// The run-time types that have no snapshot type, and the logical ones
    /// whose fields do not lower, by path, each with the
    /// group it is declared in, itself among them, and, of those that contain
    /// themselves in a way proofs cannot follow, what keeps them from having
    /// one ([`no_snapshot`]).
    pub unnamed: BTreeMap<String, BTreeSet<String>>,
    pub no_snapshot: BTreeMap<String, no_snapshot::NoSnapshot>,
    /// How each parameter's declared type fixes its indices, by logic fn
    /// path (`ParamIndices`). A snapshot has no indices, so a call checks
    /// them against its arguments' types here.
    pub param_indices: LayeredMap<String, Vec<Option<ParamIndices>>>,
    /// Each logic fn that others call and that calls them, with all of these,
    /// itself among them, in the order of their paths
    /// (`logic.fn.total.group`).
    #[serde(default)]
    pub logic_cycles: LayeredMap<String, Vec<String>>,
    /// The run-time functions whose result's type a call takes from the
    /// declaration: one with proof parts (`-> Option<(x: u32, @(x <
    /// limit))>`), or an index written as a term (`Grant<T, a, {full()}>`).
    /// A call's result has that type with the arguments for the parameters
    /// (`types.tuple.dependent`).
    pub dependent_results: LayeredMap<String, DependentResult>,
    /// The functions whose result begins with logical results
    /// (`-> (j: C, jt: @(..), share: Share<C, prior, j>)`): the whole result
    /// as one dependent tuple, which a call bound to one name has
    /// (`types.tuple.dependent`).
    #[serde(default)]
    pub result_tuples: LayeredMap<String, results::ResultTuple>,
    /// Ordinary client definitions. The flag requests a checked equation
    /// alongside the opaque body when a client explicitly opens it.
    #[serde(skip)]
    source_logic: BTreeMap<String, bool>,
    /// Implementation members with a restated proof contract.
    #[serde(skip)]
    restated: BTreeSet<String>,
    /// The implementations that meet each implementation's supertraits, by
    /// path. Its members may write out their logic fns too.
    #[serde(skip)]
    supers_met: BTreeMap<String, Vec<String>>,
    /// Interface calls in proof positions, indexed by binder (result last).
    #[serde(skip)]
    /// A law restated by an implementation: the implementation, its
    /// trait and the trait's calls in the law's statement.
    law_calls: BTreeMap<String, (String, String, restate::Calls<c::TmTree>)>,
    #[serde(skip)]
    runtime_calls: BTreeMap<String, restate::Calls<restate::Input>>,
    /// Argument-free implementations for nominal, unindexed types. A
    /// snapshot names the receiver but has no call-site selection record.
    #[serde(default)]
    field_witnesses: LayeredMap<String, String>,
    /// The entry of each such implementation there, by its path.
    #[serde(default)]
    field_keys: LayeredMap<String, String>,
    /// Each implementation's witness and its associated types' snapshot
    /// types, by its path, where its trait has logical members.
    pub witnesses: Table<(c::TmTree, Vec<c::TmTree>)>,
    /// What meets each supertrait with an interface of the trait an
    /// implementation implements, by the implementation's path: the
    /// supertrait's path and its witness, over the implementation's
    /// parameters as its own witness is. An implementation selected for
    /// `T: Eq` gives what another's witness reads as `T: PartialEq`.
    #[serde(default)]
    super_witnesses: Table<Vec<(String, c::TmTree)>>,
    /// Each implementation's associated types, by name: the snapshot type,
    /// model type, model function and layout a call passes where a run-time type
    /// parameter's bound leaves one open (`generic_binders`).
    pub assoc_terms: LayeredMap<String, Vec<(String, [c::TmTree; 8])>>,
    /// The logical parameters by function path, with the propositions of
    /// the run-time proof parameters, then of the proofs in `needs` where
    /// there are logical parameters. A caller uses the propositions for
    /// generic argument inference and proof transport.
    pub fn_proofs: LayeredMap<String, (Vec<String>, Vec<c::TmTree>)>,
    /// Each logic fn's type parameters with their bounds' traits and the
    /// associated types each bound fixes (`T: Tr<N = U>`), in order, by its
    /// path: what a call passes before its arguments.
    pub logic_generics: Table<Vec<LogicGeneric>>,
    /// The bounds of a logic fn or an implementation on the model of a type
    /// parameter, `where ModelOf<T>: ExactEquiv`, in order: the parameter
    /// and the trait. Only those that have some.
    #[serde(default)]
    pub logic_wheres: LayeredMap<String, Vec<(String, String)>>,
    /// Each trait's associated types, by its path: what a `where` bound
    /// naming it hides (`gen.trait.where`).
    pub trait_assocs: LayeredMap<String, Vec<String>>,
    /// Those of them that take logical parameters (`gen.assoc`).
    #[serde(default)]
    pub indexed_assocs: LayeredMap<String, Vec<String>>,
    /// The traits whose members lower but whose interface cannot take what
    /// they name of a supertrait, by path, each with what it names: the
    /// trait's declaration reports it.
    #[serde(default)]
    pub refused_supers: LayeredMap<String, String>,
    /// Each trait's associated types declared `Copy`, by the trait's Core
    /// name (`gen.assoc.copy`): a value of one is copied, not moved.
    pub copy_assocs: LayeredMap<String, Vec<String>>,
    /// The associated types each trait declares `Logical`, by the trait's
    /// path.
    #[serde(default)]
    pub logical_assocs: LayeredMap<String, Vec<String>>,
    /// The std declarations bound to the prelude's by language item, by
    /// path: the prelude's name for each (`Charter`, `Asset`, `Share`,
    /// `Share::split`). Core checks each equals the prelude's
    /// (`core.check.bound`).
    #[serde(default)]
    pub bound: LayeredMap<String, String>,
    /// The snapshot types of the run-time structs, enums and unions that
    /// have one (`core.check.snapshot.inductive`): in trees by the
    /// declaration's path, and as lowering reads them.
    #[serde(default)]
    pub snap_shapes: LayeredMap<String, SnapShape>,
    #[serde(default)]
    pub snaps: LayeredVec<c::snaps::SnapDecl>,
    /// Each run-time struct's logical types and index terms written in its
    /// fields' types (`Holding<HeapStake, ..>`, `Grant<T, a, FULL>`),
    /// as trees, by its path: the snapshot types of those arguments and the
    /// indices a field's shape is read at (`Kernel.shapeOfTy`).
    #[serde(default)]
    pub logical_args: LayeredMap<String, Vec<(c::Tm, c::TmTree)>>,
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
    /// The structs and enums that hold a value of a struct with its own
    /// model, in a field at any depth (`Kernel::holds_own`).
    #[serde(default)]
    own_holders: LayeredSet<String>,
    /// Each declared proposition, by its name in Core (`logic.prop.decl`).
    #[serde(default)]
    props: LayeredMap<String, props::PropInfo>,
    /// The library's `Exists` (language item `exists`,
    /// `logic.prop.exists`).
    #[serde(default)]
    exists: Option<String>,
}

/// A struct's own model, as [`Env::own_models`] holds it.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct OwnModel {
    pub ty: c::TmTree,
    pub r#fn: String,
    /// The form of `ty` ([`c::OwnModel::form`]), where it is known.
    form: Option<c::Form>,
}

impl c::lower::ResultSorts for Env {
    fn result_sort(&self, name: &str, arity: usize) -> Option<proverb_core::proof_kernel::Level> {
        use proverb_core::proof_kernel::Level;
        if name != "List" && name != "Asset" && !self.logical_adts.contains_key(name) {
            return None;
        }
        let levels = (0..arity as u32).map(Level::param).collect::<Vec<_>>();
        Some(self.level_of(&c::tree::at_levels(name, levels)))
    }
}

impl Env {
    /// The type declarations, for lowering a closed term of the program
    /// (`c::kernel::lower_closed_at`).
    fn type_decls(&self) -> c::lower::TypeDecls<'_> {
        c::lower::TypeDecls {
            pending: Some(self),
            inductives: &self.model_inductives,
            structs: &self.adts.0,
            enums: &self.adts.1,
            snaps: &self.snaps,
        }
    }

    /// Whether the struct or enum `name` has its own model or holds a value
    /// of a struct that has one, whatever its arguments
    /// (`Kernel::declares_own`).
    fn declares_own(&self, name: &str) -> bool {
        self.own_models.contains_key(name) || self.own_holders.contains(name)
    }

    /// Enters the struct or enum `name`, whose fields have the types
    /// `fields`, into `own_holders` where it belongs there, and with it
    /// those of `waiting` that hold it: by a type's name, the declarations
    /// that hold one and were made before it was known to hold its own.
    fn note_holder<'t>(
        &mut self,
        waiting: &mut BTreeMap<String, Vec<String>>,
        name: &str,
        fields: impl Iterator<Item = &'t c::Ty>,
    ) {
        let mut held = vec![];
        fields.for_each(|u| c::founded::held_by(u, &mut held));
        if !held.iter().any(|n| self.declares_own(n)) {
            for n in held {
                waiting.entry(n.into()).or_default().push(name.into());
            }
            return;
        }
        let mut found = vec![name.to_string()];
        while let Some(n) = found.pop() {
            found.extend(waiting.remove(&n).into_iter().flatten());
            self.own_holders.insert(n);
        }
    }

    /// The supertraits without arguments of the trait `path`, transitively.
    fn supers_of(&self, path: &str) -> Vec<&str> {
        let direct = |s: &str| self.simple_supers.get(s).into_iter().flatten();
        let mut out: Vec<&str> = vec![];
        let mut todo: Vec<&str> = direct(path).map(String::as_str).collect();
        while let Some(s) = todo.pop() {
            if !out.contains(&s) {
                todo.extend(direct(s).map(String::as_str));
                out.push(s);
            }
        }
        out
    }

    /// The name Core gives the trait `path`: the prelude's, for one bound
    /// to it by language item.
    pub fn core_trait(&self, path: &str) -> String {
        self.bound
            .get(path)
            .cloned()
            .unwrap_or_else(|| path.to_string())
    }

    /// The bounds the trait `tr` declares and Core lists: neither `Model`,
    /// which every type meets, nor a permission's class, which the type
    /// checker decides, is one of them.
    fn core_bounds<'t>(
        &self,
        d: &'t t::TypedDecl,
        tr: &'t t::TraitDecl,
    ) -> (Vec<&'t t::TraitRef>, Vec<(&'t str, &'t t::TraitRef)>) {
        let path = |b: &t::TraitRef| d.path_of(b.r#trait);
        let supers = tr.supertraits.iter().filter(|b| path(b) != MODEL);
        let assocs = (tr.assoc_decls.iter())
            .flat_map(|a| a.bounds.iter().map(move |b| (a.name.as_str(), b)))
            .filter(|(_, b)| path(b) != MODEL && self.fungible.as_deref() != Some(path(b)));
        (supers.collect(), assocs.collect())
    }

    /// [`Env::trait_bounds`] of the trait `tr`, without the arguments.
    fn bounds_of(&self, d: &t::TypedDecl, tr: &t::TraitDecl) -> TraitBounds {
        let (supers, assocs) = self.core_bounds(d, tr);
        let named = |b: &t::TraitRef| TraitBound {
            r#trait: d.path_of(b.r#trait).to_string(),
            args: vec![],
        };
        TraitBounds {
            params: tr.type_params.iter().map(|q| q.name.clone()).collect(),
            supers: supers.into_iter().map(named).collect(),
            assocs: (assocs.into_iter())
                .map(|(n, b)| (n.to_string(), named(b)))
                .collect(),
        }
    }

    /// The theorem `forall n, pow(2, n) = pow2(n)` ([`pow2_lemma`]), where
    /// the standard library's power is known.
    pub fn pow2_lemma(&self) -> Option<String> {
        self.pow_fn.as_deref().map(pow2_lemma)
    }

    /// The same view, all of it shared by its clones: a build extends a
    /// clone of the library's view with its own declarations, copying
    /// none of the library's ([`proverb_core::layered`]). It keeps nothing
    /// that only elaborating the library's own bodies needs, like the
    /// stored library.
    pub fn freeze(&mut self) {
        // An image does not store these.
        let left: Vec<_> = (self.logic_fns.local_mut())
            .map(|def| {
                (
                    def.proof_sites.take(),
                    def.adapter.take(),
                    def.derived.take(),
                    std::mem::take(&mut def.signature),
                )
            })
            .filter(|(sites, adapter, derived, signature)| {
                sites.is_some() || adapter.is_some() || derived.is_some() || !signature.is_empty()
            })
            .collect();
        if !left.is_empty() {
            proverb_work::free_aside(left);
        }
        self.share();
    }

    /// Makes what this view holds so far shared by its clones, and keeps
    /// all of it: the library's own bodies are still to be elaborated.
    fn share(&mut self) {
        self.adts.0.freeze();
        self.adts.1.freeze();
        self.model_inductives.freeze();
        self.members.freeze();
        self.structs.freeze();
        self.perms.freeze();
        self.enums.freeze();
        self.drop_fns.freeze();
        self.logical_adts.freeze();
        self.models.freeze();
        self.logic_fns.freeze();
        self.logic_types.freeze();
        self.gives.freeze();
        self.accessors.freeze();
        self.decidable.freeze();
        self.element_projections.freeze();
        self.tuple_accessors.freeze();
        self.unreachable_fns.freeze();
        self.statics.freeze();
        self.interfaces.freeze();
        self.contract_calls.freeze();
        self.simple_supers.freeze();
        self.trait_bounds.freeze();
        self.bound_traits.freeze();
        self.logic_decls.freeze();
        self.impl_members.freeze();
        self.impl_indices.freeze();
        self.runtime_params.freeze();
        self.type_levels.freeze();
        self.used_params.freeze();
        self.exact_params.freeze();
        self.param_indices.freeze();
        self.logic_cycles.freeze();
        self.dependent_results.freeze();
        self.result_tuples.freeze();
        self.field_witnesses.freeze();
        self.field_keys.freeze();
        self.witnesses.freeze();
        self.super_witnesses.freeze();
        self.assoc_terms.freeze();
        self.fn_proofs.freeze();
        self.logic_generics.freeze();
        self.logic_wheres.freeze();
        self.trait_assocs.freeze();
        self.indexed_assocs.freeze();
        self.refused_supers.freeze();
        self.copy_assocs.freeze();
        self.logical_assocs.freeze();
        self.bound.freeze();
        self.snap_shapes.freeze();
        self.snaps.freeze();
        self.logical_args.freeze();
        self.own_models.freeze();
        self.own_model_fns.freeze();
        self.own_holders.freeze();
        self.props.freeze();
    }

    /// Every term and shape id it holds, replaced as `m` says; the rest of
    /// what it knows is trees.
    pub fn ids(&mut self, m: &mut dyn c::ids::Ids) {
        self.adts.0.iter_mut().for_each(|d| d.ids(m));
        self.adts.1.iter_mut().for_each(|d| d.ids(m));
        self.snaps.iter_mut().for_each(|d| d.ids(m));
        self.dependent_results
            .values_mut()
            .for_each(|r| r.ty.ids(m));
        self.result_tuples.values_mut().for_each(|r| r.whole.ids(m));
        self.logical_args
            .values_mut()
            .flatten()
            .for_each(|(t, _)| *t = m.tm(*t));
        // to change an entry copies its layer, and most have no arguments
        if self.trait_bounds.values().any(TraitBounds::has_args) {
            let bounds = self.trait_bounds.values_mut();
            let args = bounds
                .flat_map(TraitBounds::all_mut)
                .flat_map(|b| &mut b.args);
            args.for_each(|t| t.ids(m));
        }
        let named = |own: &OwnModel| own.form.as_ref().is_some_and(|f| *f != c::Form::Plain);
        if self.own_models.values().any(named) {
            let forms = self.own_models.values_mut().flat_map(|own| &mut own.form);
            forms.for_each(|f| f.each_mut(&mut |t| t.ids(m)));
        }
    }

    /// The terms it holds that a library's store keeps
    /// ([`proverb_core::shared`]).
    pub fn shared(&self) -> impl Iterator<Item = &SharedTm> {
        let defs = self.logic_fns.all().into_values();
        defs.flat_map(|d| [&d.ty, &d.value])
    }
}

/// Each logical type written inside the run-time type `u`, in order.
fn logical_args_in(u: &c::Ty, f: &mut dyn FnMut(c::Tm)) {
    match u {
        c::Ty::Logical { ty, form } => {
            if let c::LogicalTy::Ty { r#type } = ty {
                f(*r#type);
            }
            logical_args_of(form, f);
        }
        // an index term too, which a field's shape reads its type's
        // fields at (`Kernel.fieldsAt`)
        c::Ty::Named { args, indices, .. } | c::Ty::Assoc { args, indices, .. } => {
            args.iter().for_each(|a| logical_args_in(a, f));
            indices.iter().for_each(|t| f(*t));
        }
        c::Ty::Tuple { elems, .. } => elems.iter().for_each(|e| logical_args_in(e, f)),
        c::Ty::Ptr { target } => logical_args_in(target, f),
        c::Ty::Array { elem, .. } | c::Ty::Slice { elem } => logical_args_in(elem, f),
        _ => {}
    }
}

/// [`logical_args_in`] for the types in a form.
fn logical_args_of(form: &c::Form, f: &mut dyn FnMut(c::Tm)) {
    form.any(&mut |u| {
        logical_args_in(u, f);
        false
    });
}

/// The bounds a trait declares, as Core lists them.
#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TraitBounds {
    /// The trait's type parameters, which the arguments below mention.
    params: Vec<String>,
    /// Its supertraits, in order.
    supers: Vec<TraitBound>,
    /// The bounds on its associated types, each with the type's name.
    assocs: Vec<(String, TraitBound)>,
}

/// One bound: the trait's path and its arguments. One trait can be required
/// at several argument lists, and only the arguments tell those apart.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TraitBound {
    r#trait: String,
    args: Vec<c::Ty>,
}

impl TraitBounds {
    fn all_mut(&mut self) -> impl Iterator<Item = &mut TraitBound> {
        let assocs = self.assocs.iter_mut().map(|(_, b)| b);
        self.supers.iter_mut().chain(assocs)
    }

    fn has_args(&self) -> bool {
        let assocs = self.assocs.iter().map(|(_, b)| b);
        self.supers.iter().chain(assocs).any(|b| !b.args.is_empty())
    }
}

impl TraitBound {
    /// The bound where `Self` and the parameters of the trait that declares
    /// it are the types of `sigma`.
    fn at(&self, sigma: &[(c::Name, c::Ty)]) -> TraitBound {
        TraitBound {
            r#trait: self.r#trait.clone(),
            args: self.args.iter().map(|t| t.subst_types(sigma)).collect(),
        }
    }
}

/// The prelude declaration a std language item names, if it binds one
/// (`core.check.bound`): Core checks std's declaration is the prelude's.
pub(crate) fn bound_name(lang: &str) -> Option<String> {
    let name = match lang {
        "charter" => "Charter",
        "asset" => "Asset",
        // the logical twin of array and slice contents (RFC 0031)
        "list" => "List",
        // a type's key and the class of types that have one (`logic.typeid`)
        "type_id" => "TypeId",
        "typed" => "Typed",
        // the disjunction `p || q` is (`logic.prop.or`)
        "or" => props::OR,
        _ => return None,
    };
    Some(name.to_string())
}

/// Whether the prelude's type `name` is one that no program builds or takes
/// apart (`core.check.reserved`), so that nothing may be read from its
/// values, their sizes included.
pub(crate) fn is_reserved(name: &str) -> bool {
    name == "Asset"
}

/// A logic fn's type or const parameter.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LogicGeneric {
    pub name: String,
    /// `const name: usize`
    pub r#const: bool,
    /// Each bound's trait with the associated types that bound fixes.
    pub bounds: Vec<(String, Vec<String>)>,
}

/// The logical parameters of `n`, an associated type of `iface`, where a
/// `where` bound of its trait hides it.
fn where_index<'e>(env: &'e Env, iface: &Interface, n: &str) -> Option<&'e [(String, IndexOver)]> {
    iface.wheres.iter().enumerate().find_map(|(k, w)| {
        let j = env.interfaces.get(&w.r#trait)?;
        j.index_at
            .iter()
            .find(|(m, _)| where_assoc(k, m) == n)
            .map(|(_, over)| over.as_slice())
    })
}

/// What a logical parameter of an associated type is over.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
enum IndexOver {
    Receiver,
    /// The trait's parameter at this position after the receiver.
    Argument(usize),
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
    /// Checked defaults, indexed by the interface field they implement.
    #[serde(default)]
    defaults: BTreeMap<String, String>,
    /// The members that are laws, whose values are proofs: their fields
    /// are eliminated into `Prop` (`core.check.trait`).
    pub laws: BTreeSet<String>,
    /// The trait's `where` bounds, in order (`gen.trait.where`): the
    /// fields [`where_field`] lead `members`, and their traits' associated
    /// types are the last of `assocs`.
    pub wheres: Vec<Where>,
    /// The supertraits whose dictionaries the interface takes after its
    /// associated types (`TraitDecl::super_dicts`, `core.check.trait`), in
    /// order: each one's path and its dictionary's type over the parameters
    /// before it. Their variables, [`k::dict_name`] of `Self`, are the last
    /// of `params`.
    #[serde(default)]
    pub supers: Vec<(String, c::TmTree)>,
    /// The types of its parameters that are not types themselves: an
    /// associated type with its own logical parameters is a family over
    /// them (`gen.assoc`).
    #[serde(default)]
    families: BTreeMap<String, c::TmTree>,
    /// What each logical parameter of an associated type is over, for those
    /// that are over the trait's receiver or a parameter (`gen.assoc`). A
    /// `where` bound on the trait hides the associated type, and Core is told
    /// its parameters at the bound's types.
    #[serde(default)]
    index_at: BTreeMap<String, Vec<(String, IndexOver)>>,
    #[serde(skip)]
    projections: Projections,
}

/// The projection of each member of an [`Interface`] over the interface's
/// parameters.
type Projections = Remembered<OnceLock<Vec<OnceLock<c::TmTree>>>>;

/// What was computed from the value that holds it, kept to be asked for
/// again. It is no part of that value: a copy, which may be changed, starts
/// with none of it.
#[derive(Default)]
struct Remembered<T>(T);

impl<T: Default> Clone for Remembered<T> {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl<T> PartialEq for Remembered<T> {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl<T> Eq for Remembered<T> {}

impl<T> fmt::Debug for Remembered<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("..")
    }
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
    /// The dictionaries of `J`'s supertraits that its interface takes at
    /// `X`, over the interface's parameters (`core.check.trait`).
    #[serde(default)]
    pub dicts: Vec<c::TmTree>,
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
    /// Its parameters with their types, which name the parameters before
    /// them: each type in `Type`, or a family of types, then each
    /// supertrait's dictionary.
    pub fn param_domains(&self) -> Vec<(String, c::TmTree)> {
        let types = self.params.len() - self.supers.len();
        self.params
            .iter()
            .enumerate()
            .map(|(j, x)| match j.checked_sub(types) {
                Some(s) => (x.clone(), self.supers[s].1.clone()),
                None => {
                    let family = self.families.get(x).cloned();
                    (x.clone(), family.unwrap_or(c::TmTree::Sort { u: 1.into() }))
                }
            })
            .collect()
    }

    /// The interface as Core's family of types: a function of its
    /// parameters to the structure at them.
    fn family(&self, env: &Env) -> c::TmTree {
        let slots = env.adt_slots(&self.name);
        let mut domains = self.param_domains();
        let mut levels = vec![];
        for (i, pos) in slots.into_iter().enumerate() {
            let u = proverb_core::proof_kernel::Level::param(i as u32);
            domains[pos].1 = c::TmTree::Sort { u: u.clone() };
            levels.push(u);
        }
        let vars = domains
            .iter()
            .filter_map(|(x, d)| match d {
                c::TmTree::Sort { u } => Some((x.clone(), u.clone())),
                _ => None,
            })
            .collect::<Vec<_>>();
        for (_, ty) in &mut domains {
            env.field_levels(ty, &vars);
        }
        let whole = c::tree::apps(
            c::tree::at_levels(&self.name, levels),
            self.params.iter().map(|x| c::tree::var(x)),
        );
        over_domains(domains, whole)
    }
    /// The values of its supertraits' dictionaries at the type parameter
    /// `a` (`core.check.trait`): the variables Core gives `a`'s bounds.
    fn super_dicts_at(&self, env: &Env, a: &str) -> Vec<c::TmTree> {
        self.supers
            .iter()
            .map(|(s, _)| c::TmTree::Var {
                x: c::kernel::dict_name(a, &env.core_trait(s)),
            })
            .collect()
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
    /// Those of `params` that are const parameters, each a `Nat`; any other
    /// is a type.
    pub numbers: BTreeSet<String>,
    /// The positions of the type arguments whose snapshot types the model
    /// of a runtime struct or enum takes, each before the argument's model
    /// type. Empty for a logical one.
    pub snapshots: BTreeSet<usize>,
    pub ctors: Vec<LogicalCtor>,
    /// Whether a field has the type inside another, or one that contains it:
    /// its recursor then has a motive for more than one type, and a `match`
    /// is written with a definition by it (`core.decl.inductive.cases`).
    #[serde(default)]
    pub nested: bool,
}

impl LogicalAdt {
    /// Whether a field of the type `ty` is the type itself: at its own
    /// parameters, and then at its own levels too.
    fn is_itself(&self, ty: &c::TmTree) -> bool {
        trees::spine(ty).is_some_and(|(head, _, args)| {
            let own =
                |(x, a): (&String, &&c::TmTree)| matches!(a, c::TmTree::Var { x: y } if x == y);
            head == self.name
                && args.len() == self.params.len()
                && self.params.iter().zip(&args).all(own)
        })
    }

    /// How many of `fields` have the type itself: a case by induction has a
    /// hypothesis for each.
    fn own_fields(&self, fields: &[(String, c::TmTree)]) -> usize {
        fields.iter().filter(|f| self.is_itself(&f.1)).count()
    }

    /// How many hypotheses the case with `fields` has in a `match` that uses
    /// none.
    fn hypotheses(&self, fields: &[(String, c::TmTree)]) -> usize {
        match self.for_cases().hypotheses() {
            true => self.own_fields(fields),
            false => 0,
        }
    }

    /// How a `match` that uses no hypothesis takes a value apart.
    fn for_cases(&self) -> Eliminator {
        match self.nested {
            true => Eliminator::Cases,
            false => Eliminator::Recursor,
        }
    }

    /// Case analysis `by` this into `Sort u`. The type is named `path`, which
    /// is not `name` for a model of a higher universe, and is at the levels
    /// `us`.
    fn eliminator(&self, by: Eliminator, path: &str, mut us: Vec<Level>, u: Level) -> c::TmTree {
        let name = by.name(path, u == 0.into());
        if by.has_level(&name) {
            us.push(u);
        }
        c::tree::at_levels(&name, us)
    }
}

/// A constructor's name and its fields with their types.
pub type LogicalCtor = (String, Vec<(String, c::TmTree)>);

/// The trait `Model` (`types.logical.model`). Every type has a model,
/// its structural one unless it implements `Model`, so a `Model` bound or
/// supertrait asks nothing of a type, and the trait and its
/// implementations have only logical members: none of them reaches Core
/// as a trait. Named by its path until language items (RFC 0018) name it.
pub const MODEL: &str = "foundation::logical::Model";

/// The name of the drop primitive in an elaborated program
/// (`core.ctx.drop`); `$` keeps it apart from every source name.
pub const DROP: &str = "$drop";

/// `drop<T>(x: T)`, the primitive that ends a value of a type parameter by
/// the drop its class provides.
pub fn drop_sig() -> c::FnSig {
    c::FnSig {
        type_params: vec![c::TyParam {
            any_level: false,
            name: "T".into(),
            r#const: false,
            bounds: vec![],
            maybe_linear: false,
            maybe_local: true,
            copy: false,
            phantom: false,
            maybe_foreign: false,
        }],
        generic: vec![],
        params: vec![(
            "x".into(),
            (c::Mode::Val, c::Ty::Param { name: "T".into() }),
        )],
        needs: vec![],
        ret: c::FnResult::Owned { ty: c::Ty::unit() },
        result: "result".into(),
        gives: vec![],
        results: 0,
        c_abi: false,
        drop_def: false,
        erased: false,
        intrinsic: Some(c::Intrinsic::Drop),
        closed: vec![],
        module: None,
    }
}

impl used_params::Known for Env {
    fn of_fn(&self, path: &str, i: usize) -> used_params::Used {
        let used = || {
            let name = &self.logic_generics.get(path)?.get(i)?.name;
            self.used_params.get(path)?.get(name)
        };
        used().copied().unwrap_or(used_params::Used::All)
    }

    fn of_type(&self, path: &str, i: usize) -> used_params::Exact {
        let used = self.exact_params.get(path).and_then(|used| used.get(i));
        used.copied().unwrap_or(used_params::Exact::Logic)
    }

    fn own_model(&self, path: &str) -> bool {
        self.own_models.contains_key(path)
    }

    fn logical(&self, path: &str) -> bool {
        self.logical_adts.contains_key(path)
    }
}

/// Borrow only the declarations used for model and interface lookup.
/// Type and value paths can coincide. Never let their input order choose
/// which declaration owns a model. Iteration order remains source order.
#[derive(Default)]
struct DeclarationIndex<'a> {
    contracts: BTreeMap<&'a str, (&'a t::TypedDecl, &'a t::FnDecl)>,
    structs: BTreeMap<&'a str, &'a [t::TyParam]>,
    logic: BTreeMap<&'a str, usize>,
    functions: Vec<(&'a t::TypedDecl, &'a t::FnDecl)>,
}

/// An index parameter of an implementation of a trait, and what fixes it
/// (`core.check.trait`).
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ImplIndex {
    pub name: String,
    /// Whether selecting the implementation solves for it
    /// (`types.logical.opaque`).
    pub opaque: bool,
    /// The position of the trait's index it is, if it is one
    /// (`impl<i: Nat> Tr<i> for X`): the implementation's logical members
    /// take it as their own first argument, as the trait's do. Its
    /// witness is open over any other.
    pub of_trait: Option<usize>,
    /// Where the types it is for have it, if they do.
    pub place: Option<IndexPlace>,
}

/// An index of a type an implementation is for.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct IndexPlace {
    /// The receiver's type, 0, or the trait's argument before this one.
    pub of: usize,
    /// The way from there to the type that has the index, through type
    /// arguments and the parts of tuples.
    pub way: Vec<usize>,
    /// Its position among that type's indices.
    pub at: usize,
}

/// The type a bound of `scope` fixes `t` to, where `t` is an associated type
/// of one of its parameters (`T: Tr<N = U>`).
fn at_binding<'a>(scope: &'a [c::TyParam], t: &'a c::Ty) -> &'a c::Ty {
    let mut t = t;
    // a binding may lead back to itself
    for _ in 0..64 {
        let c::Ty::Assoc {
            r#trait,
            name,
            args,
            ..
        } = t
        else {
            break;
        };
        let Some((c::Ty::Param { name: of }, rest)) = args.split_first() else {
            break;
        };
        let bounds = scope.iter().filter(|q| q.name == *of);
        let mut fixed = bounds
            .flat_map(|q| &q.bounds)
            .filter(|b| b.r#trait == *r#trait && b.args == rest)
            .flat_map(|b| &b.bindings)
            .filter(|(n, _)| n == name);
        match fixed.next() {
            Some((_, u)) => t = u,
            None => break,
        }
    }
    t
}

/// The index parameters of the implementation `i` of a trait.
fn impl_indices(d: &t::TypedDecl, i: &t::ImplDecl) -> Vec<ImplIndex> {
    let Some(tr) = &i.r#trait else {
        return vec![];
    };
    let is = |id: t::TermId, q: &t::LogicalParam| {
        matches!(d.term(id).kind, t::ExprKind::Local(l)
            if i.locals[l.0 as usize].name == q.name)
    };
    i.indices
        .iter()
        .map(|q| ImplIndex {
            name: q.name.clone(),
            opaque: q.opaque,
            of_trait: tr.indices.iter().position(|&id| is(id, q)),
            place: std::iter::once(&i.self_ty)
                .chain(&tr.args)
                .enumerate()
                .find_map(|(of, &ty)| {
                    let mut way = vec![];
                    let at = index_place(d, ty, &|id| is(id, q), &mut way)?;
                    Some(IndexPlace { of, way, at })
                }),
        })
        .collect()
}

/// The way to the first type in `ty` with an index `is` holds of, and that
/// index's position.
fn index_place(
    d: &t::TypedDecl,
    ty: t::TyId,
    is: &dyn Fn(t::TermId) -> bool,
    way: &mut Vec<usize>,
) -> Option<usize> {
    let parts = match d.ty(ty) {
        t::Ty::Adt { args, indices, .. } => {
            if let Some(at) = indices.iter().position(|&id| is(id)) {
                return Some(at);
            }
            args
        }
        t::Ty::Tuple(parts) => parts,
        _ => return None,
    };
    parts.iter().enumerate().find_map(|(k, &part)| {
        way.push(k);
        let at = index_place(d, part, is, way);
        if at.is_none() {
            way.pop();
        }
        at
    })
}

/// The index at `place` of the types `at`, the receiver's first.
fn index_at(d: &t::TypedDecl, at: &[t::TyId], place: &IndexPlace) -> Option<t::TermId> {
    let mut ty = *at.get(place.of)?;
    for &k in &place.way {
        ty = match d.ty(ty) {
            t::Ty::Adt { args: parts, .. } | t::Ty::Tuple(parts) => *parts.get(k)?,
            _ => return None,
        };
    }
    match d.ty(ty) {
        t::Ty::Adt { indices, .. } => indices.get(place.at).copied(),
        _ => None,
    }
}

/// What a static's declaration says of it to the bodies that name it.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Static {
    /// Its type, and the logical arguments written in it, which the typer
    /// keeps for no other declaration.
    pub ty: c::Ty,
    pub indices: Vec<c::TmTree>,
    /// What logic reads it as, where that is known
    /// ([`Types::static_value`]).
    pub value: Option<c::TmTree>,
}

/// What fixes the indices of a function's parameter's type, where it has
/// any to fix.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ParamIndices {
    /// `Self`: the call's first type, its indices those of its receiver.
    SelfType,
    /// A record type whose indices are the fn's own logical parameters,
    /// by position in its logical group (`None` for another term).
    Logical(Vec<Option<usize>>),
}

fn param_indices(d: &t::TypedDecl, f: &t::FnDecl) -> Vec<Option<ParamIndices>> {
    f.params
        .iter()
        // a receiver taken as its snapshot (`self: Snap<Self>`) has the
        // indices of its type
        .map(|q| match d.ty(unsnap(d, q.ty)) {
            t::Ty::Param(a) if a == "Self" => Some(ParamIndices::SelfType),
            t::Ty::Adt { indices, .. } if !indices.is_empty() => Some(ParamIndices::Logical(
                indices
                    .iter()
                    .map(|&id| match d.term(id).kind {
                        t::ExprKind::Local(l) => f.generic.iter().position(|(g, _)| *g == l),
                        _ => None,
                    })
                    .collect(),
            )),
            _ => None,
        })
        .collect()
}

/// `T` for `Snap<T>`, else the type itself.
pub(crate) fn unsnap(d: &t::TypedDecl, ty: t::TyId) -> t::TyId {
    match d.ty(ty) {
        t::Ty::Snap(u) => *u,
        _ => ty,
    }
}

/// Logic functions, permission steps and implementation witnesses all
/// pass the same named bounds and fixed associated types.
/// The type parameters a logic fn takes as a run-time function takes
/// them (`Env::runtime_params`): those not logical, bounded or not. A const
/// parameter is no type.
fn runtime_type_params(params: &[t::TyParam]) -> Vec<String> {
    params
        .iter()
        .filter(|q| !q.logical && !q.r#const)
        .map(|q| q.name.clone())
        .collect()
}

/// The names of the const parameters among `params`.
fn numbers(params: &[t::TyParam]) -> BTreeSet<String> {
    let consts = params.iter().filter(|q| q.r#const);
    consts.map(|q| q.name.clone()).collect()
}

fn logic_generics(d: &t::TypedDecl, params: &[t::TyParam]) -> Vec<LogicGeneric> {
    params
        .iter()
        .map(|q| {
            let bounds = q.bounds.iter().map(|b| {
                let mut fixed: Vec<String> = b.bindings.iter().map(|(n, _)| n.clone()).collect();
                // a logical parameter's snapshot type is the parameter
                // (`types.logical.snapshot`): no binder of its own
                if q.logical {
                    fixed.push(RECEIVER_SNAPSHOT.into());
                }
                (d.path_of(b.r#trait).to_string(), fixed)
            });
            LogicGeneric {
                name: q.name.clone(),
                r#const: q.r#const,
                bounds: bounds.collect(),
            }
        })
        .collect()
}

/// The type parameter `a` whose model `ty` is: `<a as Model>::M`.
fn model_param(d: &t::TypedDecl, ty: t::TyId) -> Option<&str> {
    match d.ty(ty) {
        t::Ty::Assoc { r#trait, args, .. } if d.path_of(*r#trait) == MODEL => {
            match args.first().map(|a| d.ty(*a)) {
                Some(t::Ty::Param(a)) => Some(a),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The bounds among `wheres` on the model of a type parameter, each with
/// that parameter ([`Env::logic_wheres`]).
fn logic_wheres(d: &t::TypedDecl, wheres: &[t::WhereBound]) -> Vec<(String, String)> {
    wheres
        .iter()
        .filter_map(|w| {
            let a = model_param(d, w.ty)?;
            Some((a.to_string(), d.path_of(w.bound.r#trait).to_string()))
        })
        .collect()
}

impl Env {
    /// The view of a set of declarations, its terms in `st`, for a target
    /// that aligns scalars to their size.
    pub fn of(st: &mut Store, pointer_width: u32, decls: &[t::TypedDecl]) -> Env {
        // Clients extend a clone of the completed environment. Share its
        // declarations even when the library was built directly from source.
        let mut env = Env::empty(pointer_width).with(st, decls);
        env.share();
        env
    }

    /// The declared proposition Core names `name`.
    fn prop_named(&self, name: &str) -> Option<&props::PropInfo> {
        self.props.get(name)
    }

    /// Mark the client declarations, separately from the checked library
    /// whose definitions also implement the compiler's primitive reductions.
    pub(crate) fn source(mut self, decls: &[impl std::borrow::Borrow<t::TypedDecl>]) -> Self {
        for d in decls {
            let d = d.borrow();
            // A derived structural relation is the model's field-wise
            // definition (gen.derive.model.relations). A handwritten
            // implementation with the same name remains opaque. The body of
            // an `open` one is for every proof to see (logic.fn.open).
            if let t::DeclKind::LogicFn(f) = &d.kind
                && !f.attrs.structural_comparison
                && !f.attrs.open
            {
                self.source_logic
                    .insert(d.path_of(d.path).to_string(), false);
            }
        }
        let members: BTreeSet<_> = decls
            .iter()
            .map(|d| d.borrow())
            .filter_map(|d| match &d.kind {
                t::DeclKind::Impl(i) if i.r#trait.is_some() => {
                    Some(i.members.iter().map(|(_, f)| d.path_of(*f)))
                }
                _ => None,
            })
            .flatten()
            .collect();
        for d in decls {
            let d = d.borrow();
            let name = d.path_of(d.path);
            if members.contains(name) && restate::has_open_contract(d) {
                self.restated.insert(name.to_string());
            }
            if let t::DeclKind::Impl(i) = &d.kind {
                let met = i.super_impls.iter().filter_map(|(_, r)| match r {
                    t::ImplRef::Impl { path, .. } => Some(d.path_of(*path).to_string()),
                    _ => None,
                });
                self.supers_met.insert(name.to_string(), met.collect());
            }
        }
        // An implementation witness selects the member, but does not
        // authorize reduction of its body (logic.fn.opaque).
        for d in decls {
            let d = d.borrow();
            // the decider written from a body is proved through it
            if let t::DeclKind::LogicFn(f) = &d.kind
                && f.decidable == Some(t::Decidable::Body)
                && let Some(requested) = self.source_logic.get_mut(d.path_of(d.path))
            {
                *requested = true;
            }
            for &path in &d.opened_bodies {
                if let Some(requested) = self.source_logic.get_mut(d.path_of(path)) {
                    *requested = true;
                }
            }
        }
        self
    }

    /// The view of no declarations on `target`.
    pub fn on(target: proverb_target::Target) -> Env {
        Env {
            scalar_align: target.scalar_align,
            ..Env::empty(target.pointer_width.bits())
        }
    }

    /// The view of no declarations, for a target that aligns scalars to
    /// their size.
    pub fn empty(pointer_width: u32) -> Env {
        Env {
            pointer_width,
            scalar_align: proverb_target::ScalarAlign::NATURAL,
            members: LayeredMap::new(),
            structs: LayeredMap::new(),
            perms: LayeredSet::new(),
            enums: LayeredMap::new(),
            adts: (LayeredVec::new(), LayeredVec::new()),
            drop_fns: LayeredSet::new(),
            type_levels: LayeredMap::new(),
            large_types: BTreeSet::new(),
            logical_adts: LayeredMap::new(),
            models: LayeredMap::new(),
            awaited: BTreeSet::new(),
            model_inductives: LayeredVec::new(),
            logic_fns: Table::default(),
            logic_types: Table::default(),
            prelude_fns: LayeredMap::new(),
            gives: LayeredMap::new(),
            accessors: LayeredSet::new(),
            decidable: LayeredSet::new(),
            decided_by: LayeredMap::new(),
            element_projections: LayeredSet::new(),
            tuple_accessors: LayeredSet::new(),
            unreachable_fns: LayeredSet::new(),
            statics: LayeredMap::new(),
            pow_fn: None,
            decidable_eq: None,
            list_get: None,
            funext_fn: None,
            fungible: None,
            scope_trait: None,
            scope_trait_mut: None,
            during_trait: None,
            during_trait_mut: None,
            period_trait: None,
            one_thread: None,
            interfaces: LayeredMap::new(),
            contract_calls: LayeredMap::new(),
            simple_supers: LayeredMap::new(),
            trait_bounds: LayeredMap::new(),
            bound_traits: LayeredMap::new(),
            bound: LayeredMap::new(),
            logic_decls: LayeredSet::new(),
            impl_members: Table::default(),
            impl_indices: LayeredMap::new(),
            runtime_params: LayeredMap::new(),
            used_params: LayeredMap::new(),
            exact_params: LayeredMap::new(),
            unnamed: BTreeMap::new(),
            no_snapshot: BTreeMap::new(),
            param_indices: LayeredMap::new(),
            logic_cycles: LayeredMap::new(),
            dependent_results: LayeredMap::new(),
            result_tuples: LayeredMap::new(),
            source_logic: BTreeMap::new(),
            restated: BTreeSet::new(),
            supers_met: BTreeMap::new(),
            law_calls: BTreeMap::new(),
            runtime_calls: BTreeMap::new(),
            field_witnesses: LayeredMap::new(),
            field_keys: LayeredMap::new(),
            witnesses: Table::default(),
            super_witnesses: Table::default(),
            assoc_terms: LayeredMap::new(),
            fn_proofs: LayeredMap::new(),
            logic_generics: Table::default(),
            logic_wheres: LayeredMap::new(),
            trait_assocs: LayeredMap::new(),
            indexed_assocs: LayeredMap::new(),
            refused_supers: LayeredMap::new(),
            copy_assocs: LayeredMap::new(),
            logical_assocs: LayeredMap::new(),
            snap_shapes: LayeredMap::new(),
            snaps: LayeredVec::new(),
            logical_args: LayeredMap::new(),
            own_models: LayeredMap::new(),
            own_model_fns: LayeredSet::new(),
            own_holders: LayeredSet::new(),
            props: LayeredMap::new(),
            exists: None,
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
        self.with_inputs(st, decls, 1)
    }

    /// Fills [`Env::used_params`] for the logic fns of `inputs` and
    /// [`Env::exact_params`] for the types that `types` declare. A trait's
    /// members, and an implementation's of one, take what the trait's
    /// interface gives them, which is all of their parameters.
    fn read_used_params(
        &mut self,
        inputs: &DeclarationIndex<'_>,
        implementations: &[(&t::TypedDecl, &t::ImplDecl, &t::TraitRef)],
        types: &[&t::TypedDecl],
    ) {
        let members: BTreeSet<&str> = (implementations.iter())
            .flat_map(|(d, i, _)| i.members.iter().map(|(_, f)| d.path_of(*f)))
            .collect();
        let fns: Vec<used_params::LogicFn<'_>> = (inputs.dependency_rounds().into_iter().flatten())
            .map(|(d, f)| (d.path_of(d.path), d, f))
            .filter(|(path, ..)| {
                self.runtime_params.contains_key(*path)
                    && !self.members.contains_key(*path)
                    && !members.contains(path)
            })
            .collect();
        let (used, exact) = used_params::of(&fns, types, self);
        self.used_params.extend(used);
        self.exact_params.extend(exact);
    }

    /// Fills [`Env::logic_cycles`] for the logic fns of `inputs`. A trait's
    /// members, and an implementation's of one, can be in no such cycle, nor
    /// can a fn without a measure: each keeps the one it is on a cycle of
    /// definitions (`logical_cycles`).
    fn read_logic_cycles(
        &mut self,
        inputs: &DeclarationIndex<'_>,
        implementations: &[(&t::TypedDecl, &t::ImplDecl, &t::TraitRef)],
    ) {
        let mut fns: BTreeMap<&str, &t::TypedDecl> = (inputs.functions.iter())
            .filter(|(_, f)| f.decreases.is_some() && f.body.is_some())
            .map(|(d, _)| (d.path_of(d.path), *d))
            .filter(|(path, _)| !self.members.contains_key(*path))
            .collect();
        if fns.len() < 2 {
            return;
        }
        for (d, i, _) in implementations {
            for (_, f) in &i.members {
                fns.remove(d.path_of(*f));
            }
        }
        self.logic_cycles.extend(cycles::of(&fns));
    }

    /// [`Self::with`], on up to `threads` workers, which never change the
    /// view.
    pub(crate) fn with_inputs(
        self,
        st: &mut Store,
        decls: &[impl std::borrow::Borrow<t::TypedDecl>],
        threads: usize,
    ) -> Env {
        let mut env = self;
        let mut inputs = DeclarationIndex::default();
        // each logic fn's run-time type parameters (`Env::runtime_params`),
        // its trait's left out once the trait members are known
        let mut runtime_params: Vec<(String, Vec<String>, Vec<String>)> = vec![];
        // Preserve declaration order within each dependent pass. Ordinary
        // runtime functions without proof parameters leave no work here
        // after their header has been recorded.
        let mut aggregates = Vec::new();
        // The `Drop` trait's path, wherever its declaration stands: a `drop`
        // of an implementation for a type with no declaration of its own
        // (a tuple) is a drop function too.
        let drop_traits: std::collections::BTreeSet<&str> = decls
            .iter()
            .filter_map(|d| {
                let d = d.borrow();
                (d.lang.as_deref() == Some("drop") && matches!(d.kind, t::DeclKind::Trait(_)))
                    .then(|| d.path_of(d.path))
            })
            .collect();
        let snapshots = env.model_snapshots(decls);
        let mut implementations = Vec::new();
        let mut traits = Vec::new();
        let mut contracts = Vec::new();
        let mut statics = Vec::new();
        let mut propositions = Vec::new();
        for d in decls {
            let d = d.borrow();
            let path = d.path_of(d.path);
            if let Some(core) = d.lang.as_deref().and_then(bound_name) {
                env.bound.insert(path.to_string(), core);
            }
            // a language item the tree names with no tree of its own
            // (`Share`)
            for (p, lang) in &d.langs {
                if let Some(core) = bound_name(lang) {
                    env.bound.insert(d.path_of(*p).to_string(), core);
                }
            }
            match &d.kind {
                t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f)
                    if f.type_params.iter().any(|q| !q.bounds.is_empty()) =>
                {
                    env.bound_traits
                        .insert(path.to_string(), bound_traits(d, &f.type_params));
                }
                // An inherent implementation goes by its type's path, which
                // names the type's own bounds; each member carries the
                // implementation's.
                t::DeclKind::Impl(i)
                    if i.r#trait.is_some()
                        && i.type_params.iter().any(|q| !q.bounds.is_empty()) =>
                {
                    env.bound_traits
                        .insert(path.to_string(), bound_traits(d, &i.type_params));
                }
                t::DeclKind::Struct(t::StructDecl { type_params, .. })
                | t::DeclKind::Enum(t::EnumDecl { type_params, .. })
                    if type_params.iter().any(|q| !q.bounds.is_empty()) =>
                {
                    env.bound_traits
                        .insert(path.to_string(), bound_traits(d, type_params));
                }
                _ => {}
            }
            match &d.kind {
                t::DeclKind::Static { ty, mutable, init } => {
                    statics.push((path, d, *ty, *mutable, init))
                }
                t::DeclKind::Fn(f) => {
                    if !f.needs.is_empty()
                        || !f.gives.is_empty()
                        || matches!(d.ty(f.ret), t::Ty::Adt { indices, .. } if !indices.is_empty())
                        || !f.result_parts.is_empty()
                    {
                        inputs.contracts.insert(path, (d, f));
                    }
                    if f.attrs.lang.as_deref() == Some(UNREACHABLE) {
                        env.unreachable_fns.insert(path.to_string());
                    }
                    env.declare(d, f);
                    if described(d, f) {
                        contracts.push((d, f));
                    }
                    // a call infers a generic logical argument from an
                    // argument's type where the typer cannot
                    // ([`Body::call_indices`])
                    if !f.generic.is_empty() {
                        let indices = param_indices(d, f);
                        if indices.iter().any(Option::is_some) {
                            env.param_indices.insert(path.to_string(), indices);
                        }
                    }
                }
                t::DeclKind::LogicFn(f) => {
                    inputs.logic.insert(path, inputs.functions.len());
                    inputs.functions.push((d, f));
                    let path = path.to_string();
                    if f.body.is_none()
                        && let Some(name) = f.attrs.lang.as_deref().and_then(logic::logic_lang_item)
                        // a layout's takes the target's largest size first
                        && !name.starts_with("Layout.")
                    {
                        env.prelude_fns.insert(path.clone(), name.to_string());
                    }
                    if f.attrs.lang.as_deref() == Some(POW) {
                        env.pow_fn = Some(path.clone());
                    } else if f.attrs.lang.as_deref() == Some("list.get") {
                        env.list_get = Some(path.clone());
                    } else if f.attrs.lang.as_deref() == Some("funext") {
                        env.funext_fn = Some(path.clone());
                    }
                    match &f.decidable {
                        Some(t::Decidable::Body) => {
                            env.decidable.insert(path.clone());
                        }
                        Some(t::Decidable::By { proof, .. }) => {
                            let proof = d.path_of(*proof).to_string();
                            env.decided_by.insert(path.clone(), proof);
                        }
                        None => {}
                    }
                    let generics = logic_generics(d, &f.type_params);
                    env.logic_generics.insert(path.clone(), generics);
                    let runtime = runtime_type_params(&f.type_params);
                    if !runtime.is_empty() {
                        let names = f.type_params.iter().map(|q| q.name.clone()).collect();
                        runtime_params.push((path.clone(), names, runtime));
                    }
                    let wheres = logic_wheres(d, &f.wheres);
                    if !wheres.is_empty() {
                        env.logic_wheres.insert(path.clone(), wheres);
                    }
                    let indices = param_indices(d, f);
                    if indices.iter().any(Option::is_some) {
                        env.param_indices.insert(path.clone(), indices);
                    }
                    env.logic_decls.insert(path);
                }
                t::DeclKind::Impl(i) => {
                    if let Some(tr) = &i.r#trait {
                        implementations.push((d, i, tr));
                        if drop_traits.contains(d.path_of(tr.r#trait)) {
                            for (_, f) in &i.members {
                                env.drop_fns.insert(d.path_of(*f).to_string());
                            }
                        }
                    }
                    let path = path.to_string();
                    let members: BTreeMap<String, String> = i
                        .members
                        .iter()
                        .map(|(m, f)| (m.clone(), d.path_of(*f).to_string()))
                        .collect();
                    // a generic implementation's parameters and bounds,
                    // which its witness is open over (`core.check.trait`)
                    if !i.type_params.is_empty() {
                        let generics = logic_generics(d, &i.type_params);
                        env.logic_generics.insert(path.clone(), generics);
                        let wheres = logic_wheres(d, &i.wheres);
                        if !wheres.is_empty() {
                            env.logic_wheres.insert(path.clone(), wheres);
                        }
                    }
                    let indices = impl_indices(d, i);
                    if !indices.is_empty() {
                        env.impl_indices.insert(path.clone(), indices);
                    }
                    // its witness, open over its run-time parameters
                    let runtime = runtime_type_params(&i.type_params);
                    if !runtime.is_empty() {
                        env.runtime_params.insert(path.clone(), runtime);
                    }
                    env.impl_members.insert(path, members);
                }
                t::DeclKind::Perm(_) => {
                    env.perms.insert(path.to_string());
                }
                t::DeclKind::Prop(p) => {
                    if d.lang.as_deref() == Some("exists") {
                        env.exists = Some(path.to_string());
                    }
                    propositions.push((d, p));
                }
                t::DeclKind::Trait(tr) => {
                    match d.lang.as_deref() {
                        Some("fungible") => env.fungible = Some(path.to_string()),
                        Some("scope") => env.scope_trait = Some(path.to_string()),
                        Some("scope_mut") => env.scope_trait_mut = Some(path.to_string()),
                        Some("during") => env.during_trait = Some(path.to_string()),
                        Some("during_mut") => env.during_trait_mut = Some(path.to_string()),
                        Some("period") => env.period_trait = Some(path.to_string()),
                        Some("drop") => {
                            let own = tr.members.iter().map(|(_, m)| d.path_of(*m).to_string());
                            env.drop_fns.extend(own);
                        }
                        _ => {}
                    }
                    traits.push((d, tr));
                    if d.lang.as_deref() == Some(declared::DECIDABLE_EQ) {
                        env.decidable_eq = Some(path.to_string());
                    }
                    env.trait_assocs.insert(path.to_string(), tr.assocs.clone());
                    let indexed: Vec<String> = (tr.assoc_decls.iter())
                        .filter(|a| !a.indices.is_empty())
                        .map(|a| a.name.clone())
                        .collect();
                    if !indexed.is_empty() {
                        env.indexed_assocs.insert(path.to_string(), indexed);
                    }
                    let logical: Vec<String> = (tr.assoc_decls.iter())
                        .filter(|a| a.logical)
                        .map(|a| a.name.clone())
                        .collect();
                    if !logical.is_empty() {
                        env.logical_assocs.insert(path.to_string(), logical);
                    }
                    let copy: Vec<String> = tr
                        .assoc_decls
                        .iter()
                        .filter(|a| a.copy)
                        .map(|a| a.name.clone())
                        .collect();
                    if !copy.is_empty() {
                        let name = env
                            .bound
                            .get(path)
                            .cloned()
                            .unwrap_or_else(|| path.to_string());
                        env.copy_assocs.insert(name, copy);
                    }
                }
                t::DeclKind::Struct(s) => {
                    if d.lang.as_deref() == Some("one_thread") {
                        env.one_thread = Some(path.to_string());
                    }
                    aggregates.push(d);
                    if s.logical {
                        env.logical_adts
                            .insert(path.to_string(), LogicalAdt::of(path, &s.type_params));
                    } else {
                        inputs.structs.insert(path, &s.type_params);
                        // a struct's indices key its type, outside its
                        // fields' values, so its model, which is of the
                        // values, takes none of them (`types.param.index`)
                        env.models.insert(
                            path.to_string(),
                            LogicalAdt::model_of(
                                &format!("{path}.model"),
                                &s.type_params,
                                &snapshots[path],
                            ),
                        );
                    }
                }
                t::DeclKind::Enum(e) => {
                    aggregates.push(d);
                    if e.logical {
                        // A type bound to Core's own is Core's inductive.
                        let name = env.bound.get(path).map_or(path, String::as_str);
                        env.logical_adts
                            .insert(path.to_string(), LogicalAdt::of(name, &e.type_params));
                    } else {
                        env.models.insert(
                            path.to_string(),
                            LogicalAdt::model_of(
                                &format!("{path}.model"),
                                &e.type_params,
                                &snapshots[path],
                            ),
                        );
                    }
                }
            }
        }
        type_levels::classify(&mut env.type_levels, decls);
        // A field may name an enum model before any runtime declaration
        // is elaborated. Its level arguments already depend on its kind.
        for &d in &aggregates {
            if let t::DeclKind::Enum(e) = &d.kind {
                let path = d.path_of(d.path).to_string();
                let variants = e
                    .variants
                    .iter()
                    .map(|(v, fs)| {
                        let runtime = fs.iter().filter(|f| !env.logical(d, f.ty)).count();
                        (v.clone(), runtime)
                    })
                    .collect();
                env.enums.insert(path, variants);
            }
        }
        env.classify_records(&aggregates);
        // The fields' types name other logical types, so all are known
        // first. A declaration whose fields do not lower keeps none until
        // the rounds below, and its own elaboration reports why.
        let unshaped = env.lower_logical(aggregates.clone());
        // A struct's own model, from its `Model` implementation, replaces
        // its structural one (`types.logical.model.replace`).
        for &(d, i, tr) in &implementations {
            if d.path_of(tr.r#trait) != MODEL {
                continue;
            }
            let tys = Types::new(&env, d);
            if let Some((target, own)) = tys.own_model(i, &inputs) {
                env.models.remove(&target);
                env.own_model_fns.insert(own.r#fn.clone());
                env.own_models.insert(target, own);
            }
        }
        // the models to come, before those whose fields do not lower yet
        // are left out: a field's snapshot may be the shape of an aggregate
        // elaborated below, and those are retried then
        let declared: Vec<(String, LogicalAdt)> = aggregates
            .iter()
            .filter_map(|d| {
                let path = d.path_of(d.path);
                env.models.get(path).map(|m| (path.to_string(), m.clone()))
            })
            .collect();
        env.declare_models(st, &aggregates);
        // Each trait member, by its path: its type parameters start with
        // the trait's.
        for &(d, tr) in &traits {
            let parents: Vec<_> = tr
                .supertraits
                .iter()
                .filter(|b| {
                    b.args.is_empty() && b.indices.is_empty() && d.path_of(b.r#trait) != MODEL
                })
                .map(|b| d.path_of(b.r#trait).to_string())
                .collect();
            if !parents.is_empty() {
                env.simple_supers
                    .insert(d.path_of(d.path).to_string(), parents);
            }
            // the arguments follow, once every trait is here by name
            env.trait_bounds
                .insert(d.path_of(d.path).to_string(), env.bounds_of(d, tr));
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
        // A trait member's first type parameters are the trait's, which
        // its interface takes.
        for (path, names, mut runtime) in runtime_params {
            if let Some(m) = env.members.get(&path) {
                let lead = &names[..m.trait_arity.min(names.len())];
                runtime.retain(|x| !lead.contains(x));
            }
            if !runtime.is_empty() {
                env.runtime_params.insert(path, runtime);
            }
        }
        env.read_used_params(&inputs, &implementations, &aggregates);
        env.read_logic_cycles(&inputs, &implementations);
        // A value index in a stored type needs an ordinary carrier (mach.type.arg).
        for item in decls {
            let d = item.borrow();
            if !matches!(d.kind, t::DeclKind::Fn(_) | t::DeclKind::LogicFn(_)) {
                continue;
            }
            for (i, ty) in d.tys.iter().enumerate() {
                if let t::Ty::Param(n) = ty
                    && Types::new(&env, d).limited(t::TyId(i as u32))
                    && let Some(sig) = env.type_levels.get_mut(d.path_of(d.path))
                    && let Some((_, flag)) = sig.params.iter_mut().find(|(a, _)| a == n)
                {
                    *flag = false;
                }
            }
        }
        let mut with_args = vec![];
        for &(d, tr) in &traits {
            // where an argument does not lower, the declaration reports why
            if let Ok(Some(bounds)) = Types::new(&env, d).bounds_with_args(st, tr) {
                with_args.push((d.path_of(d.path).to_string(), bounds));
            }
        }
        env.trait_bounds.extend(with_args);
        for &d in &aggregates {
            let path = d.path_of(d.path).to_string();
            match &d.kind {
                t::DeclKind::Struct(s) => {
                    let fields = s
                        .fields
                        .iter()
                        .map(|f| (f.name.clone(), env.logical(d, f.ty)))
                        .collect();
                    env.structs.insert(
                        path,
                        StructFields {
                            ambient: s.ambient,
                            merged: s.merged,
                            value_indices: s.indices.iter().filter(|i| !i.opaque).count(),
                            indices: s.indices.len(),
                            sealed: s.sealed.clone(),
                            fields,
                        },
                    );
                    if let Some(f) = s.drop {
                        env.drop_fns.insert(d.path_of(f).to_string());
                    }
                }
                t::DeclKind::Enum(e) => {
                    if let Some(f) = e.drop {
                        env.drop_fns.insert(d.path_of(f).to_string());
                    }
                }
                _ => {}
            }
        }
        // the types that a struct's own model names, once all is known that a
        // type needs
        for &(d, i, tr) in &implementations {
            if d.path_of(tr.r#trait) == MODEL
                && let t::Ty::Adt { path, .. } = d.ty(i.self_ty)
                && let Some((_, m)) = i.assoc_tys.iter().find(|(n, _)| n == "M")
                && let Ok(form) = Types::new(&env, d).form(st, d.node, *m)
                && let Some(own) = env.own_models.get_mut(d.path_of(*path))
            {
                own.form = Some(form);
            }
        }
        // A language item std declares without a body is the prelude
        // definition it names, which nothing declared here changes: it is
        // lowered first, so that a field fact naming it (`n ===
        // layout_size<T>()`) reads the same term as a body does.
        for (d, f) in inputs.dependency_rounds().into_iter().flatten() {
            if f.body.is_some() || f.attrs.lang.is_none() {
                continue;
            }
            let path = d.path_of(d.path).to_string();
            let tys = Types::new(&env, d);
            let names = local_names(f);
            let (Ok(ty), Ok(v)) = (tys.logic_fn_type(f, &names), tys.logic_fn(f, &names)) else {
                continue;
            };
            env.logic_types.insert(path.clone(), ty);
            env.logic_fns.insert(path, v);
        }
        // Drop checking needs the fields of runtime aggregates, and the
        // snapshot type of one its layout. Going through every declaration
        // here also lowers and discards bodies before dispatch, even when a
        // worker can reuse the whole result.
        let unplaced = (aggregates.iter().copied()).filter(|d| match &d.kind {
            t::DeclKind::Struct(s) => !s.logical,
            t::DeclKind::Enum(e) => !e.logical,
            _ => false,
        });
        // A trait's logical member can take the snapshot of an aggregate, so
        // the layouts come before the interfaces, except where a field's
        // proof itself names a trait's member.
        let (first, later): (Vec<_>, Vec<_>) =
            unplaced.partition(|d| !d.paths.iter().any(|p| env.members.contains_key(p.as_str())));
        let mut layouts = Layouts {
            aggregates: &aggregates,
            pending: first,
            declared,
            unshaped,
            unnamed: vec![],
            holders: BTreeMap::new(),
            waiting: true,
        };
        layouts.place(st, &mut env, false);
        // A trait's logical members, from their declarations; a trait one
        // of whose members does not lower has no interface, and the member
        // reports why.
        // A trait is built after the traits of its `where` bounds, whose
        // interfaces its own names (`gen.trait.where`).
        for (d, _) in order::rounds(
            &traits,
            |(d, _)| d.path_of(d.path),
            |(d, tr)| {
                tr.wheres
                    .iter()
                    .map(|w| d.path_of(w.bound.r#trait))
                    .collect()
            },
        ) {
            if let Some(i) = build_interface(&mut env, d, &inputs) {
                env.interfaces.insert(d.path_of(d.path).to_string(), i);
            }
        }
        type_levels::bound_functions(&mut env, decls);
        // A runtime proof uses Core's binder order, including snapshot
        // and model slots introduced by unfixed associated types.
        for d in decls {
            let d = d.borrow();
            if let t::DeclKind::Fn(f) = &d.kind
                && !f.type_params.is_empty()
                && let Ok(ps) = Types::new(&env, d).ty_params(st, d.node, &f.type_params)
            {
                let names = env.runtime_level_names(&ps);
                if let Some(sig) = env.type_levels.get_mut(d.path_of(d.path)) {
                    sig.level_binders = names;
                }
            }
        }
        for (d, tr) in &traits {
            let mut calls = BTreeMap::new();
            for (m, p) in &tr.members {
                if let Some(&(md, f)) = inputs.contracts.get(d.path_of(*p)) {
                    let of = restate::contract_calls(&Types::new(&env, md), f, tr, d);
                    if of.iter().any(Option::is_some) {
                        calls.insert(m.clone(), of);
                    }
                }
            }
            if !calls.is_empty() {
                env.contract_calls
                    .insert(d.path_of(d.path).to_string(), calls);
            }
        }
        for &(d, i, tr) in &implementations {
            if i.type_params.is_empty()
                && tr.args.is_empty()
                && let t::Ty::Adt {
                    path,
                    args,
                    indices,
                } = d.ty(i.self_ty)
                && args.is_empty()
                && indices.is_empty()
            {
                let key =
                    c::kernel::dict_name(d.path_of(*path), &env.core_trait(d.path_of(tr.r#trait)));
                let path = d.path_of(d.path).to_string();
                env.field_keys.insert(path.clone(), key.clone());
                env.field_witnesses.insert(key, path);
            }
            if let Some(calls) = env.contract_calls.get(d.path_of(tr.r#trait)) {
                let members = &env.impl_members[d.path_of(d.path)];
                for (m, calls) in calls {
                    let Some(path) = members.get(m) else { continue };
                    if let Some(&(md, f)) = inputs.contracts.get(path.as_str()) {
                        let open = restate::written_out(&Types::new(&env, md), f, members);
                        if let Some(mut counts) = env.gives.get(path).cloned() {
                            counts.open = open;
                            env.gives.insert(path.clone(), counts);
                        }
                    }
                    if env.restated.contains(path) || !inputs.contracts.contains_key(path.as_str())
                    {
                        continue;
                    }
                    let calls = calls
                        .iter()
                        .map(|call| {
                            let (declared, args) = call.as_ref()?;
                            let (of, member) = declared.rsplit_once("::")?;
                            let pred = if of == d.path_of(tr.r#trait) {
                                members.get(member)?
                            } else {
                                let mut met = (i.super_impls.iter())
                                    .filter(|(s, _)| d.path_of(*s) == of)
                                    .map(|(_, r)| r);
                                // one trait at several arguments: only an
                                // `unfold!` says which is meant
                                let (Some(t::ImplRef::Impl { path, .. }), None) =
                                    (met.next(), met.next())
                                else {
                                    return None;
                                };
                                env.impl_members.get(d.path_of(*path))?.get(member)?
                            };
                            *env.source_logic.get_mut(pred)? = true;
                            Some((pred.clone(), args.clone()))
                        })
                        .collect::<Vec<_>>();
                    if calls.iter().any(Option::is_some) {
                        env.runtime_calls.insert(path.clone(), calls);
                        env.restated.insert(path.clone());
                    }
                }
            }
            if let Some(iface) = env.interfaces.get(d.path_of(tr.r#trait)) {
                let members = &env.impl_members[d.path_of(d.path)];
                for (law, ty) in &iface.members {
                    if !i.type_params.is_empty() || !iface.laws.contains(law) {
                        continue;
                    }
                    let Some(path) = members.get(law) else {
                        continue;
                    };
                    if !env.source_logic.contains_key(path) || env.restated.contains(path) {
                        continue;
                    }
                    let calls = restate::calls(ty, members);
                    if calls.iter().all(Option::is_none) {
                        continue;
                    }
                    for (pred, _) in calls.iter().flatten() {
                        if let Some(request) = env.source_logic.get_mut(pred) {
                            *request = true;
                        }
                    }
                    env.law_calls.insert(
                        path.clone(),
                        (
                            d.path_of(d.path).to_string(),
                            d.path_of(tr.r#trait).to_string(),
                            calls,
                        ),
                    );
                    env.restated.insert(path.clone());
                }
            }
        }
        // The witness of each implementation of a trait with logical members,
        // with its associated types' snapshot types, for its declaration and
        // for the calls that pass it.
        // An implementation's witness may hold those of the implementations
        // meeting its trait's `where` bounds: built in rounds.
        // An associated type's terms can wait for the shape of a struct of
        // this program, declared below: those still missing are tried again.
        let mut pending = implementations;
        // What meets an implementation's supertraits waits for their
        // witnesses in the same way.
        let mut partial: Vec<_> = (pending.iter())
            .filter(|(_, i, _)| !i.super_impls.is_empty())
            .map(|&(d, i, _)| (d, i))
            .collect();
        let mut incomplete = vec![];
        // The terms known by now, whether some are new, whether they are all,
        // and whether they are, and none was made in want of another's.
        let assoc_terms = |env: &Env, d: &t::TypedDecl, i: &t::ImplDecl| {
            let known = env.assoc_terms.get(d.path_of(d.path));
            let mut terms = known.cloned().unwrap_or_default();
            let known = terms.len();
            let waits = std::cell::Cell::new(false);
            let tys = Types {
                waits: Some(&waits),
                ..Types::new(env, d)
            };
            for (n, u) in &i.assoc_tys {
                if terms.iter().all(|(m, _)| m != n)
                    && let Ok(t) = tys.type_arg_terms(d.node, *u)
                {
                    terms.push((n.clone(), t));
                }
            }
            let (new, whole) = (terms.len() > known, terms.len() == i.assoc_tys.len());
            (terms, new, whole, whole && !waits.get())
        };
        let mut collect_witnesses = |env: &mut Env| {
            loop {
                let mut found = vec![];
                let before = incomplete.len();
                pending.retain(|&(d, i, tr)| {
                    let Some(iface) = env.interfaces.get(d.path_of(tr.r#trait)) else {
                        // another trait's logic may name its associated types
                        if !i.assoc_tys.is_empty() {
                            incomplete.push((d, i));
                        }
                        return false;
                    };
                    let path = d.path_of(d.path);
                    if env.witnesses.contains_key(path) {
                        return false;
                    }
                    let tys = Types::new(env, d);
                    let Ok(w) = tys.witness(d.node, iface, i, tr) else {
                        return true;
                    };
                    found.push((path.to_string(), w));
                    incomplete.push((d, i));
                    false
                });
                let mut supers = vec![];
                partial.retain(|&(d, i)| {
                    let path = d.path_of(d.path);
                    let known = env.super_witnesses.get(path).map_or(0, Vec::len);
                    let (met, all) = Types::new(env, d).super_witnesses(d.node, i);
                    if met.len() > known {
                        supers.push((path.to_string(), met));
                    }
                    !all
                });
                let mut added = !found.is_empty() || !supers.is_empty();
                env.witnesses.extend(found);
                env.super_witnesses.extend(supers);
                // Most wait for no other, so workers make them all first.
                let first: &[(&t::TypedDecl, &t::ImplDecl)] = &incomplete[before..];
                let made = |j: usize| assoc_terms(env, first[j].0, first[j].1);
                let made = proverb_work::map_items(first.len(), threads, made);
                let old = std::iter::repeat_with(|| None).take(before);
                let mut made = old.chain(made.into_iter().map(Some));
                incomplete.retain(|&(d, i)| {
                    let made = made.next().expect("one for each");
                    let alone = made.filter(|&(_, _, _, alone)| alone);
                    let made = alone.unwrap_or_else(|| assoc_terms(env, d, i));
                    let (terms, new, whole, _) = made;
                    if new {
                        added = true;
                        env.assoc_terms.insert(d.path_of(d.path).to_string(), terms);
                    }
                    !whole
                });
                if !added {
                    break;
                }
            }
        };
        collect_witnesses(&mut env);
        for &(d, f) in &contracts {
            env.describe_proofs(d, f);
        }
        layouts.pending.extend(later);
        layouts.place(st, &mut env, true);
        let unnamed = layouts.unnamed.iter().map(|(_, d)| *d);
        let unnamed: Vec<&t::TypedDecl> = unnamed.chain(layouts.pending.iter().copied()).collect();
        env.unnamed.extend(no_snapshot::groups(&unnamed));
        // a logical one may be left because its proof is about itself
        // (`types.logical.recursive.contents`), and what contains it need not
        // be left
        if !layouts.unshaped.is_empty() {
            let groups = no_snapshot::groups(&aggregates);
            let left = layouts.unshaped.iter().map(|d| d.path_of(d.path));
            (env.unnamed).extend(left.map(|path| (path.to_string(), groups[path].clone())));
        }
        let explained = no_snapshot::explain(&env, &unnamed);
        env.no_snapshot.extend(explained);
        // Only unresolved witnesses can depend on the receiver's field
        // shapes. Retry them with the newly available aggregate layouts.
        collect_witnesses(&mut env);
        // A logic fn that does not lower keeps none, and its own
        // elaboration reports why. A logic fn is lowered after the logic
        // fns its declaration names, so a call meets the callee's
        // definition (a language item's prelude constant) and `unfold!`
        // its body. What that order misses (a member opened at its
        // implementation, a cycle) a later round retries: types and
        // definitions are lowered in rounds, each taking those not
        // lowered yet, until a round adds nothing.
        // A declared proposition's parameters come with the types, and its
        // conditions, which may call logic fns, with the definitions.
        // Those that name none of each other are lowered side by side, each
        // with what the ones before them added.
        let mut logic = inputs.dependency_rounds();
        // A round lowers its types before its definitions. A fn std declares
        // without a body is the prelude definition it names, in a type too,
        // so these come before the rounds.
        for &(d, f) in logic.iter().flatten() {
            if f.body.is_some() || f.attrs.lang.is_none() {
                continue;
            }
            let path = d.path_of(d.path);
            let (tys, names) = (Types::new(&env, d), local_names(f));
            if let (Ok(ty), Ok(v)) = (tys.logic_fn_type(f, &names), tys.logic_fn(f, &names)) {
                env.logic_types.insert(path.to_string(), ty);
                env.logic_fns.insert(path.to_string(), v);
            }
        }
        while !logic.is_empty() || !propositions.is_empty() {
            let mut added = false;
            for &(d, p) in &propositions {
                let tys = Types::new(&env, d);
                if let Ok(head) = tys.prop_head(p)
                    && !env.props.contains_key(&head.name)
                {
                    env.props.insert(head.name.clone(), head);
                    added = true;
                }
            }
            for round in &logic {
                let types = side_by_side(round, threads, |d, f| {
                    if env.logic_types.contains_key(d.path_of(d.path)) {
                        return None;
                    }
                    let tys = Types::new(&env, d);
                    tys.logic_fn_type(f, &local_names(f)).ok()
                });
                for (&(d, _), ty) in round.iter().zip(types) {
                    if let Some(ty) = ty {
                        env.logic_types.insert(d.path_of(d.path).to_string(), ty);
                        added = true;
                    }
                }
            }
            propositions.retain(|&(d, p)| {
                let path = d.path_of(d.path);
                let name = env.bound.get(path).map_or(path, |b| b).to_string();
                let Some(head) = env.props.get(&name) else {
                    return true;
                };
                if p.arms.is_none() {
                    return false;
                }
                let Ok((info, _)) = Types::new(&env, d).prop_info(p, head.clone()) else {
                    return true;
                };
                env.props.insert(name, info);
                added = true;
                false
            });
            // Preserve the two phases and dependency order on every
            // retry. Neither binding changes once both are present.
            for round in &mut logic {
                round.retain(|(d, _)| !env.logic_fns.contains_key(d.path_of(d.path)));
                let lowered = side_by_side(round, threads, |d, f| {
                    if !env.logic_types.contains_key(d.path_of(d.path)) {
                        return None;
                    }
                    let tys = Types::new(&env, d);
                    tys.logic_fn(f, &local_names(f)).ok()
                });
                let mut lowered = lowered.into_iter();
                round.retain(|(d, _)| {
                    let Some(v) = lowered.next().expect("one for each") else {
                        return true;
                    };
                    env.logic_fns.insert(d.path_of(d.path).to_string(), v);
                    added = true;
                    false
                });
            }
            logic.retain(|round| !round.is_empty());
            if !added {
                break;
            }
        }
        // What a static is and what a call's result is, for the bodies that
        // name them. Their types name logical constants, which stand for
        // their values from here on.
        for (path, d, ty, mutable, init) in statics {
            let tys = Types::new(&env, d);
            let value = if mutable {
                tys.static_mut_value(d.node, ty, path)
            } else {
                tys.static_value(init).ok()
            };
            if let Ok(ty) = tys.ty(st, d.node, ty) {
                let indices = match &ty {
                    c::Ty::Named { indices, .. } => {
                        indices.iter().map(|&i| c::tree::tree(st, i)).collect()
                    }
                    _ => vec![],
                };
                let of = Static { ty, indices, value };
                env.statics.insert(path.to_string(), of);
            }
        }
        for (d, f) in contracts {
            env.describe_result(st, d, f);
        }
        env
    }

    /// Add what the form of a run-time function's declaration tells its
    /// callers.
    fn declare(&mut self, d: &t::TypedDecl, f: &t::FnDecl) {
        let path = d.path_of(d.path);
        if f.ret_mode != t::Mode::Val {
            self.accessors.insert(path.to_string());
            if projection::element(f) {
                self.element_projections.insert(path.to_string());
            }
            if !f.ret_places.is_empty() {
                self.tuple_accessors.insert(path.to_string());
            }
        }
        if !f.gives.is_empty() || !f.logical_results.is_empty() {
            let release = f.gives.iter().filter(|g| g.at_release).count();
            self.gives.insert(
                path.to_string(),
                GiveCounts {
                    immediate: f.gives.len() - release,
                    release,
                    results: f.logical_results.len(),
                    only_results: only_logical(d, f),
                    open: 0,
                    wraps: wraps(d, f),
                },
            );
        }
    }

    /// Add what the proof parameters of a run-time function's declaration
    /// tell its callers: for generic inference and folding written arguments.
    fn describe_proofs(&mut self, d: &t::TypedDecl, f: &t::FnDecl) {
        if !takes_evidence(d, f) {
            return;
        }
        // Only callers need these patterns. Leave the signature and
        // all its holes to the declaration's own elaboration.
        let names = signature_names(f);
        let (proofs, runtime) = proof_params(d, f);
        let logical = contract_locals(d, f);
        let modeled: Vec<_> = runtime.iter().map(|p| p.local).collect();
        let tys = Types::new(self, d);
        let mut holes = vec![];
        let props = proofs
            .into_iter()
            .map(|p| {
                tys.proof_pattern(p, logic::Scope::new(&logical, &modeled, &names), &mut holes)
            })
            .collect::<R<Vec<_>>>();
        if let Ok(mut props) = props {
            // an entry fixes a logical parameter as a proof parameter does,
            // where the call writes it (`fn.contract.determined`)
            let entries = f.needs.iter().filter(|q| !tys.value_entry(q.ty));
            let entries = entries.take_while(|_| !f.generic.is_empty());
            props.extend(entries.map_while(|q| {
                let mut scope = logic::Scope::new(&logical, &modeled, &names);
                scope.holes = Some(mem::take(&mut holes));
                let prop = tys.entry_type(d.node, q.ty, &mut scope).ok();
                holes = scope.holes.take().unwrap_or_default();
                prop
            }));
            let path = d.path_of(d.path).to_string();
            self.fn_proofs
                .insert(path, (generic_names(f, &names), props));
        }
    }

    /// Add what a run-time function's declaration tells its callers of the
    /// result. This view already has every other kind of declaration, and
    /// what it says of another function does not matter.
    fn describe_result(&mut self, st: &mut Store, d: &t::TypedDecl, f: &t::FnDecl) {
        let path = d.path_of(d.path);
        if whole_result(f) {
            let b = Bindings::new(d, f);
            let whole = Types::new(self, d).result_tuple(st, f, &b.names, &b.contract);
            if let Ok(whole) = whole {
                self.result_tuples.insert(path.to_string(), whole);
            }
        }
        if dependent_result(d, f) {
            let names = local_names(f);
            let name = |x: t::LocalId| names[x.0 as usize].clone();
            let (_, runtime) = proof_params(d, f);
            let modeled: Vec<t::LocalId> = runtime.iter().map(|p| p.local).collect();
            let contract = Bindings::new(d, f).contract;
            let mut s = logic::Scope::new(&contract, &modeled, &names);
            if let Ok(ty) = Types::new(self, d).returned_ty(st, d.node, f, &mut s) {
                let result = DependentResult {
                    params: modeled.iter().map(|&x| name(x)).collect(),
                    types: f.type_params.iter().map(|q| q.name.clone()).collect(),
                    bounds: bound_traits(d, &f.type_params),
                    generic: generic_names(f, &names),
                    results: f.logical_results.iter().map(|&x| name(x)).collect(),
                    ty,
                };
                self.dependent_results.insert(path.to_string(), result);
            }
        }
    }

    /// Core's classes over the declarations as Core has them, under the
    /// type parameters `scope`. An associated type is the type a bound
    /// there fixes it to, and else is `Copy` where its trait declares it so.
    /// What an implementation gives is not looked up
    /// (`issues/classes-of-projected-types.md`).
    fn classes<R>(&self, scope: &[c::TyParam], ask: impl FnOnce(&c::kernel::Classes) -> R) -> R {
        ask(&c::kernel::Classes {
            structs: &self.adts.0,
            enums: &self.adts.1,
            traits: &self.copy_assocs,
            scope,
            norm: &|t: &c::Ty| at_binding(scope, t).clone(),
            part: &|_, types, _, t| t.subst_types(types),
        })
    }

    fn copy(&self, scope: &[c::TyParam], t: &c::Ty) -> bool {
        self.classes(scope, |c| c.copy(t))
    }

    /// The layout of the run-time type `t` (`mach.value`), that of each type
    /// parameter given by `open`; none where a part's is not known.
    fn layout(&self, t: &c::Ty, open: &dyn Fn(&str) -> Option<c::TmTree>) -> Option<c::TmTree> {
        struct Declarations<'a> {
            env: &'a Env,
            open: &'a dyn Fn(&str) -> Option<c::TmTree>,
        }
        impl<'a> c::layout::Declarations<'a> for Declarations<'a> {
            fn width(&self) -> u32 {
                self.env.pointer_width
            }
            fn scalar_align(&self) -> proverb_target::ScalarAlign {
                self.env.scalar_align
            }
            fn r#struct(&self, name: &str) -> Option<&'a c::StructDecl> {
                declared(&self.env.adts.0, name)
            }
            fn r#enum(&self, name: &str) -> Option<&'a c::EnumDecl> {
                declared(&self.env.adts.1, name)
            }
            fn normal(&mut self, t: c::Ty) -> c::Ty {
                t
            }
            fn phantom(&mut self, t: &c::Ty) -> bool {
                self.env.classes(&[], |c| c.phantom(t))
            }
            // no associated type is read here, so no evidence is either
            fn part(
                &mut self,
                _: &[c::TyParam],
                types: &[(c::Name, c::Ty)],
                _: &[c::Ev],
                t: &c::Ty,
            ) -> c::Ty {
                t.subst_types(types)
            }
            fn open(&mut self, t: &c::Ty) -> Option<c::TmTree> {
                match t {
                    c::Ty::Param { name } => (self.open)(name),
                    _ => None,
                }
            }
        }
        c::layout::layout_of(&mut Declarations { env: self, open }, t)
    }

    /// A value of the type exists only in checking.
    fn logical(&self, d: &t::TypedDecl, ty: t::TyId) -> bool {
        match d.ty(ty) {
            // A snapshot and a logical function both erase. In particular
            // an arrow field destructured from a runtime record is a term,
            // just as in the field's Core type.
            t::Ty::Nat
            | t::Ty::IntLogic
            | t::Ty::Prop
            | t::Ty::Proof(_)
            | t::Ty::Snap(_)
            | t::Ty::Arrow { .. } => true,
            t::Ty::Adt { path, .. } => {
                let path = d.path_of(*path);
                self.perms.contains(path) || self.logical_adts.contains_key(path)
            }
            // ModelOf<T> lowers to a logical field even for a runtime T.
            t::Ty::Assoc { r#trait, args, .. }
                if d.path_of(*r#trait) == MODEL && args.len() == 1 =>
            {
                true
            }
            // a parameter bound `Logical`, as `C: Charter` is, stands for a
            // logical type (`types.logical`), as for a function's parameter
            t::Ty::Param(a) => {
                let params = match &d.kind {
                    t::DeclKind::Struct(s) => &s.type_params,
                    t::DeclKind::Enum(e) => &e.type_params,
                    t::DeclKind::Fn(f) => &f.type_params,
                    _ => return false,
                };
                params.iter().any(|q| q.name == *a && q.logical)
            }
            _ => false,
        }
    }
}

/// Whether [`Env::describe_proofs`] or [`Env::describe_result`] has
/// something to add for a function.
fn described(d: &t::TypedDecl, f: &t::FnDecl) -> bool {
    whole_result(f) || dependent_result(d, f) || takes_evidence(d, f)
}

fn whole_result(f: &t::FnDecl) -> bool {
    f.ret_mode == t::Mode::Val && !f.logical_results.is_empty()
}

fn dependent_result(d: &t::TypedDecl, f: &t::FnDecl) -> bool {
    f.ret_mode == t::Mode::Val && (result_has_proof(d, f.ret) || has_any_index(d, f.ret))
}

/// The names of a function's generic logical parameters.
fn generic_names(f: &t::FnDecl, names: &[String]) -> Vec<String> {
    let names = f.generic.iter().map(|(x, _)| names[x.0 as usize].clone());
    names.collect()
}

fn takes_evidence(d: &t::TypedDecl, f: &t::FnDecl) -> bool {
    f.params.iter().any(|p| t::is_evidence(&d.tys, p.ty))
        || !f.generic.is_empty() && f.needs.iter().any(|q| !entries::value_entry(d, q.ty))
}

/// The static that holds a text a function writes out.
fn text_place(name: &str, value: &str) -> c::StaticDecl {
    c::StaticDecl {
        name: name.to_owned(),
        ty: c::Ty::Str,
        mutable: false,
        init: c::Datum::str(value),
    }
}

impl deciding::Declarations for Env {
    fn constructors(&self, name: &str, by: Eliminator) -> Option<decision::Constructors> {
        if name == "Bool" {
            return Some(decision::Constructors::bool());
        }
        let adt = opening::adt(self, name)?;
        let own = |ty: &c::TmTree| match opening::spine(ty) {
            _ if !by.hypotheses() => Some(false),
            Some((head, _, _)) if head == name => Some(true),
            // a type inside another type of its own fields has more than one
            // motive
            _ if !by.defined() && ty.constants().contains(name) => None,
            _ => Some(false),
        };
        Some(decision::Constructors {
            params: adt.params.len(),
            fields: adt
                .ctors
                .iter()
                .map(|(_, fields)| fields.iter().map(|(_, ty)| own(ty)).collect())
                .collect::<Option<_>>()?,
        })
    }

    fn decidable(&self, name: &str) -> bool {
        self.decidable.contains(name)
    }

    fn decided_by(&self, name: &str) -> Option<&str> {
        self.decided_by.get(name).map(String::as_str)
    }

    fn logic_fn(&self, name: &str) -> bool {
        self.logic_decls.contains(name)
    }
}

impl<'a> DeclarationIndex<'a> {
    fn logic_fn(&self, path: &str) -> Option<(&'a t::TypedDecl, &'a t::FnDecl)> {
        Some(self.functions[*self.logic.get(path)?])
    }

    /// The logic fns in rounds, each after those it names, but for a cycle's:
    /// it is in the first round after theirs. The order within a round
    /// depends on the names alone.
    fn dependency_rounds(&self) -> Vec<Vec<(&'a t::TypedDecl, &'a t::FnDecl)>> {
        let index = &self.logic;
        let mut seen = vec![false; self.functions.len()];
        // the round of each fn all of whose uses have been visited
        let mut round = vec![None; self.functions.len()];
        let mut out = vec![];
        let mut stack = Vec::new();
        for &root in index.values() {
            if seen[root] {
                continue;
            }
            seen[root] = true;
            // (decl, next path of its table to visit, its round so far)
            stack.push((root, 0usize, 0usize));
            while let Some((i, next, at)) = stack.last_mut() {
                let (d, f) = self.functions[*i];
                let Some(p) = d.paths.get(*next) else {
                    if out.len() <= *at {
                        out.resize_with(*at + 1, Vec::new);
                    }
                    out[*at].push((d, f));
                    round[*i] = Some(*at);
                    stack.pop();
                    continue;
                };
                let Some(&j) = index.get(&**p) else {
                    *next += 1;
                    continue;
                };
                if !seen[j] {
                    // come back to this path once its round is known
                    seen[j] = true;
                    stack.push((j, 0, 0));
                    continue;
                }
                // none yet where the use closes a cycle
                *at = (*at).max(round[j].map_or(0, |r| r + 1));
                *next += 1;
            }
        }
        out
    }
}

/// `work` for each logic fn of a round, on up to `threads` workers, in order.
fn side_by_side<'a, T: Send>(
    round: &[(&'a t::TypedDecl, &'a t::FnDecl)],
    threads: usize,
    work: impl Fn(&'a t::TypedDecl, &'a t::FnDecl) -> Option<T> + Sync,
) -> Vec<Option<T>> {
    // Starting a worker takes about 0.05 ms, and lowering one of the few in
    // a small round, which build on many others, often a millisecond or more.
    proverb_work::map_items(round.len(), threads, |i| work(round[i].0, round[i].1))
}

/// A logic fn's definition in Core terms: its type, its value, and the
/// holes its value leaves to the search (`elab.hole`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LogicDef {
    pub ty: SharedTm,
    pub value: SharedTm,
    pub holes: Vec<holes::Hole>,
    /// The proofs that its signature leaves to the search, definitions that
    /// `ty` and `value` name.
    pub signature: Vec<(String, LogicDef)>,
    #[serde(skip)]
    proof_sites: ProofSites,
    #[serde(skip)]
    adapter: Option<Box<(c::TmTree, c::TmTree)>>,
    /// A generated member of a `DecidableEq` implementation, whose value is
    /// written here and not in its body (`gen.derive.decidable-eq`).
    #[serde(skip)]
    derived: Option<Box<derived::Derived>>,
    /// For a fn that returns a `Prop`, `value` with the marks that a decider
    /// reads ([`deciding`]), where it needs them: in one marked
    /// `#[decidable]`, whose decider is written from it, and where the body
    /// has an equation that an implementation decides.
    marked: Option<Box<c::TmTree>>,
    /// A fn with a measure: `value` is its functional, `f.body`
    /// (`logic.fn.total`).
    pub fuel: Option<fuel::Fuel>,
    /// Declared with its body elided: a language item, `value` the
    /// prelude definition it names (`logic_lang_item`), or, `opaque`, a
    /// fn still to be written (`mod.std.pending`). Nothing to open.
    pub elided: bool,
    pub opaque: bool,
    /// A logical constant (`const.logical`): its calls are its value,
    /// which logical code sees through as a constant's (`const.use`).
    #[serde(default)]
    pub constant: bool,
    /// The names of its parameters, including generic binders and proof
    /// arguments.
    parameters: Vec<String>,
    /// For structural recursion the one-step equation refolds the
    /// recursive calls. Its evidence needs the equality of functions.
    recursive: bool,
    level: u32,
}

impl LogicDef {
    /// `d`, this fn's definition, closed, with its equation (`logic.unfold`).
    fn with_equation(
        &self,
        env: &Env,
        d: &proverb_core::proof_kernel::Definition,
    ) -> Result<Vec<proverb_core::proof_kernel::Definition>, String> {
        let level = if d.level_params == 0 || self.level == 0 {
            self.level.into()
        } else {
            env.level_of(&self.ty)
        };
        let (result, arity) = if self.recursive {
            (level.clone(), 0)
        } else if self.level == 0 {
            (0.into(), self.parameters.len())
        } else {
            let mut result: &c::TmTree = &self.ty;
            for _ in 0..self.parameters.len() {
                let c::TmTree::Pi { body, .. } = result else {
                    break;
                };
                result = body;
            }
            let result_level = if d.level_params == 0 {
                env.level_of(result)
            } else {
                // The result has been closed over the parameters. Recover
                // its free type variables before asking for their levels.
                let args: Vec<_> = self
                    .parameters
                    .iter()
                    .map(|x| c::TmTree::Var { x: x.clone() })
                    .collect();
                let result = holes::instantiate_all(result, &args.iter().collect::<Vec<_>>());
                let vars = env
                    .function_slots(&d.name)
                    .iter()
                    .enumerate()
                    .map(|(i, &j)| {
                        (
                            self.parameters[j].clone(),
                            proverb_core::proof_kernel::Level::param(i as u32),
                        )
                    })
                    .collect::<Vec<_>>();
                env.level_under(&result, &vars)
            };
            (result_level, self.parameters.len())
        };
        proverb_core::proof_kernel::unfold::definition(d, level, result, arity)
    }
}

/// A form of the source this stage does not elaborate yet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported {
    pub node: t::NodeId,
    /// The construct, in the words of the language reference, or for a
    /// compiler bug the rule that did not hold.
    pub construct: std::borrow::Cow<'static, str>,
    /// A source error the driver can report at this node.
    pub diagnostic: Option<SourceError>,
    /// Not a form left for later but a compiler bug: an invariant
    /// elaboration relies on did not hold (P0907).
    pub internal: bool,
    /// The file of `node`, once the declaration it belongs to is known.
    pub file: Option<u32>,
}

impl Unsupported {
    /// Locate `node` in the file of the declaration being elaborated.
    pub(crate) fn in_file(mut self, file: u32) -> Self {
        self.file.get_or_insert(file);
        self
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceError {
    pub file: u32,
    pub code: u16,
    pub message: SourceMessage,
    pub help: String,
}

/// Attach source text at reporting time. The proof procedure only sees a
/// typed proposition and its node, including during incremental builds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SourceMessage {
    Unsupported(Box<str>),
    Plain(&'static str),
    Text(Box<str>),
    /// What a strategy was left with, or why it stopped.
    Unfound(Box<Unfound>),
    ArithmeticBound(Box<str>),
    /// No local of this type, written as the source would, is in scope
    /// for a call's entry (`fn.contract.find`), which borrows it so.
    MissingEntry(t::Mode, Box<str>),
    /// The local of this type that would serve a call's entry already serves
    /// another one (`fn.contract.find.choice`).
    TakenEntry(Box<str>),
    /// What a call takes from a `Merged`, a permission of this type among it,
    /// is in no one of its sides (`perm.merged`).
    SidesApart(Box<str>),
    /// A binding lent by `&mut` to an entry that is not declared `mut`
    /// (M1-137).
    NotMut(Box<str>),
    /// The callee's logical parameter a call leaves open, which an entry of
    /// its `needs` names (`fn.contract.determined`).
    Undetermined(Box<str>),
    /// A `using` block is left without the permission its scope takes back
    /// (`ops.using.deed`): the call that used up the block's own, if known.
    NoHeldAtExit(Option<t::NodeId>),
}

/// The arithmetic proposition shown for both source-level and Core
/// proof mismatches. A missing width denotes the target's symbolic width.
pub fn arithmetic_requirement(op: c::ArithOp, signed: bool, width: Option<u32>) -> Option<String> {
    use proverb_core::chapter13::ArithOp::*;
    let bits = if let Some(width) = width {
        width.to_string()
    } else {
        "usize::BITS".to_owned()
    };
    let bound = if signed {
        format!("pow2({bits} - 1)")
    } else {
        format!("pow2({bits})")
    };
    Some(match op {
        Div | Rem if signed => format!("b != 0 && !(a == -{bound} && b == -1)"),
        Div | Rem => "b != 0".into(),
        Sub if !signed => "b <= a".into(),
        Add | Sub | Mul | Shl => {
            let expr = match op {
                Add => "a + b",
                Sub => "a - b",
                Mul => "a * b",
                _ => "a * pow2(b)",
            };
            if signed {
                format!("-{bound} <= {expr} && {expr} < {bound}")
            } else {
                format!("{expr} < {bound}")
            }
        }
        Shr | And | Or | Xor => return None,
    })
}

impl SourceMessage {
    pub fn render(&self) -> String {
        match self {
            Self::Unsupported(what) => format!("the compiler does not support {what} yet"),
            Self::ArithmeticBound(goal) => format!("this term does not prove `{goal}`"),
            Self::Plain(text) => (*text).to_owned(),
            Self::Text(text) => text.to_string(),
            Self::Unfound(e) => e.message.clone(),
            Self::NotMut(name) => {
                format!("`{name}` is not declared `mut`, so it cannot be lent by `&mut`")
            }
            Self::Undetermined(key) => {
                format!("the call does not determine `{key}`, which an entry of its `needs` names")
            }
            Self::NoHeldAtExit(_) => {
                "the `using` block is left here without the permission its scope takes back".into()
            }
            Self::TakenEntry(ty) => format!("this call needs two permissions of type `{ty}`"),
            Self::SidesApart(ty) => format!(
                "this call needs `{ty}` with other permissions, and no one side of the `Merged` has them all"
            ),
            Self::MissingEntry(_, ty) => {
                format!("no local of type `{ty}` is in scope for this call")
            }
        }
    }
}

impl From<Unproved> for SourceError {
    fn from(value: Unproved) -> Self {
        Self {
            file: value.file,
            code: 312,
            message: match &value.below {
                Some(f) => SourceMessage::Text(
                    format!(
                        "cannot prove that `{}`'s measure here is less than `{f}`'s",
                        value.callee
                    )
                    .into(),
                ),
                None => SourceMessage::Plain(Unproved::MESSAGE),
            },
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
    /// The fn whose measure that of `callee` is to be below, where that is
    /// what it proves.
    pub below: Option<String>,
    /// What the search says of its failure, if anything.
    pub why: Option<String>,
}

impl Unproved {
    pub const MESSAGE: &'static str = "no fact in scope proves what this needs";

    /// How the user can give the proof themselves.
    pub fn help(&self) -> String {
        if let Some(why) = &self.why {
            let (first, rest) = why.split_at(why.chars().next().map_or(0, char::len_utf8));
            return format!("{}{rest}.", first.to_uppercase());
        }
        if let Some(f) = &self.below {
            return format!(
                "`{f}` and `{}` call each other, so each call goes to a smaller measure. Call it at a smaller value, or give one of them a larger measure, such as `2 * n + 1` for `2 * n`.",
                self.callee
            );
        }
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
            Some(d) => f.write_str(&d.message.render()),
            None if self.internal => write!(f, "{}", self.construct),
            None => write!(f, "the compiler does not support {} yet", self.construct),
        }
    }
}

type R<T> = Result<T, Unsupported>;

/// Whether the proof `e` is read against the proposition it is to prove: a
/// function, one built with a constructor, or a `match`.
fn reads_goal(e: &t::Expr) -> bool {
    matches!(
        e.kind,
        t::ExprKind::Lambda { .. } | t::ExprKind::PropBuild { .. } | t::ExprKind::Match { .. }
    )
}

/// `e` is an `if`, or a block whose result is one.
fn ends_in_if(e: &t::Expr) -> bool {
    match &e.kind {
        t::ExprKind::If { .. } => true,
        t::ExprKind::Block(b) => b.tail.as_deref().is_some_and(ends_in_if),
        _ => false,
    }
}

fn unsupported<T>(node: t::NodeId, construct: &'static str) -> R<T> {
    Err(Unsupported {
        node,
        construct: construct.into(),
        diagnostic: None,
        internal: false,
        file: None,
    })
}

/// A compiler bug (P0907): `invariant`, which elaboration relies on, did
/// not hold here.
fn bug<T>(node: t::NodeId, invariant: &'static str) -> R<T> {
    Err(Unsupported {
        node,
        construct: invariant.into(),
        diagnostic: None,
        internal: true,
        file: None,
    })
}

/// One elaborated declaration.
#[derive(Debug, Clone, PartialEq)]
pub enum Elaborated {
    Fn(Box<ElabFn>),
    Static(c::StaticDecl),
    Struct(c::StructDecl),
    Enum(c::EnumDecl),
    /// A trait, its members' signatures still to be filled from their
    /// declarations (`core.syntax.decls`).
    /// With its interface come the definitions of the decider it declares
    /// (`gen.std.decidable-eq`).
    Trait(
        c::TraitDecl,
        Option<Box<proverb_core::proof_kernel::Inductive>>,
        Vec<proverb_core::proof_kernel::Definition>,
    ),
    /// An implementation of a trait.
    Impl(c::Impl),
    /// A logical definition with its checked equation when requested, and
    /// what of it leaves proofs to the search: definitions once they are
    /// found, after the definitions they use.
    Definitions(Vec<proverb_core::proof_kernel::Definition>, Vec<Pending>),
    /// A logical struct or enum: an inductive type of the kernel
    /// (`core.decl.inductive`).
    Inductive(proverb_core::proof_kernel::Inductive),
    /// A declared proposition (`core.decl.prop`).
    Prop(Box<props::PendingProp>),
    /// A std declaration bound to the prelude's by language item, as
    /// written, for Core to check (`core.check.bound`): each prelude
    /// declaration's name with std's (a trait's comes with its interface).
    Bound(Vec<(String, c::BoundDecl)>),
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
                if let Some(pair) = &mut f.adapter {
                    pair.sig.ids(m);
                    pair.body.ids(m);
                }
                if let Some(b) = &mut f.body {
                    b.ids(m);
                }
                (f.prims.values_mut()).for_each(|sig| Arc::make_mut(sig).ids(m));
            }
            Elaborated::Static(s) => s.ids(m),
            Elaborated::Struct(s) => s.ids(m),
            Elaborated::Enum(e) => e.ids(m),
            Elaborated::Trait(t, ..) => t.ids(m),
            Elaborated::Impl(i) => i.ids(m),
            Elaborated::Bound(bs) => {
                for (_, b) in bs {
                    match b {
                        c::BoundDecl::Trait { d } => d.ids(m),
                        c::BoundDecl::Inductive { .. } => {}
                    }
                }
            }
            Elaborated::Definitions(..)
            | Elaborated::Inductive(_)
            | Elaborated::Prop(_)
            | Elaborated::Nothing => {}
        }
    }
}

/// A logic fn's definition with holes, of the file `file`.
#[derive(Debug, Clone, PartialEq)]
pub struct Pending {
    pub name: String,
    pub file: u32,
    /// The declaration, where an error with no hole of its own is shown.
    pub node: t::NodeId,
    pub def: LogicDef,
}

impl Pending {
    /// The fns that are defined together with this one, itself among them:
    /// none where it calls no other that calls it (`logic.fn.total.group`).
    fn cycle(&self) -> &[fuel::Shape] {
        match &self.def.fuel {
            Some(fuel) if fuel.group.len() > 1 => &fuel.group,
            _ => &[],
        }
    }
}

/// The decider of a logic fn marked `#[decidable]` (`logic.decide.fn`),
/// written once the definitions it uses are admitted.
struct PendingDecider {
    name: String,
    /// The fn, and its declaration.
    of: String,
    file: u32,
    node: t::NodeId,
    /// The proof that states it, where the attribute names one, and how many
    /// parameters it has apart from its types and their evidence.
    by: Option<(String, t::NodeId, usize)>,
}

impl PendingDecider {
    fn of(d: &t::TypedDecl, f: &t::FnDecl) -> Option<PendingDecider> {
        let of = d.path_of(d.path).to_string();
        Some(PendingDecider {
            name: deciding::decider_name(&of),
            of,
            file: d.file,
            node: d.node,
            by: match f.decidable.as_ref()? {
                t::Decidable::Body => None,
                t::Decidable::By { proof, node } => Some((
                    d.path_of(*proof).to_string(),
                    *node,
                    f.generic.len() + f.params.len(),
                )),
            },
        })
    }

    /// The definitions it is written with.
    fn uses(&self, env: &Env) -> BTreeSet<String> {
        let mut uses = BTreeSet::from([self.of.clone()]);
        let by = self.by.as_ref().map(|(p, ..)| p);
        let Some(def) = env.logic_fns.get(by.unwrap_or(&self.of)) else {
            return uses;
        };
        let read = match by {
            Some(p) => {
                uses.insert(p.clone());
                &def.ty
            }
            None => def.marked.as_deref().unwrap_or(&def.value),
        };
        for name in read.constants() {
            // a call is decided by the decider of its fn
            if by.is_none() && env.decidable.contains(name) {
                uses.insert(deciding::decider_name(name));
            }
            uses.insert(name.to_string());
        }
        uses
    }

    /// Its definitions, with `value` the fn's own as filled.
    fn write(&self, env: &Env, value: Option<&c::TmTree>) -> R<declared::Decides> {
        let missing = |what: &'static str| Unsupported {
            node: self.node,
            construct: what.into(),
            diagnostic: None,
            internal: false,
            file: Some(self.file),
        };
        let error = |node: t::NodeId, error: SourceError| Unsupported {
            node,
            construct: "a decider".into(),
            diagnostic: Some(error),
            internal: false,
            file: Some(self.file),
        };
        let def = env.logic_fns.get(&self.of);
        let def = def.ok_or_else(|| missing("the decider of this logic fn"))?;
        if let Some((p, node, own)) = &self.by {
            let proof = env.logic_fns.get(p);
            let proof = proof.ok_or_else(|| missing("a decider by this proof"))?;
            let made = declared::stated(env, &self.of, def.opaque, p, &proof.ty, *own);
            return made.ok_or_else(|| {
                let short = |path: &str| path.rsplit("::").next().unwrap_or(path).to_string();
                let first = proof.parameters.len().saturating_sub(*own);
                let xs = proof.parameters[first..].join(", ");
                let (p, f) = (short(p), short(&self.of));
                error(
                    *node,
                    SourceError {
                        file: self.file,
                        code: 200,
                        message: SourceMessage::Text(
                            format!("`{p}` does not state `d({xs}) === true <==> {f}({xs})`").into(),
                        ),
                        help: format!(
                            "The proof of a decider is a logic fn whose result is that proposition, for a logic fn `d` that returns a `bool` and the parameters of `{f}` in order."
                        ),
                    },
                )
            });
        }
        let f = declared::Opened {
            name: &self.of,
            closed: def.opaque,
            whole: def.recursive.then_some(def.level),
        };
        let value = value.ok_or_else(|| missing("the decider of this logic fn"))?;
        declared::of_body(env, &f, &def.ty, value, def.fuel.as_ref())
            .map_err(|e| error(e.node.unwrap_or(self.node), e.why.error(self.file)))?
            .ok_or_else(|| missing("the decider of a logic fn with this body"))
    }
}

/// An elaborated function: its Core signature and body, and where each
/// statement of the body comes from.
#[derive(Debug, Clone, PartialEq)]
pub struct ElabFn {
    adapter: Option<Box<restate::Adapter>>,
    pub name: String,
    pub sig: c::FnSig,
    /// With the function's name, as a program has it.
    pub body: Option<c::SharedBody>,
    pub origins: Arc<Origins>,
    /// The primitive operations the body calls, by name, with their
    /// signatures (`core.check.prim`).
    pub prims: BTreeMap<String, Arc<c::FnSig>>,
    /// The functions the body takes the address of at a pointer type with
    /// proofs, each called through a function made for it.
    pointers: BTreeMap<String, pointers::Wanted>,
    /// Keep text places with their body so replay restores their initializers.
    pub strings: BTreeMap<String, String>,
    /// The proofs its contract leaves to the search (`elab.hole`), found
    /// once the logic fns it may unfold are admitted.
    pub sig_holes: Vec<holes::Hole>,
    /// The `needs` entries and named proofs no source names (RFC 0050 U2).
    pub unwritten: Vec<Unwritten>,
}

/// A `needs` entry or a named proof that no source names: its name in the
/// core program and its declaring token. It is unused unless a proof that
/// the search finds names it, which the checked body shows.
#[derive(Debug, Clone, PartialEq, Eq)]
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

/// The implementation a call of a trait member selects, at its arguments.
#[derive(Clone)]
struct Selected {
    path: String,
    types: Vec<c::Ty>,
    indices: Vec<c::Tm>,
}

/// What is left of a program's logic once each declaration is elaborated.
struct Open<'a> {
    /// The program's own logic definitions that leave none.
    ready: &'a Definitions,
    /// Logic definitions that leave proofs to the search.
    pending: &'a [Pending],
    /// What each of these uses ([`definition_uses`]).
    uses: Vec<BTreeSet<&'a str>>,
    /// The deciders of logic fns.
    deciders: Vec<PendingDecider>,
    /// Declared propositions, whose conditions may.
    propositions: Vec<props::PendingProp>,
    /// The types whose sizes are to be defined.
    sizes: Vec<sizes::Sized>,
}

/// Gives the program its functions, and says which of their contracts leave
/// proofs to the search.
type Functions<'a> = &'a mut dyn FnMut(&mut Store, &mut c::Program) -> R<Vec<PendingSig>>;

/// Local slot in the program being assembled. Proofs are filled before
/// primitive signatures are prepended. The slot never enters a cache.
struct PendingSig {
    slot: usize,
    file: u32,
    holes: Vec<holes::Hole>,
}

/// The part of a function's elaboration that depends only on its owned
/// typed tree. No term IDs or cross-declaration information enter it.
struct Bindings {
    names: Vec<String>,
    contract: Vec<t::LocalId>,
    unwritten: Vec<Unwritten>,
}

impl Bindings {
    fn new(d: &t::TypedDecl, f: &t::FnDecl) -> Self {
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

        let contract = if f.attrs.erased {
            Vec::new()
        } else {
            contract_locals(d, f)
        };
        Self {
            names,
            contract,
            unwritten,
        }
    }
}

/// Elaborate one declaration.
pub fn elaborate(st: &mut Store, env: &Env, d: &t::TypedDecl) -> R<Elaborated> {
    elaborate_with_reads(st, env, d, None, None)
}

fn elaborate_with_reads(
    st: &mut Store,
    env: &Env,
    d: &t::TypedDecl,
    reads: Option<&live::Reads>,
    prepared: Option<Bindings>,
) -> R<Elaborated> {
    let arguments = logic::ArgumentTerms::default();
    let tys = Types {
        reads,
        arguments: Some(&arguments),
        ..Types::new(env, d)
    };
    env.sees_declared(d)?;
    type_levels::check(&env.type_levels, d)?;
    tys.stored_declared()?;
    let name = d.path_of(d.path).to_string();
    // logic takes the witness of a bound on a parameter's model as a proof
    // parameter; nothing that runs does yet
    let refused = match &d.kind {
        t::DeclKind::Fn(f) => !f.wheres.is_empty(),
        t::DeclKind::LogicFn(f) => f.wheres.iter().any(|w| model_param(d, w.ty).is_none()),
        t::DeclKind::Impl(i) => {
            let runs = i
                .members
                .iter()
                .any(|(_, f)| !env.logic_decls.contains(d.path_of(*f)));
            i.wheres
                .iter()
                .any(|w| runs || model_param(d, w.ty).is_none())
        }
        _ => false,
    };
    if refused {
        return unsupported(d.node, "a `where` bound on a type that is not a parameter");
    }
    match &d.kind {
        // the prelude binds types and traits only; its rules over them are
        // std's own trusted fns (RFC 0080)
        t::DeclKind::Fn(_) if env.bound.contains_key(&name) => {
            unsupported(d.node, "a function bound to a prelude rule")
        }
        t::DeclKind::Fn(f) => {
            let Bindings {
                names,
                contract,
                unwritten,
            } = prepared.unwrap_or_else(|| Bindings::new(d, f));
            let mut opened = restate::Sites::new();
            let (mut sig, sig_holes) = tys.sig(st, f, &names, &contract, &mut opened)?;
            if let Some(calls) = env.runtime_calls.get(&name) {
                restate::instantiate(&tys, f, &names, st, &sig, calls, &mut opened)?;
            }
            let adapter = if env.restated.contains(&name) {
                Some(Box::new(restate::runtime(
                    st, env, d.node, f, &name, &sig, &opened,
                )?))
            } else {
                None
            };
            // `fn drop(self: &mut T)` of a `Drop` implementation, checked as
            // taking `self` by value (`core.check.drop-def`).
            sig.drop_def = env.drop_fns.contains(&name);
            let mut strings = BTreeMap::new();
            let mut pointers = BTreeMap::new();
            let (body, origins, prims) = match &f.body {
                Some(b) => {
                    let mut body = Body::new(st, tys, f, names, contract, &sig)?;
                    let (s, chain) = body.run(b)?;
                    strings = body.strings;
                    pointers = body.pointers;
                    let prims = body.prims;
                    (
                        Some(s),
                        Origins {
                            chain,
                            bounds: body.bounds,
                            ranges: body.ranges,
                            moved_reads: body.moved_reads,
                            strategies: body.strategies,
                            guarantees: body.guarantees,
                        },
                        prims,
                    )
                }
                // A primitive whose `gives` states its result: a body that
                // calls the primitive, whose `gives` the search proves from
                // what the operation computes (`core.check.prim`), so it
                // is not taken on trust. A memory operation's contract is its
                // declaration's, unless the kernel computes its result.
                None if !sig.gives.is_empty()
                    && match sig.intrinsic {
                        Some(c::Intrinsic::Mem { op }) => {
                            matches!(op, c::MemOp::SizeOf | c::MemOp::AlignOf)
                        }
                        // so is an atomic step's (`mach.atomic.step`)
                        Some(c::Intrinsic::Atomic { .. }) => false,
                        i => i.is_some(),
                    } =>
                {
                    let scope = sig.type_params.clone();
                    let copy = |t: &c::Ty| tys.env.copy(&scope, t);
                    let (body, prims) = intrinsic_body(st, d.node, f, &mut sig, &copy)?;
                    (Some(body), Origins::default(), prims)
                }
                None => (None, Origins::default(), BTreeMap::new()),
            };
            Ok(Elaborated::Fn(Box::new(ElabFn {
                adapter,
                sig,
                body: body.map(|body| c::SharedBody::new(name.clone(), &body)),
                name,
                origins: Arc::new(origins),
                prims,
                pointers,
                strings,
                sig_holes,
                unwritten,
            })))
        }
        // A trait's logical member is a field of its interface.
        t::DeclKind::LogicFn(f) if env.members.contains_key(&name) && f.body.is_none() => {
            // A trait without an interface: its member says why, if it is
            // the one that does not lower.
            let m = &env.members[&name];
            if !env.interfaces.contains_key(&m.r#trait) {
                tys.member_type(f, &m.r#trait)?;
            }
            Ok(Elaborated::Nothing)
        }
        t::DeclKind::LogicFn(f) => {
            let mut def = match tys.definition(&name) {
                Some(v) => v.clone(),
                None => tys.logic_fn(f, &local_names(f))?,
            };
            let later = |(name, def)| Pending {
                name,
                file: d.file,
                node: d.node,
                def,
            };
            let signature = mem::take(&mut def.signature);
            let mut pending: Vec<_> = signature.into_iter().map(later).collect();
            // a decider written from the body reads it with its proofs found
            let decided = f.decidable == Some(t::Decidable::Body);
            if !def.holes.is_empty() || def.fuel.is_some() || decided {
                pending.push(later((name, def)));
                return Ok(Elaborated::Definitions(vec![], pending));
            }
            let (opaque, derived) = (def.opaque, &def.derived);
            let lower = |st: &mut Store, t: &SharedTm| {
                t.lowered(st, env.type_decls()).or_else(|_| {
                    unsupported(d.node, "a logic fn the proof checker does not represent")
                })
            };
            let value = lower(st, &def.value)?;
            let definition = proverb_core::proof_kernel::Definition {
                level_params: env.function_slots(&name).len() as u32,
                r#type: lower(st, &def.ty)?,
                name,
                value,
                opaque_body: opaque,
            };
            if let Some(derived) = derived {
                let lower = |t: &c::TmTree| {
                    c::tree::lower_closed(t).or_else(|_| {
                        unsupported(d.node, "a logic fn the proof checker does not represent")
                    })
                };
                let mut out = vec![];
                for (name, ty, value) in &derived.parts {
                    out.push(proverb_core::proof_kernel::Definition {
                        level_params: 0,
                        name: name.clone(),
                        r#type: lower(ty)?,
                        value: lower(value)?,
                        opaque_body: false,
                    });
                }
                out.push(definition);
                return Ok(Elaborated::Definitions(out, pending));
            }
            if opaque && env.source_logic.get(&definition.name) == Some(&true) {
                let ds = def
                    .with_equation(env, &definition)
                    .or_else(|_| unsupported(d.node, "the equation of this logic fn"))?;
                return Ok(Elaborated::Definitions(ds, pending));
            }
            Ok(Elaborated::Definitions(vec![definition], pending))
        }
        t::DeclKind::Static { ty, mutable, init } => Ok(Elaborated::Static(c::StaticDecl {
            name,
            ty: tys.ty(st, d.node, *ty)?,
            mutable: *mutable,
            init: tys.datum(st, init)?,
        })),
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
            let d = tys.inductive_over(st, &core, &adt.typed_params(), ctors?)?;
            Ok(Elaborated::Bound(vec![(
                core,
                c::BoundDecl::Inductive { d },
            )]))
        }
        t::DeclKind::Struct(s) if s.logical => {
            if !s.indices.is_empty() {
                return unsupported(d.node, "a logical struct with indices");
            }
            Ok(Elaborated::Inductive(tys.inductive(st, &name)?))
        }
        t::DeclKind::Enum(e) if e.logical => Ok(Elaborated::Inductive(tys.inductive(st, &name)?)),
        t::DeclKind::Struct(s) => {
            // an index keys the struct's type, outside its fields' values:
            // an opaque key (`types.logical.opaque`) or a logical parameter
            // of any logical type (`types.param.index`)
            // Indices and logical siblings denote their terms directly.
            // Runtime siblings stand for snapshots in the declaration
            // scope (core.check.unpack), including in permission indices.
            let names: Vec<String> = s.locals.iter().map(|l| l.name.clone()).collect();
            let (logical, modeled): (Vec<_>, Vec<_>) = (0..s.locals.len())
                .map(|i| t::LocalId(i as u32))
                .partition(|id| {
                    let i = id.0 as usize;
                    i < s.indices.len() || env.logical(d, s.locals[i].ty)
                });
            let type_params = tys.ty_params(st, d.node, &s.type_params)?;
            let vars = env
                .runtime_level_names(&type_params)
                .into_iter()
                .enumerate()
                .map(|(i, x)| (x, proverb_core::proof_kernel::Level::param(i as u32)))
                .collect::<Vec<_>>();
            let mut fields = s
                .fields
                .iter()
                .map(|f| {
                    // a value of a parameter bound `Logical` is a logical
                    // value: its own model (`types.logical`)
                    if matches!(tys.d.ty(f.ty), t::Ty::Param(_)) && env.logical(d, f.ty) {
                        let a = tys.logical_type(d.node, f.ty)?;
                        let form = tys.part_form(st, d.node, f.ty)?;
                        return Ok((f.name.clone(), logical_ty(st, &a, form)));
                    }
                    if !matches!(tys.d.ty(f.ty), t::Ty::Proof(_)) {
                        let mut field = tys.ty(st, d.node, f.ty)?;
                        if !vars.is_empty()
                            && let c::Ty::Logical {
                                ty: c::LogicalTy::Ty { r#type },
                                ..
                            } = &mut field
                        {
                            let mut term = c::tree::tree(st, *r#type);
                            env.field_levels(&mut term, &vars);
                            *r#type = c::tree::id(st, &term);
                        }
                        return Ok((f.name.clone(), field));
                    }
                    let mut scope = logic::Scope::new(&logical, &modeled, &names);
                    let mut entry = tys.entry_type(d.node, f.ty, &mut scope)?;
                    if !vars.is_empty() {
                        env.field_levels(&mut entry, &vars);
                    }
                    let entry = logic::entry_core(st, &entry);
                    Ok((f.name.clone(), c::Ty::logical(entry)))
                })
                .collect::<R<Vec<_>>>()?;
            if s.foreign_object {
                fields.push((
                    c::FOREIGN_REST.to_string(),
                    c::Ty::logical(c::LogicalTy::Ty {
                        r#type: c::terms::mk::c(st, "Nat", &[]),
                    }),
                ));
            }
            let model = (env.models.get(&name)).map(|m| c::tree::id(st, &m.whole(env)));
            let own = match env.own_models.get(&name) {
                Some(OwnModel {
                    ty,
                    r#fn,
                    form: Some(form),
                }) => Some(c::OwnModel {
                    ty: c::tree::id(st, ty),
                    r#fn: r#fn.clone(),
                    bounds: tys.bound_vars(r#fn),
                    form: form.clone(),
                }),
                Some(_) => return unsupported(d.node, "the model type of this struct"),
                None => None,
            };
            let s = c::StructDecl {
                c_abi: s.c_abi,
                merged: s.merged,
                model,
                own,
                name,
                type_params,
                indices: (s.indices.iter())
                    .map(|x| {
                        let mut ty = tys.logical_type(d.node, x.ty)?;
                        env.field_levels(&mut ty, &vars);
                        let r#type = c::tree::id(st, &ty);
                        Ok((x.name.clone(), c::LogicalTy::Ty { r#type }))
                    })
                    .collect::<R<_>>()?,
                foreign: s.foreign_object,
                proof_indices: (s.indices.iter())
                    .filter(|x| matches!(tys.d.ty(x.ty), t::Ty::Proof(_)))
                    .map(|x| x.name.clone())
                    .collect(),
                plain: !s.linear && (!s.drops || s.derived_drop) && !s.foreign_object,
                linear: s.linear,
                copy: s.copy,
                fields,
                proofs: s
                    .fields
                    .iter()
                    .filter(|f| matches!(tys.d.ty(f.ty), t::Ty::Proof(_)))
                    .map(|f| f.name.clone())
                    .collect(),
                drop: s.drop.map(|f| d.path_of(f).to_string()),
                derived_drop: s.derived_drop,
                phantom: s.phantom,
                // no module builds one or opens it
                sealed: s.sealed.clone().filter(|_| !s.foreign_object),
                align: s.align.as_ref().map(logic::core_len),
                order: d.lang.as_deref().and_then(atomic_order),
            };
            Ok(Elaborated::Struct(s))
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
            let model = (env.models.get(&name)).map(|m| c::tree::id(st, &m.whole(env)));
            Ok(Elaborated::Enum(c::EnumDecl {
                model,
                name,
                type_params: tys.ty_params(st, d.node, &e.type_params)?,
                variants,
                tag: e.tag.map(|i| tys.int_ty(i)),
                plain: !e.linear && (!e.drops || e.derived_drop),
                linear: e.linear,
                copy: e.copy,
                drop: e.drop.map(|f| d.path_of(f).to_string()),
                derived_drop: e.derived_drop,
                union: e.union,
                phantom: e.phantom,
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
                .map(|b| tys.bound_on(st, d.node, b, "Self", true))
                .collect::<R<Vec<_>>>()?;
            if let Some(why) = env.refused_supers.get(&name) {
                return Err(Unsupported {
                    node: d.node,
                    construct: why.clone().into(),
                    diagnostic: None,
                    internal: false,
                    file: None,
                });
            }
            let iface = env.interfaces.get(&name);
            let inductive = match iface {
                Some(i) => {
                    let fields = i.members.clone();
                    Some(tys.inductive_over(
                        st,
                        &i.name,
                        &i.param_domains(),
                        vec![("mk".into(), fields)],
                    )?)
                }
                None => None,
            };
            let assocs = iface.map_or(&tr.assocs, |i| &i.assocs);
            let (interface, slots) = match iface {
                Some(i) => (i.family(env), env.adt_slots(&i.name)),
                None => trivial_interface(&tys, d, tr)?,
            };
            let interface = c::tree::id(st, &interface);
            let mut assoc_bounds = Vec::new();
            for a in &tr.assoc_decls {
                for b in &a.bounds {
                    // The type solver checks structural permission evidence.
                    // There is no implementation dictionary to require or
                    // introduce in Core for such an obligation.
                    if tys.path(b.r#trait) != MODEL
                        && env.fungible.as_deref() != Some(d.path_of(b.r#trait))
                    {
                        assoc_bounds.push((c::Name::new(&a.name), tys.bound(st, d.node, b)?));
                    }
                }
            }
            let super_dicts = iface
                .map(|i| {
                    i.supers
                        .iter()
                        .map(|(s, _)| {
                            // a direct supertrait's application, else the
                            // trait at `Self` alone
                            supers
                                .iter()
                                .find(|b| b.r#trait == env.core_trait(s))
                                .cloned()
                                .unwrap_or_else(|| c::Bound::new(env.core_trait(s)))
                        })
                        .collect()
                })
                .unwrap_or_default();
            let trait_decl = c::TraitDecl {
                param_decls: tys.ty_params(st, d.node, &tr.type_params)?,
                marked_params: std::iter::once("Self")
                    .chain(tr.type_params.iter().map(|p| p.name.as_str()))
                    .enumerate()
                    .filter(|(i, _)| slots.contains(i))
                    .map(|(_, n)| c::Name::new(n))
                    .collect(),
                marked_assocs: assocs
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| slots.contains(&(1 + tr.type_params.len() + j)))
                    .map(|(_, n)| c::Name::new(n))
                    .collect(),
                assoc_bounds,
                supers,
                super_dicts,
                name: bound.clone().unwrap_or(name),
                interface,
                params: tr.type_params.iter().map(|p| (&p.name).into()).collect(),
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
                assocs: assocs.iter().map(c::Name::from).collect(),
                // a supertrait's associated type is what the supertrait says
                maybe_linear_assocs: tr
                    .assoc_decls
                    .iter()
                    .filter(|a| a.maybe_linear)
                    .map(|a| (&a.name).into())
                    .chain(
                        iface
                            .iter()
                            .flat_map(|i| &i.assocs)
                            .filter(|n| super_assoc(n).is_some())
                            .map(c::Name::from),
                    )
                    .collect(),
                lent_assocs: assocs
                    .iter()
                    .filter(|n| t::lent_assoc(super_assoc(n).map_or(n, |(_, n)| n)))
                    .map(c::Name::from)
                    .collect(),
                maybe_local: tr.maybe_local,
                maybe_local_assocs: (tr.assoc_decls.iter())
                    .filter(|a| a.maybe_local)
                    .map(|a| (&a.name).into())
                    .chain(
                        iface
                            .iter()
                            .flat_map(|i| &i.assocs)
                            .filter(|n| super_assoc(n).is_some())
                            .map(c::Name::from),
                    )
                    .collect(),
                maybe_linear_params: (tr.type_params.iter())
                    .filter(|p| p.maybe_linear)
                    .map(|p| (&p.name).into())
                    .collect(),
                maybe_local_params: (tr.type_params.iter())
                    .filter(|p| p.maybe_local)
                    .map(|p| (&p.name).into())
                    .collect(),
                copy_assocs: tr
                    .assoc_decls
                    .iter()
                    .filter(|a| a.copy)
                    .map(|a| (&a.name).into())
                    .collect(),
                // an associated type's own logical parameters (`gen.assoc`)
                assoc_params: {
                    let mut all = vec![];
                    for a in tr.assoc_decls.iter().filter(|a| !a.indices.is_empty()) {
                        let params = a
                            .indices
                            .iter()
                            .map(|(x, ty)| Ok((x.clone(), tys.ty(st, d.node, *ty)?)))
                            .collect::<R<Vec<_>>>()?;
                        all.push(((&a.name).into(), params));
                    }
                    for (k, w) in tr.wheres.iter().enumerate() {
                        let Some(j) = env.interfaces.get(d.path_of(w.bound.r#trait)) else {
                            continue;
                        };
                        for (n, over) in &j.index_at {
                            let mut params = vec![];
                            for (x, over) in over {
                                let ty = match over {
                                    IndexOver::Receiver => w.ty,
                                    IndexOver::Argument(i) => w.bound.args[*i],
                                };
                                params.push((x.clone(), tys.ty(st, d.node, ty)?));
                            }
                            all.push((where_assoc(k, n).into(), params));
                        }
                    }
                    all
                },
                members: vec![],
                defaults: vec![],
            };
            // a trait bound to the prelude's by language item: it and its
            // interface as written, for Core to check (`core.check.bound`)
            if let Some(core) = bound {
                let mut entries = vec![(
                    core,
                    c::BoundDecl::Trait {
                        d: Box::new(trait_decl),
                    },
                )];
                entries.extend(inductive.map(|d| (d.name.clone(), c::BoundDecl::Inductive { d })));
                return Ok(Elaborated::Bound(entries));
            }
            let mut deciders = Vec::new();
            if d.lang.as_deref() == Some(declared::DECIDABLE_EQ) {
                let lower = |t: &c::TmTree| {
                    c::tree::lower_closed(t).or_else(|_| {
                        unsupported(
                            d.node,
                            "an equality decider the proof checker does not represent",
                        )
                    })
                };
                let path = d.path_of(d.path);
                let Some(made) = iface.and_then(|i| declared::equality(env, path, i)) else {
                    return unsupported(d.node, "a `DecidableEq` with other members");
                };
                for (name, ty, value) in made {
                    deciders.push(proverb_core::proof_kernel::Definition {
                        level_params: 0,
                        name,
                        r#type: lower(&ty)?,
                        value: lower(&value)?,
                        opaque_body: false,
                    });
                }
            }
            Ok(Elaborated::Trait(
                trait_decl,
                inductive.map(Box::new),
                deciders,
            ))
        }
        t::DeclKind::Impl(i) => {
            let Some(tr) = &i.r#trait else {
                return Ok(Elaborated::Nothing);
            };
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
            // Core selects an implementation by the types it is at, and a
            // generic logical type is one term there, which shows none of
            // its arguments. Logic passes the witness itself, so for a
            // trait with logical members alone the witness is all there is
            // to check. The same goes for one with a `where` bound on a
            // model (`where ModelOf<T>: ExactEquiv`): its witness takes the
            // bound's own witness as an argument.
            let carrier = tys.impl_carrier(st, d.node, i.self_ty, tr.r#trait)?;
            if let Some(iface) = env.interfaces.get(path)
                && i.members
                    .iter()
                    .all(|(_, f)| env.logic_decls.contains(d.path_of(*f)))
                && (!tys.where_binders(d.node)?.is_empty()
                    || hides_a_parameter(&tys, st, d.node, i, tr, &carrier)?)
            {
                let (ty, value) = tys.witness_definition(d.node, iface, i, witness)?;
                let lower = |st: &mut Store, t: &c::TmTree| {
                    c::tree::lower_closed_at(st, env.type_decls(), t).or_else(|_| {
                        unsupported(
                            d.node,
                            "an implementation the proof checker does not represent",
                        )
                    })
                };
                let witness = proverb_core::proof_kernel::Definition {
                    level_params: 0,
                    name: format!("{name}.witness"),
                    r#type: lower(st, &ty)?,
                    value: lower(st, &value)?,
                    opaque_body: false,
                };
                return Ok(Elaborated::Definitions(vec![witness], vec![]));
            }
            // the hidden associated types of the trait's `where` bounds
            // (`gen.trait.where`), each a logical type
            let mut assoc_tys = i
                .assoc_tys
                .iter()
                .map(|(n, t)| Ok((c::Name::new(n), tys.ty(st, d.node, *t)?)))
                .collect::<R<Vec<_>>>()?;
            // an associated type with its own logical parameters: its value
            // over them, by the names its definition binds (`gen.assoc`)
            let mut assoc_binders = Vec::new();
            // the evidence that each associated type meets the bounds its
            // trait declares on it that Core sees, in order
            let mut assoc_evidence = vec![];
            let bounds_met =
                |tys: &Types<'_>, st: &mut Store, refs: &[t::TraitMet], at: &[c::Ty]| {
                    let mut evs = vec![];
                    for (tr, r) in refs {
                        if tys.path(*tr) != MODEL && env.fungible.as_deref() != Some(d.path_of(*tr))
                        {
                            let Some(r) = r else {
                                return unsupported(
                                    d.node,
                                    "an associated type not known to meet its bounds",
                                );
                            };
                            evs.push(tys.evidence(st, d.node, r, at, &[])?);
                        }
                    }
                    Ok(evs)
                };
            for (n, refs) in &i.assoc_impls {
                let ty = assoc_tys.iter().find(|(a, _)| a == n).map(|(_, ty)| ty);
                let at = ty.map_or(&[][..], std::slice::from_ref);
                assoc_evidence.push((c::Name::new(n), bounds_met(&tys, st, refs, at)?));
            }
            for a in &i.assoc_values {
                let locals = assoc_locals(i, a);
                let over = Types {
                    locals: Some(&locals),
                    arguments: None,
                    ..tys
                };
                let ty = over.ty(st, d.node, a.value)?;
                let at = std::slice::from_ref(&ty);
                let name = c::Name::new(&a.name);
                assoc_evidence.push((name, bounds_met(&over, st, &a.met, at)?));
                assoc_tys.push((name, ty));
                assoc_binders.push((
                    c::Name::new(&a.name),
                    a.indices
                        .iter()
                        .map(|l| locals[l.0 as usize].name.clone())
                        .collect(),
                ));
            }
            if let Some(iface) = env.interfaces.get(path) {
                for (n, m) in iface.assocs.iter().zip(models) {
                    if !assoc_tys.iter().any(|(a, _)| a == n) {
                        // a supertrait's is a type, as its implementation has it
                        let of_super = super_assoc(n).and_then(|(s, m)| super_type(d, i, s, m));
                        let ty = match of_super {
                            Some(u) => tys.ty(st, d.node, u)?,
                            // one that a `where` bound hides and that has
                            // logical parameters is its value over them, as
                            // any other is (`gen.assoc`)
                            None => match where_index(env, iface, n) {
                                Some(over) => {
                                    let binders: Vec<String> =
                                        over.iter().map(|(x, _)| format!("{n}::{x}")).collect();
                                    let mut body = m.clone();
                                    for x in &binders {
                                        let c::TmTree::Lam { body: inner, .. } = &body else {
                                            return unsupported(
                                                d.node,
                                                "an associated type with these parameters \
                                                 behind a `where` bound",
                                            );
                                        };
                                        body = holes::instantiate(inner, &c::tree::var(x));
                                    }
                                    assoc_binders.push((c::Name::new(n), binders));
                                    logical_ty(st, &body, c::Form::Plain)
                                }
                                None => logical_ty(st, &m, c::Form::Plain),
                            },
                        };
                        assoc_tys.push((c::Name::new(n), ty));
                    }
                }
            }
            // Its functions take its parameters first, as the typed tree
            // declares them (`core.check.trait`). Its logical members are
            // in its witness.
            // the evidence that its type meets each supertrait, in the
            // trait's order (`core.check.evidence`)
            let carrier = tys.impl_carrier(st, d.node, i.self_ty, tr.r#trait)?;
            // Those the trait declares come first in `super_impls`, in the
            // same order, and it may name one trait at several arguments.
            let mut met = i.super_impls.iter();
            let mut supers = vec![];
            for s in env.trait_bounds.get(path).map_or(&[][..], |b| &b.supers) {
                let Some((_, r)) = met.find(|(p, _)| d.path_of(*p) == s.r#trait) else {
                    return unsupported(
                        d.node,
                        "an implementation not known to meet its trait's supertraits",
                    );
                };
                let at = std::slice::from_ref(&carrier);
                supers.push(tys.evidence(st, d.node, r, at, &[])?);
            }
            assoc_evidence.retain(|(_, evs)| !evs.is_empty());
            // the evidence that fixes the projections among the hidden type
            // parameters of a member it gives in place of a default
            let mut member_evidence = vec![];
            for (m, refs) in &i.member_impls {
                let mut evs = vec![];
                for (n, r) in refs {
                    evs.push((format!("$where{n}"), tys.evidence(st, d.node, r, &[], &[])?));
                }
                member_evidence.push((m.clone(), evs));
            }
            let type_params = tys.ty_params(st, d.node, &i.type_params)?;
            let vars = env
                .runtime_level_names(&type_params)
                .into_iter()
                .enumerate()
                .map(|(i, x)| (x, proverb_core::proof_kernel::Level::param(i as u32)))
                .collect::<Vec<_>>();
            let mut witness = witness;
            if !vars.is_empty() {
                env.field_levels(&mut witness, &vars);
            }
            let mut argument_evidence = vec![];
            for (arg, refs) in tr.args.iter().zip(&i.argument_impls) {
                let ty = tys.ty(st, d.node, *arg)?;
                for (path, r) in refs {
                    if tys.path(*path) == MODEL {
                        continue;
                    }
                    let Some(r) = r else {
                        return unsupported(
                            d.node,
                            "a trait argument not known to meet its bounds",
                        );
                    };
                    argument_evidence.push(tys.evidence(
                        st,
                        d.node,
                        r,
                        std::slice::from_ref(&ty),
                        &[],
                    )?);
                }
            }
            Ok(Elaborated::Impl(c::Impl {
                argument_evidence,
                // evidence names it by its path (`core.check.evidence`)
                name: name.clone(),
                supers,
                assoc_evidence,
                member_evidence,
                type_params,
                indices: i
                    .indices
                    .iter()
                    .map(|x| {
                        Ok((
                            x.name.clone(),
                            c::LogicalTy::Ty {
                                r#type: {
                                    let mut ty = tys.logical_type(d.node, x.ty)?;
                                    env.field_levels(&mut ty, &vars);
                                    c::tree::id(st, &ty)
                                },
                            },
                        ))
                    })
                    .collect::<R<_>>()?,
                trait_indices: tys.index_ids(st, d.node, &tr.indices)?,
                ty: carrier,
                r#trait: r#trait.to_string(),
                witness: c::tree::id(st, &witness),
                args: tr
                    .args
                    .iter()
                    .map(|t| tys.ty(st, d.node, *t))
                    .collect::<R<Vec<_>>>()?,
                assoc_tys,
                assoc_binders,
                members: i
                    .members
                    .iter()
                    .map(|(m, f)| (c::Name::new(m), tys.path(*f)))
                    .filter(|(_, f)| !env.logic_decls.contains(f.as_str()))
                    .map(|(m, f)| {
                        if env.restated.contains(f.as_str()) {
                            (m, restate::name(&f).into())
                        } else {
                            (m, f)
                        }
                    })
                    .collect(),
            }))
        }
        // An opaque proposition, `prop Dead(k: Lifetime);`
        // (`logic.prop.opaque`, RFC 0063): a definition of type
        // `Π params. Prop` whose value is `True`, marked opaque so that
        // neither the kernel nor search unfolds it. Only trusted rules
        // give its proofs. One with arms is an inductive family.
        t::DeclKind::Prop(p) => {
            if p.arms.is_some() {
                let (info, holes) = tys.prop_info(p, tys.prop_head(p)?)?;
                let family = tys.prop_family(&info, holes)?;
                return Ok(match env.bound.contains_key(&name) {
                    // the readable form of a proposition of the prelude,
                    // for Core to check (`core.check.bound`)
                    true => Elaborated::Bound(vec![(
                        info.name,
                        c::BoundDecl::Inductive {
                            d: family.inductive(st, env.type_decls())?,
                        },
                    )]),
                    false => Elaborated::Prop(Box::new(family)),
                });
            }
            let domains = p
                .params
                .iter()
                .map(|p| tys.model_type(d.node, p.ty))
                .collect::<R<Vec<_>>>()?;
            let ty = domains
                .iter()
                .rev()
                .fold(c::TmTree::Sort { u: 0.into() }, |r, a| {
                    c::tree::pi(a.clone(), r)
                });
            let value = domains
                .iter()
                .rev()
                .fold(c::tree::c("True", &[]), |r, a| c::tree::lam(a.clone(), r));
            let lower = |st: &mut Store, t: &c::TmTree| {
                c::tree::lower_closed_at(st, env.type_decls(), t).or_else(|_| {
                    unsupported(d.node, "a proposition the proof checker does not represent")
                })
            };
            let definition = proverb_core::proof_kernel::Definition {
                level_params: 0,
                name,
                r#type: lower(st, &ty)?,
                value: lower(st, &value)?,
                opaque_body: true,
            };
            Ok(Elaborated::Definitions(vec![definition], vec![]))
        }
        _ => unsupported(d.node, "this kind of declaration"),
    }
}

const RECEIVER_SNAPSHOT: &str = "$receiver_snapshot";

/// Whether a type parameter of the implementation `i` of `tr` for `carrier`
/// is in no type that Core selects it by.
fn hides_a_parameter(
    tys: &Types<'_>,
    st: &mut Store,
    node: t::NodeId,
    i: &t::ImplDecl,
    tr: &t::TraitRef,
    carrier: &c::Ty,
) -> R<bool> {
    if i.type_params.is_empty() {
        return Ok(false);
    }
    let mut shown = vec![];
    c::kernel::ty_params_of(carrier, &mut shown);
    for a in &tr.args {
        c::kernel::ty_params_of(&tys.ty(st, node, *a)?, &mut shown);
    }
    Ok(i.type_params
        .iter()
        .any(|q| !shown.iter().any(|x| *x == q.name)))
}

/// The interface's hidden associated type for the snapshot type of the
/// trait's type parameter `i`, where a member names `Snap<T>`: like
/// [`RECEIVER_SNAPSHOT`], fixed wherever the trait is applied, by the
/// snapshot type of that argument, so never a binder.
const ARGUMENT_SNAPSHOT: &str = "$argument_snapshot:";

fn argument_snapshot(n: &str) -> Option<usize> {
    n.strip_prefix(ARGUMENT_SNAPSHOT)?.parse().ok()
}

/// The interface's hidden associated type for the snapshot type of the
/// trait's associated type `N`, where a member names it (a runtime model
/// over `Self::N` takes it, `types.logical.model.structural`): fixed
/// wherever the trait is applied, by the snapshot type of the type that
/// meets `N`.
const ASSOC_SNAPSHOT: &str = "$assoc_snapshot:";

fn assoc_snapshot(n: &str) -> Option<&str> {
    n.strip_prefix(ASSOC_SNAPSHOT)
}

/// The interface's hidden associated type for the associated type `n` of
/// the trait `s`, a supertrait at `Self` alone, where a member names it or
/// the type of `s`'s dictionary does: fixed wherever the trait is applied,
/// by that type of the same receiver. `n` may itself be hidden, in `s`'s
/// interface.
const SUPER_ASSOC: &str = "$super.";

fn super_assoc_name(s: &str, n: &str) -> String {
    format!("{SUPER_ASSOC}{s}.{n}")
}

fn super_assoc(n: &str) -> Option<(&str, &str)> {
    n.strip_prefix(SUPER_ASSOC)?.split_once('.')
}

/// The run-time structs and enums on the way to their layouts
/// ([`Env::adts`]), with what waits for those.
struct Layouts<'a, 't> {
    aggregates: &'a [&'t t::TypedDecl],
    /// Those that do not elaborate yet.
    pending: Vec<&'t t::TypedDecl>,
    /// The models to come, by the type's path.
    declared: Vec<(String, LogicalAdt)>,
    /// The logical types whose fields do not lower yet.
    unshaped: Vec<&'t t::TypedDecl>,
    /// Those without a snapshot type so far, by Core's name.
    unnamed: Vec<(String, &'t t::TypedDecl)>,
    /// [`Env::note_holder`]
    holders: BTreeMap<String, Vec<String>>,
    /// Whether a model that is not made may still come.
    waiting: bool,
}

impl Layouts<'_, '_> {
    /// Elaborates those that can be. A field's shape is its aggregate's as
    /// Core declares it, and a model's field may be such a shape: both are
    /// made in rounds, each taking those not made yet, until a round adds
    /// nothing. The `last` time, a model that did not come is given up, and
    /// what waited for it is made without.
    fn place(&mut self, st: &mut Store, env: &mut Env, last: bool) {
        loop {
            env.awaited = self
                .declared
                .iter()
                .map(|(path, _)| path)
                .filter(|path| self.waiting && !env.models.contains_key(*path))
                .cloned()
                .collect();
            let mut added = false;
            let mut rest = vec![];
            for d in std::mem::take(&mut self.pending) {
                match elaborate(st, env, d) {
                    Ok(Elaborated::Struct(s)) => {
                        let mut args = Vec::new();
                        let mut keep = |t| {
                            if !args.iter().any(|(u, _)| *u == t) {
                                args.push((t, c::tree::tree(st, t)));
                            }
                        };
                        for (_, u) in &s.fields {
                            logical_args_in(u, &mut keep);
                        }
                        if let Some(own) = &s.own {
                            logical_args_of(&own.form, &mut keep);
                        }
                        // the types of the values that an exact type names
                        for (_, a) in &s.indices {
                            if let c::LogicalTy::Ty { r#type } = a {
                                keep(*r#type);
                            }
                        }
                        if !args.is_empty() {
                            env.logical_args.insert(s.name.clone(), args);
                        }
                        env.note_holder(&mut self.holders, &s.name, s.fields.iter().map(|f| &f.1));
                        self.unnamed.push((s.name.clone(), d));
                        env.adts.0.push(s);
                        added = true;
                    }
                    Ok(Elaborated::Enum(e)) => {
                        let payloads = e.variants.iter().flat_map(|v| &v.1);
                        env.note_holder(&mut self.holders, &e.name, payloads);
                        self.unnamed.push((e.name.clone(), d));
                        env.adts.1.push(e);
                        added = true;
                    }
                    Ok(_) => {}
                    Err(_) => rest.push(d),
                }
            }
            self.pending = rest;
            // the snapshot types of those whose fields' types have theirs
            loop {
                let before = self.unnamed.len();
                (self.unnamed).retain(|(name, d)| !env.declare_snapshot(st, d, name));
                if self.unnamed.len() == before {
                    env.declare_groups(st, &mut self.unnamed);
                }
                if self.unnamed.len() == before {
                    break;
                }
                added = true;
            }
            // the models left out, again
            let missing: Vec<&t::TypedDecl> = self
                .aggregates
                .iter()
                .copied()
                .filter(|d| {
                    let path = d.path_of(d.path);
                    !env.models.contains_key(path) && self.declared.iter().any(|(p, _)| p == path)
                })
                .collect();
            if !missing.is_empty() {
                for d in &missing {
                    let path = d.path_of(d.path);
                    if let Some((_, m)) = self.declared.iter().find(|(p, _)| p == path) {
                        env.models.insert(path.to_string(), m.clone());
                    }
                }
                env.declare_models(st, &missing);
                added |= missing
                    .iter()
                    .any(|d| env.models.contains_key(d.path_of(d.path)));
            }
            // A logical type's field may be the snapshot of an aggregate
            // that this round made.
            let before = self.unshaped.len();
            self.unshaped = env.lower_logical(std::mem::take(&mut self.unshaped));
            added |= self.unshaped.len() < before;
            // The models that did not come by now are not coming.
            if last && !added && self.waiting && !env.awaited.is_empty() {
                self.waiting = false;
                added = true;
            }
            let done = self.pending.is_empty() && missing.is_empty() && self.unshaped.is_empty();
            if !added || done {
                break;
            }
        }
        env.awaited.clear();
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
    inputs: &DeclarationIndex<'_>,
) -> Option<Interface> {
    let t::DeclKind::Trait(tr) = &d.kind else {
        return None;
    };
    let path = d.path_of(d.path).to_string();
    // Model projections have dedicated lowering. Core emits no trait
    // declaration for Model, so generic logic definitions and calls
    // must not bind or pass a dictionary for this universal bound.
    if path == MODEL {
        return None;
    }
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
    let families = assoc_families(&Types::new(env, d), d, tr).ok()?;
    let model = |n: &str| assoc_model(&path, n);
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
        defaults: BTreeMap::new(),
        laws: BTreeSet::new(),
        wheres: vec![],
        supers: vec![],
        families,
        index_at: tr
            .assoc_decls
            .iter()
            .filter(|a| !a.indices.is_empty())
            .filter_map(|a| {
                let over = a.indices.iter().map(|(x, ty)| match d.ty(*ty) {
                    t::Ty::Param(p) if p == "Self" => Some((x.clone(), IndexOver::Receiver)),
                    t::Ty::Param(p) => (tr.type_params.iter())
                        .position(|q| q.name == *p)
                        .map(|i| (x.clone(), IndexOver::Argument(i))),
                    _ => None,
                });
                Some((a.name.clone(), over.collect::<Option<Vec<_>>>()?))
            })
            .collect(),
        projections: Projections::default(),
    };
    let built = (|| -> Option<()> {
        for (k, (w, (j, js, field))) in tr.wheres.iter().zip(bounds).enumerate() {
            // the `where` bounds before it, which its types may name
            env.interfaces.insert(path.clone(), iface.clone());
            let tys = Types::new(env, d);
            let at = tys.image(d.node, w.ty).ok()?;
            let args = w
                .bound
                .args
                .iter()
                .map(|a| tys.image(d.node, *a))
                .collect::<R<Vec<_>>>()
                .ok()?;
            let mut dicts = vec![];
            if field {
                let ji = &env.interfaces[&j];
                // an associated type of `J` with its own logical parameters
                // is a family here too, over the types `J` is bound at
                let bound: Vec<(String, c::TmTree)> = ji
                    .params
                    .iter()
                    .cloned()
                    .zip(
                        std::iter::once(at.clone())
                            .chain(args.iter().cloned())
                            .chain(js.iter().map(|n| c::tree::var(&model(&where_assoc(k, n))))),
                    )
                    .collect();
                for n in &js {
                    if let Some(family) = ji.families.get(&assoc_model(&j, n)) {
                        iface.families.insert(
                            model(&where_assoc(k, n)),
                            holes::subst_under(family, &bound),
                        );
                    }
                }
                dicts = ji
                    .supers
                    .iter()
                    .map(|(s, _)| where_super_dict(env, &path, &iface, &at, s))
                    .collect::<Option<Vec<_>>>()?;
                let ty = c::tree::apps(
                    c::tree::c(&ji.name, &vec![1; env.adt_slots(&ji.name).len()]),
                    std::iter::once(at.clone())
                        .chain(args.iter().cloned())
                        .chain(js.iter().map(|n| c::TmTree::Var {
                            x: model(&where_assoc(k, n)),
                        }))
                        .chain(dicts.iter().cloned()),
                );
                iface.members.push((where_field(k), ty));
            }
            iface.wheres.push(Where {
                at,
                r#trait: j,
                args,
                assocs: js,
                field,
                dicts,
            });
        }
        env.interfaces.insert(path.clone(), iface.clone());
        let mut fields = Vec::new();
        for (m, p) in &tr.members {
            let Some((md, f)) = inputs.logic_fn(d.path_of(*p)) else {
                continue;
            };
            fields.push((m, md, f));
        }
        // A default may use a required method declared later. Order the
        // interface fields by the paths their typed declarations name,
        // preserving source order among ready fields. The prefix passed
        // to a default still cannot contain its own witness.
        for (m, md, f) in order::ordered(
            fields,
            |(_, md, _)| vec![md.path_of(md.path)],
            |(_, md, _)| {
                let mut uses: BTreeSet<_> = md.paths.iter().map(|p| &**p).collect();
                uses.remove(md.path_of(md.path));
                uses
            },
        ) {
            let ty = (Types::new(env, md)).member_type(f, &path).ok()?;
            if matches!(md.ty(f.ret), t::Ty::Proof(_)) {
                iface.laws.insert(m.clone());
            }
            if f.body.is_some() {
                iface
                    .defaults
                    .insert(m.clone(), md.path_of(md.path).to_string());
            }
            iface.members.push((m.clone(), ty));
            // later members' types may call it through `Self`'s bound
            env.interfaces.insert(path.clone(), iface.clone());
        }
        Some(())
    })();
    env.interfaces.remove(&path);
    match built {
        Some(()) if !iface.members.is_empty() => {
            // The interface already binds Self's model. A member naming
            // Snap<Self> also needs the receiver's actual snapshot type.
            // Carry it as a private logical associated type, like the
            // hidden outputs of where bounds, never as a runtime field.
            if iface
                .members
                .iter()
                .any(|(_, ty)| ty.any_var(&|x| x == "Self"))
            {
                iface.assocs.push(RECEIVER_SNAPSHOT.into());
                iface.params.push("Self".into());
            }
            // likewise an associated type's snapshot, which the trait
            // names as `Self`'s associated type is in Core (`Kernel.shapeOfTy`)
            for n in &tr.assocs {
                let x = c::kernel::assoc_name("Self", &path, n);
                if iface.members.iter().any(|(_, ty)| ty.any_var(&|v| v == x)) {
                    iface.assocs.push(format!("{ASSOC_SNAPSHOT}{n}"));
                    iface.params.push(x);
                }
            }
            // likewise a type parameter's snapshot, `Snap<T>`
            for (i, q) in tr.type_params.iter().enumerate() {
                if iface
                    .members
                    .iter()
                    .any(|(_, ty)| ty.any_var(&|x| x == q.name))
                {
                    iface.assocs.push(format!("{ARGUMENT_SNAPSHOT}{i}"));
                    iface.params.push(q.name.clone());
                }
            }
            match iface_supers(env, d, tr, &path, &mut iface) {
                Ok(()) => Some(iface),
                Err(why) => {
                    env.refused_supers.insert(path, why.to_string());
                    None
                }
            }
        }
        _ => None,
    }
}

/// The type that a hidden associated type `n` for a supertrait's
/// ([`SUPER_ASSOC`]) stands for at the receiver `recv`: the supertrait's own,
/// projected from it.
fn super_projection(env: &Env, n: &str, recv: c::Ty) -> Option<c::Ty> {
    let (s, name) = super_assoc(n)?;
    Some(c::Ty::Assoc {
        r#trait: env.core_trait(s).into(),
        name: name.to_string().into(),
        args: vec![recv].into(),
        indices: vec![].into(),
        evidence: Default::default(),
    })
}

/// The associated type `n` of the supertrait `s` of the trait that the
/// implementation `i` implements, at its type.
fn super_type(d: &t::TypedDecl, i: &t::ImplDecl, s: &str, n: &str) -> Option<t::TyId> {
    let found = i
        .super_types
        .iter()
        .find(|(p, m, _)| d.path_of(*p) == s && m == n);
    found.map(|(_, _, u)| *u)
}

/// The dictionary of the trait `s` at `at` that a `where` field of the
/// trait `path` passes to its own trait's interface (`core.check.trait`):
/// an earlier `where` field of `iface` for `s` at `at`, else the field for
/// `s` at `at` of a supertrait's interface, projected from that
/// supertrait's dictionary (which `iface_supers` then makes a parameter).
/// `None` when neither has one.
fn where_super_dict(
    env: &Env,
    path: &str,
    iface: &Interface,
    at: &c::TmTree,
    s: &str,
) -> Option<c::TmTree> {
    let own = |w: &Where| w.field && w.r#trait == s && w.at == *at && w.args.is_empty();
    if let Some(k) = iface.wheres.iter().position(own) {
        return Some(c::TmTree::Var {
            x: logic::field_var(&where_field(k)),
        });
    }
    let mut seen: Vec<String> = vec![];
    let mut todo: Vec<String> = env.simple_supers.get(path).cloned().unwrap_or_default();
    while let Some(t) = todo.pop() {
        if seen.contains(&t) {
            continue;
        }
        todo.extend(env.simple_supers.get(&t).cloned().unwrap_or_default());
        seen.push(t.clone());
        let Some(ti) = env.interfaces.get(&t) else {
            continue;
        };
        let Some(k) = ti.wheres.iter().position(own) else {
            continue;
        };
        let field = where_field(k);
        let idx = ti.members.iter().position(|(n, _)| *n == field)?;
        let laws: Vec<bool> = ti
            .members
            .iter()
            .map(|(n, _)| ti.laws.contains(n))
            .collect();
        // the supertrait's parameters are the same variables here
        let vals: Vec<c::TmTree> = ti
            .params
            .iter()
            .map(|x| c::TmTree::Var { x: x.clone() })
            .collect();
        return Some(logic::project_field(
            env,
            (&ti.name, &ti.params),
            &ti.members,
            &laws,
            &vals,
            idx,
            c::TmTree::Var {
                x: c::kernel::dict_name("Self", &env.core_trait(&t)),
            },
        ));
    }
    None
}

impl Interface {
    /// Adds the hidden associated type `assoc`, whose variable is `param`,
    /// after the others of the trait `tr`.
    fn hide(&mut self, tr: &t::TraitDecl, assoc: String, param: String) {
        if !self.params.contains(&param) {
            let at = 1 + tr.type_params.len() + self.assocs.len();
            self.assocs.push(assoc);
            self.params.insert(at, param);
        }
    }
}

/// What a trait's logic names of a supertrait that its interface cannot take
/// ([`iface_supers`]).
const SNAPSHOT: &str = "a trait's logic that names `Snap` of a supertrait's associated type";
const INDEXED: &str =
    "a trait's logic that names a supertrait's associated type with logical parameters";
const ARGUMENTS: &str = "a trait's logic that uses that of a supertrait with these arguments";

/// The associated types of the supertraits `closure` of the trait `tr` that
/// a member type of `iface` names, added to it as hidden ones
/// ([`SUPER_ASSOC`]). An error for one whose snapshot type is named, or that
/// takes logical parameters: a bound fixes a type, not a family of them.
fn super_assocs(
    env: &Env,
    tr: &t::TraitDecl,
    closure: &[String],
    iface: &mut Interface,
) -> Result<(), &'static str> {
    let named =
        |iface: &Interface, p: &str| (iface.members.iter()).any(|(_, ty)| ty.any_var(&|v| v == p));
    for s in closure {
        for n in env.trait_assocs.get(s).into_iter().flatten() {
            let snapshot = c::kernel::assoc_name("Self", s, n);
            let model = c::kernel::model_name(&snapshot);
            if named(iface, &model) {
                if env.indexed_assocs.get(s).is_some_and(|x| x.contains(n)) {
                    return Err(INDEXED);
                }
                iface.hide(tr, super_assoc_name(s, n), model);
            }
            // no type of Core's is another type's snapshot type, and the
            // variable for one is not renamed when a third trait's bound
            // brings this trait's (`Kernel.paramRenaming`)
            if named(iface, &snapshot) {
                return Err(SNAPSHOT);
            }
        }
        // the hidden ones of its `where` bounds
        let Some(si) = env.interfaces.get(s) else {
            continue;
        };
        for (n, p) in si.assocs.iter().zip(&si.params[1..]) {
            if n.starts_with("$where") && named(iface, p) {
                iface.hide(tr, super_assoc_name(s, n), p.clone());
            }
        }
    }
    Ok(())
}

/// The supertraits of the trait `path` whose dictionaries a member type of
/// `iface` names, added to it after its associated types
/// (`core.check.trait`): each after the supertraits its own interface
/// takes, with its dictionary's type over `Self`'s model, the supertrait's
/// associated types, which `iface` takes too, and theirs. An error for a
/// supertrait applied to arguments whose interface has other parameters, or
/// one whose interface takes an associated type's snapshot type or a type
/// with logical parameters.
fn iface_supers(
    env: &Env,
    d: &t::TypedDecl,
    tr: &t::TraitDecl,
    path: &str,
    iface: &mut Interface,
) -> Result<(), &'static str> {
    // every supertrait with an interface, transitively
    let mut closure: Vec<String> = vec![];
    let mut todo: Vec<String> = env.simple_supers.get(path).cloned().unwrap_or_default();
    while let Some(s) = todo.pop() {
        if closure.contains(&s) {
            continue;
        }
        todo.extend(env.simple_supers.get(&s).cloned().unwrap_or_default());
        closure.push(s);
    }
    super_assocs(env, tr, &closure, iface)?;
    fn add(env: &Env, s: &str, chosen: &mut Vec<String>) {
        if chosen.iter().any(|c| c == s) {
            return;
        }
        if let Some(si) = env.interfaces.get(s) {
            for (t, _) in &si.supers {
                add(env, t, chosen);
            }
        }
        chosen.push(s.to_string());
    }
    let mut chosen = vec![];
    for s in closure
        .iter()
        .filter(|s| env.interfaces.contains_key(s.as_str()))
    {
        let x = c::kernel::dict_name("Self", &env.core_trait(s));
        if iface.members.iter().any(|(_, ty)| ty.any_var(&|v| v == x)) {
            add(env, s, &mut chosen);
        }
    }
    let me = c::TmTree::Var {
        x: c::kernel::model_name("Self"),
    };
    // a direct supertrait applied to arguments, `PlaceMut<T, a>: Place<T, a>`
    let applied: Vec<&t::TraitRef> = tr
        .supertraits
        .iter()
        .filter(|b| {
            let s = d.path_of(b.r#trait);
            !(b.args.is_empty() && b.indices.is_empty())
                && s != MODEL
                && env.interfaces.contains_key(s)
                && !chosen.iter().any(|c| c == s)
                && iface.members.iter().any(|(_, ty)| {
                    let x = c::kernel::dict_name("Self", &env.core_trait(s));
                    ty.any_var(&|v| v == x)
                })
        })
        .collect();
    // the associated types their interfaces take, before any dictionary
    for s in &chosen {
        let si = &env.interfaces[s];
        if !si.families.is_empty() {
            return Err(INDEXED);
        }
        if si.params.len() != 1 + si.assocs.len() + si.supers.len() {
            return Err(ARGUMENTS);
        }
        for (n, p) in si.assocs.iter().zip(&si.params[1..]) {
            if assoc_snapshot(n).is_some() {
                return Err(SNAPSHOT);
            }
            let hidden = match n == RECEIVER_SNAPSHOT || super_assoc(n).is_some() {
                true => n.clone(),
                false => super_assoc_name(s, n),
            };
            iface.hide(tr, hidden, p.clone());
        }
    }
    for s in chosen {
        let si = &env.interfaces[&s];
        let types = si.params[1..=si.assocs.len()].iter();
        let ty = c::tree::apps(
            c::tree::c(&si.name, &vec![1; env.adt_slots(&si.name).len()]),
            std::iter::once(me.clone())
                .chain(types.map(|x| c::TmTree::Var { x: x.clone() }))
                .chain(si.super_dicts_at(env, "Self")),
        );
        iface
            .params
            .push(c::kernel::dict_name("Self", &env.core_trait(&s)));
        iface.supers.push((s, ty));
    }
    for b in applied {
        let s = d.path_of(b.r#trait).to_string();
        let ty = applied_super_dict(env, d, tr, iface, &s, b).ok_or(ARGUMENTS)?;
        iface
            .params
            .push(c::kernel::dict_name("Self", &env.core_trait(&s)));
        iface.supers.push((s, ty));
    }
    Ok(())
}

/// The type of the dictionary of the supertrait `s`, applied as `b` to
/// arguments over the trait's own parameters (`core.check.trait`): its
/// interface at `Self`'s model, at the models of the arguments, and at
/// their snapshot types for its hidden receiver and argument snapshots,
/// which the trait's interface takes too. `None` for a supertrait whose
/// interface takes other associated types or dictionaries.
fn applied_super_dict(
    env: &Env,
    d: &t::TypedDecl,
    tr: &t::TraitDecl,
    iface: &mut Interface,
    s: &str,
    b: &t::TraitRef,
) -> Option<c::TmTree> {
    let si = &env.interfaces[s];
    if !si.supers.is_empty() || si.params.len() != 1 + b.args.len() + si.assocs.len() {
        return None;
    }
    let tys = Types::new(env, d);
    // the snapshot type of an argument: a parameter's own, which the
    // trait's interface then takes as its hidden argument snapshot
    let mut needs: Vec<(String, String)> = vec![];
    let snapshot = |u: t::TyId, needs: &mut Vec<(String, String)>| -> Option<c::TmTree> {
        match d.ty(u) {
            t::Ty::Param(n) => {
                let i = tr.type_params.iter().position(|q| q.name == *n)?;
                needs.push((format!("{ARGUMENT_SNAPSHOT}{i}"), n.clone()));
                Some(c::TmTree::Var { x: n.clone() })
            }
            _ => tys.snapshot_type(d.node, u).ok(),
        }
    };
    let mut vals = vec![me_model()];
    for &u in &b.args {
        vals.push(tys.image(d.node, u).ok()?);
    }
    for n in &si.assocs {
        if n == RECEIVER_SNAPSHOT {
            needs.push((RECEIVER_SNAPSHOT.into(), "Self".into()));
            vals.push(c::TmTree::Var { x: "Self".into() });
        } else {
            let i = argument_snapshot(n)?;
            vals.push(snapshot(*b.args.get(i)?, &mut needs)?);
        }
    }
    // the hidden parameters the dictionary's type names, which this
    // interface takes like its members' (`build_interface`)
    for (assoc, param) in needs {
        iface.hide(tr, assoc, param);
    }
    Some(c::tree::apps(
        c::tree::at_levels(&si.name, env.adt_levels(&si.name, &vals)),
        vals,
    ))
}

fn me_model() -> c::TmTree {
    c::TmTree::Var {
        x: c::kernel::model_name("Self"),
    }
}

/// `body`, over the parameters `domains`, as a function of them.
fn over_domains(domains: Vec<(String, c::TmTree)>, body: c::TmTree) -> c::TmTree {
    domains
        .into_iter()
        .rev()
        .fold(body, |body, (x, domain)| c::TmTree::Lam {
            domain: Arc::new(domain),
            body: Arc::new(trees::abstract_var(&body, &x, 0).unwrap_or(body)),
        })
}

/// The logical family of a trait with no logical members or laws: over the
/// receiver, the trait's arguments and its associated types, every interface
/// is `PUnit`, and every implementation's witness is its one value
/// (`TraitDecl.dictTy`).
fn trivial_interface(
    tys: &Types<'_>,
    d: &t::TypedDecl,
    tr: &t::TraitDecl,
) -> R<(c::TmTree, Vec<usize>)> {
    let families = assoc_families(tys, d, tr)?;
    let path = d.path_of(d.path);
    let types = std::iter::once("Self")
        .chain(tr.type_params.iter().map(|q| q.name.as_str()))
        .map(c::kernel::model_name);
    let mut domains: Vec<_> = types
        .chain(tr.assocs.iter().map(|n| assoc_model(path, n)))
        .map(|x| {
            let family = families.get(&x).cloned();
            (x, family.unwrap_or(c::TmTree::Sort { u: 1.into() }))
        })
        .collect();
    // Core instantiates the marked domains in binder order. Indexed
    // associated types keep their family domains instead of a sort.
    let mut slots = Vec::new();
    if let Some(sig) = tys.env.type_levels.get(path) {
        for (i, (_, marked)) in sig.params.iter().enumerate() {
            if *marked {
                slots.push(i);
            }
        }
        for (j, name) in tr.assocs.iter().enumerate() {
            let slot = sig.params.len() + j;
            if sig.assocs.contains(name) && !families.contains_key(&domains[slot].0) {
                slots.push(slot);
            }
        }
    }
    for (i, &slot) in slots.iter().enumerate() {
        domains[slot].1 = c::TmTree::Sort {
            u: proverb_core::proof_kernel::Level::param(i as u32),
        };
    }
    Ok((over_domains(domains, c::tree::c("PUnit", &[1])), slots))
}

/// The variable for the model of `Self`'s associated type `n` in the
/// declaration of the trait `path`.
fn assoc_model(path: &str, n: &str) -> String {
    c::kernel::model_name(&c::kernel::assoc_name("Self", path, n))
}

/// The types of a trait's associated types that take logical parameters,
/// each a family over them (`gen.assoc`): a parameter of the type `Self::M`,
/// for an `M` declared before it, is a value of `M`'s model.
fn assoc_families(
    tys: &Types<'_>,
    d: &t::TypedDecl,
    tr: &t::TraitDecl,
) -> R<BTreeMap<String, c::TmTree>> {
    let path = d.path_of(d.path);
    let mut families = BTreeMap::new();
    for (q, n) in tr.assocs.iter().enumerate() {
        let Some(a) = tr
            .assoc_decls
            .iter()
            .find(|a| a.name == *n && !a.indices.is_empty())
        else {
            continue;
        };
        let over = a.indices.iter().map(|(_, ty)| match tys.d.ty(*ty) {
            t::Ty::Assoc { name, args, .. }
                if tr.assocs[..q].contains(name)
                    && matches!(
                        args.first().map(|a| tys.d.ty(*a)),
                        Some(t::Ty::Param(x)) if x == "Self"
                    ) =>
            {
                Ok(c::tree::var(&assoc_model(path, name)))
            }
            _ => tys.logical_type(d.node, *ty),
        });
        let family = over
            .collect::<R<Vec<_>>>()?
            .into_iter()
            .rev()
            .fold(c::TmTree::Sort { u: 1.into() }, |body, dom| {
                c::tree::pi(dom, body)
            });
        families.insert(assoc_model(path, n), family);
    }
    Ok(families)
}

/// Where the statements of one elaborated function come from: its file,
/// its declaration's node, and the source node of each statement. A static has
/// one too, without statements.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnOrigins {
    /// The originating source declaration, where an identity index exists.
    pub identity: Option<proverb_types::identity::Identity>,
    pub name: String,
    pub file: u32,
    pub decl: t::NodeId,
    pub origins: Arc<Origins>,
    /// What the body may leave unused (RFC 0050 U2).
    pub unwritten: Vec<Unwritten>,
    proof_result: Option<t::NodeId>,
    proof_sites: ProofSites,
    /// Initial simple lets correspond in order to kernel LetE nodes.
    pub(crate) logical_bindings: Vec<t::NodeId>,
    pub(crate) contract: Option<Box<ContractOrigins>>,
}

/// Source guarantees for the generated trait forwarding body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ContractOrigins {
    pub name: String,
    pub gives: Vec<t::NodeId>,
    pub statements: Vec<Option<usize>>,
}

/// The proofs in a logic fn's body with the propositions stated for them.
type ProofSites = Option<Arc<[ProofSite]>>;

/// A proof written for a stated proposition, as it is before its holes are
/// filled.
#[derive(Debug, Clone, PartialEq, Eq)]
struct ProofSite {
    node: t::NodeId,
    written: Written,
    prop: c::TmTree,
    proof: c::TmTree,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Written {
    /// `prove!(prop) by proof`
    Prove,
    /// `let h: @(prop) = proof`
    Let,
}

impl ProofSite {
    fn error(&self, file: u32) -> (SourceError, t::NodeId) {
        let help = match self.written {
            Written::Prove => {
                "Check that the proof after `by` proves the proposition inside `prove`."
            }
            Written::Let => {
                "Leave the proposition out to have what this proves. What follows from it can then be stated with `_` as its proof."
            }
        };
        let error = SourceError {
            file,
            code: proverb_types::codes::MISMATCH.0,
            message: SourceMessage::Plain("this proof does not establish the stated proposition"),
            help: help.into(),
        };
        (error, self.node)
    }
}

impl Keyed for FnOrigins {
    fn key(&self) -> u64 {
        name_key(&self.name)
    }
    fn other_keys(&self) -> impl Iterator<Item = u64> {
        self.contract.iter().map(|c| name_key(&c.name))
    }
}
impl Named for FnOrigins {
    fn name(&self) -> &str {
        &self.name
    }
}

impl FnOrigins {
    /// Where the statements of a run-time function's result come from.
    fn of_function(
        identity: Option<proverb_types::identity::Identity>,
        d: &t::TypedDecl,
        f: &ElabFn,
    ) -> Self {
        FnOrigins {
            identity,
            name: f.name.clone(),
            file: d.file,
            decl: d.node,
            origins: f.origins.clone(),
            unwritten: f.unwritten.clone(),
            proof_result: None,
            proof_sites: None,
            logical_bindings: vec![],
            contract: (f.adapter.as_ref()).map(|pair| Box::new(pair.origins.clone())),
        }
    }

    /// Where a static stands, whose value has no statements.
    fn of_static(
        identity: Option<proverb_types::identity::Identity>,
        d: &t::TypedDecl,
        s: &c::StaticDecl,
    ) -> Self {
        FnOrigins {
            identity,
            name: s.name.clone(),
            file: d.file,
            decl: d.node,
            origins: Arc::default(),
            unwritten: vec![],
            proof_result: None,
            proof_sites: None,
            logical_bindings: vec![],
            contract: None,
        }
    }

    /// Where the parts of a logic fn's body come from, if it has a proof or
    /// a `let`.
    fn of_logic_fn(
        identity: Option<proverb_types::identity::Identity>,
        d: &t::TypedDecl,
        f: &t::FnDecl,
        def: &LogicDef,
    ) -> Option<Self> {
        let proof_result = f
            .body
            .as_ref()
            .and_then(|body| body.tail.as_deref())
            .filter(|_| matches!(d.ty(f.ret), t::Ty::Proof(_)))
            .map(|tail| tail.node);
        let logical_bindings: Vec<_> = f
            .body
            .iter()
            .flat_map(|b| &b.stmts)
            .map_while(|stmt| match stmt {
                t::Stmt::Let { init: Some(e), .. } => Some(e.node),
                _ => None,
            })
            .collect();
        let any =
            proof_result.is_some() || !logical_bindings.is_empty() || def.proof_sites.is_some();
        any.then(|| FnOrigins {
            identity,
            name: d.path_of(d.path).to_owned(),
            file: d.file,
            decl: d.node,
            origins: Arc::default(),
            proof_result,
            proof_sites: def.proof_sites.clone(),
            logical_bindings,
            contract: None,
            unwritten: vec![],
        })
    }

    /// The error of the proof written at `node` for a stated proposition.
    pub(crate) fn stated_proof(&self, node: t::NodeId) -> Option<SourceError> {
        let mut sites = self.proof_sites.as_ref()?.iter();
        let site = sites.find(|s| s.node == node)?;
        Some(site.error(self.file).0)
    }

    /// The stated proposition that `failed`, a `let` the proof checker
    /// rejected, comes from. None where more than one could be it.
    pub(crate) fn failed_annotation(
        &self,
        failed: &proverb_core::proof_kernel::Term,
    ) -> Option<(SourceError, t::NodeId)> {
        let proverb_core::proof_kernel::Term::LetE { r#type, value, .. } = failed else {
            return None;
        };
        let fits = |t: &c::TmTree, u| holes::Pattern::new(t).is_some_and(|p| p.fits(u));
        let mut matching = self
            .proof_sites
            .as_ref()?
            .iter()
            .filter(|s| fits(&s.prop, r#type) && fits(&s.proof, value));
        let site = matching.next()?;
        matching
            .all(|other| other.node == site.node)
            .then(|| site.error(self.file))
    }

    /// Point at the submitted proof without guessing which premise was missing.
    pub fn rejected_proof(&self) -> Option<(SourceError, t::NodeId)> {
        Some((rejected_result(self.file), self.proof_result?))
    }
}

/// A lemma's body proves another proposition than its result's.
fn rejected_result(file: u32) -> SourceError {
    SourceError {
        file,
        code: 312,
        message: SourceMessage::Plain(
            "this proof could not be checked against the declared result",
        ),
        help: "Check that the proof establishes the proposition in the return type.".into(),
    }
}

/// Check a program, filling each body's holes and current values by
/// elaboration's search in the same pass, and write what each resolved to
/// in (`elab.hole`): the program it leaves is the one that pass checked.
pub fn fill_holes(st: &mut Store, p: &mut c::Program) -> Result<(), c::error::CoreError> {
    c::check::check_and_fill(st, p, &FactSearch, None, 1)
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
    elaborate_program_over(st, env, decls, c::prelude(), 1, None, None)
        .map(|(p, origins, _)| (p, origins))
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
    let (p, origins, _) = after_with_workers(st, env, decls, library, 1, None, None)?;
    Ok((p, origins))
}

pub(crate) fn after_with_workers<'b>(
    st: &mut Store,
    env: &Env,
    decls: &[impl Tree],
    library: impl Into<c::kernel::Base<'b>>,
    threads: usize,
    ids: Option<&proverb_types::identity::Identities>,
    cache: Option<Replay<'_>>,
) -> R<(c::Program, Vec<FnOrigins>, Option<CheckedLogicEnv>)> {
    let library = library.into();
    let (p, origins, logic) = elaborate_program_over(st, env, decls, library, threads, ids, cache)?;
    Ok((p.linked_after(library.program), origins, logic))
}

/// Whether `d` is an `open` logic fn with its body (`logic.fn.open`).
fn is_open(d: &t::TypedDecl) -> bool {
    matches!(&d.kind, t::DeclKind::LogicFn(f) if f.attrs.open && f.body.is_some())
}

pub(crate) fn elaborate_program_over<'b, 'd>(
    st: &mut Store,
    env: &Env,
    decls: &'d [impl Tree],
    base: impl Into<c::kernel::Base<'b>>,
    threads: usize,
    ids: Option<&proverb_types::identity::Identities>,
    cache: Option<Replay<'_>>,
) -> R<(c::Program, Vec<FnOrigins>, Option<CheckedLogicEnv>)> {
    let library = base.into();
    let mut computes = computes::Computes::new(env);
    let publish = |parts: &mut Parts<'d>, i: usize, elaborated| {
        let d: &t::TypedDecl = decls[i].borrow();
        let identity = ids.and_then(|ids| ids.of(proverb_resolve::FileId(d.file), d.node.0));
        let defines = matches!(elaborated, Elaborated::Definitions(..));
        let rows = Rows::of(env, d, identity, elaborated)?;
        if rows.r#impl.is_some()
            && let Some(same) = written_equality(env, d)
            && let Some(way) = computes.classical(&same.value)
        {
            return Err(does_not_compute((d.file, d.node), "same", &way));
        }
        parts.add(i, d, rows, defines);
        Ok(())
    };
    let mut parts = Parts::default();
    let body = |st: &mut Store, parts: &mut Parts<'d>, rest: live::Rest<'_, Parts<'d>>| {
        assemble(st, env, decls, library, threads, parts, rest)
    };
    live::deliver(
        st, &mut parts, env, decls, threads, ids, cache, publish, body,
    )
}

/// What the declarations of a program give its tables, in source order.
#[derive(Default)]
struct Parts<'d> {
    fns: Vec<(String, c::FnSig)>,
    bodies: Vec<c::SharedBody>,
    /// with the place of the declaration that each comes from
    statics: Vec<(usize, c::StaticDecl)>,
    structs: Vec<c::StructDecl>,
    enums: Vec<c::EnumDecl>,
    traits: Vec<c::TraitDecl>,
    trait_sources: Vec<&'d t::TypedDecl>,
    /// A trait member's declaration gives its trait the member's signature.
    members: BTreeMap<String, rows::Declared>,
    impls: Vec<c::Impl>,
    definitions: Vec<Definition>,
    /// Where each ready definition was declared, for errors found when
    /// they are admitted together.
    sites: BTreeMap<String, (u32, t::NodeId)>,
    /// the logical members that restate their traits' contracts
    restated: Vec<((u32, t::NodeId), rows::Restated)>,
    inductives: Vec<proverb_core::proof_kernel::Inductive>,
    bound: Vec<(String, c::BoundDecl)>,
    /// with the place of the declaration that each comes from
    origins: Vec<(usize, FnOrigins)>,
    prims: BTreeMap<String, Arc<c::FnSig>>,
    /// the functions whose address is taken at a pointer type with proofs
    pointers: BTreeMap<String, pointers::Wanted>,
    pending: Vec<Pending>,
    deciders: Vec<PendingDecider>,
    propositions: Vec<props::PendingProp>,
    sigs: Vec<PendingSig>,
}

impl<'d> Parts<'d> {
    fn add(&mut self, i: usize, d: &'d t::TypedDecl, rows: Rows, defines: bool) {
        if let Some(member) = rows.member {
            self.members.insert(d.path_of(d.path).to_string(), member);
        }
        if defines {
            let names = rows.definitions.iter().map(|def| def.name.clone());
            self.sites
                .extend(names.map(|name| (name, (d.file, d.node))));
        }
        self.fns.extend(rows.fns);
        if !rows.unfilled.signature.is_empty() {
            // A restatement adapter occupies the preceding slot.
            self.sigs.push(PendingSig {
                slot: self.fns.len() - 1,
                file: d.file,
                holes: rows.unfilled.signature,
            });
        }
        self.bodies.extend(rows.bodies);
        self.statics
            .extend(rows.statics.into_iter().map(|s| (i, s)));
        self.structs.extend(rows.structs);
        self.enums.extend(rows.enums);
        if let Some(row) = rows.r#trait {
            self.trait_sources.push(d);
            self.traits.push(row);
        }
        self.impls.extend(rows.r#impl.map(|(_, row)| row));
        self.definitions.extend(rows.definitions);
        self.restated
            .extend(rows.restated.map(|adapter| ((d.file, d.node), adapter)));
        self.inductives.extend(rows.inductives);
        self.bound.extend(rows.bound);
        self.origins
            .extend(rows.origins.into_iter().map(|o| (i, o)));
        self.prims.extend(rows.prims);
        self.pointers.extend(rows.pointers);
        self.pending.extend(rows.unfilled.definitions);
        self.deciders.extend(rows.unfilled.decider);
        self.propositions.extend(rows.unfilled.proposition);
    }

    /// Give `p` the functions, and get the contracts that leave proofs to
    /// the search.
    fn functions(&mut self, p: &mut c::Program) -> Vec<PendingSig> {
        let before = p.fns.len();
        p.fns.extend(mem::take(&mut self.fns));
        (self.bodies.drain(..)).for_each(|body| p.bodies.push_shared(body));
        let mut sigs = mem::take(&mut self.sigs);
        sigs.iter_mut().for_each(|sig| sig.slot += before);
        sigs
    }
}

/// The program of these declarations, its logic admitted. `parts` has what
/// is logical; the functions may come only with `rest`, so that workers can
/// elaborate them meanwhile.
fn assemble<'d>(
    st: &mut Store,
    env: &Env,
    decls: &[impl Tree],
    library: c::kernel::Base<'_>,
    threads: usize,
    parts: &mut Parts<'d>,
    rest: live::Rest<'_, Parts<'d>>,
) -> R<(c::Program, Vec<FnOrigins>, Option<CheckedLogicEnv>)> {
    let base = library.program;
    let mut p = c::Program {
        pointer_width: Some(env.pointer_width),
        scalar_align: env.scalar_align,
        scope_trait: env.scope_trait.clone(),
        scope_trait_mut: env.scope_trait_mut.clone(),
        during_trait: env.during_trait.clone(),
        during_trait_mut: env.during_trait_mut.clone(),
        open: (decls.iter().map(|d| d.borrow()))
            .filter(|d| is_open(d))
            .map(|d| d.path_of(d.path).to_string())
            .collect(),
        one_thread: env.one_thread.clone(),
        ..Default::default()
    };
    let mut sigs = parts.functions(&mut p);
    let Parts {
        statics,
        structs,
        enums,
        traits,
        trait_sources,
        mut members,
        impls,
        definitions,
        mut sites,
        restated,
        inductives,
        bound,
        mut origins,
        mut prims,
        pointers: mut wanted,
        pending,
        deciders,
        propositions,
        ..
    } = mem::take(parts);
    p.statics.extend(statics.iter().map(|(_, s)| s.clone()));
    p.structs.extend(structs);
    p.enums.extend(enums);
    p.traits.extend(traits);
    p.impls.extend(impls);
    p.definitions.extend(definitions);
    p.inductives.extend(inductives);
    p.bound.extend(bound);
    // The functions, and which contracts leave proofs to the search.
    let mut functions = |st: &mut Store, p: &mut c::Program| -> R<Vec<PendingSig>> {
        rest(st, parts)?;
        let mut sigs = mem::take(&mut sigs);
        sigs.extend(parts.functions(p));
        Ok(sigs)
    };
    let mut restated_sites = vec![];
    for (at, adapter) in restated {
        restated_sites.push((adapter.name.clone(), at));
        p.definitions.push(adapter.lowered(st, env, at.1)?);
    }
    // the models of this build's own declarations: a library's are its
    // program's already (`Env::freeze`)
    p.inductives
        .extend(env.model_inductives.layers().1.cloned());
    let mut linked = declarations_of(&p).linked_after(base);
    linked.fns.clear();
    linked.bodies.clear();
    p.definitions
        .extend(c::any::field_definitions(st, &linked, base));
    let named = snaps::declarations(st, env, &mut linked, base).map_err(|what| Unsupported {
        node: t::NodeId(0),
        construct: what.into(),
        internal: true,
        file: None,
        diagnostic: None,
    })?;
    for (d, i) in named {
        p.snaps.push(d);
        p.inductives.push(i);
    }
    group_logical_types(p.inductives.make_mut());
    p.inductives = inductives_in_order(mem::take(p.inductives.make_mut())).into();
    // what each definition uses, for the search for cycles and for the order
    // Share the ready rows while admission puts them in dependency order.
    let ready = p.definitions.clone();
    let uses = definition_uses(&ready, &pending, threads);
    let sized = (decls.iter().map(|d| d.borrow()))
        .flat_map(|d| d.sized.iter().map(|path| d.path_of(*path)));
    let sizes = env.sizes_named(sized, &p, base);
    let open = Open {
        ready: &ready,
        pending: &pending,
        uses,
        deciders,
        propositions,
        sizes,
    };
    logical_cycles(st, env, &p, &open, &sites)?;
    // A cycle is told through the definitions that the program writes.
    sites.extend(restated_sites);
    let late = late_inductives(&p, &open, base);
    let mut logic = None;
    let mut sigs = None;
    if !p.snaps.is_empty()
        || p.inductives.iter().any(has_cases)
        || !open.pending.is_empty()
        || !open.deciders.is_empty()
        || !open.propositions.is_empty()
        || !open.sizes.is_empty()
        || !sigs.insert(functions(st, &mut p)?).is_empty()
    {
        let mut functions = |st: &mut Store, p: &mut c::Program| match sigs.take() {
            Some(sigs) => Ok(sigs),
            None => functions(st, p),
        };
        let sources = Sources {
            sites: &sites,
            origins: &origins,
        };
        logic = Some(fill_definitions(
            st,
            &mut p,
            open,
            library,
            env,
            &sources,
            &late,
            threads,
            &mut functions,
        )?);
    }
    // Filling admits them in such an order already.
    if logic.is_none() {
        in_admission_order(&mut p, base);
    }
    // What the functions gave takes its place among the rest.
    let late = mem::take(parts);
    members.extend(late.members);
    prims.extend(late.prims);
    origins.extend(late.origins);
    origins.sort_by_key(|(i, _)| *i);
    if !late.statics.is_empty() {
        let mut statics = statics;
        statics.extend(late.statics);
        statics.sort_by_key(|(i, _)| *i);
        *p.statics.make_mut() = statics.into_iter().map(|(_, s)| s).collect();
    }
    // Each published trait has one source, in the same order. Language
    // items bound to the prelude never enter this list. Member signatures
    // may have arrived later, so join them now in declaration order.
    for (row, d) in p.traits.iter_mut().zip(trait_sources) {
        rows::join(row, d, |path| members.remove(path));
    }
    wanted.extend(late.pointers);
    pointers::declare(st, env, base, &mut p, wanted)?;
    // The primitives first, by name, so the program does not depend on
    // which declaration asked for one first.
    let mut fns = vec![(DROP.to_string(), drop_sig())];
    let prims = prims.into_iter();
    fns.extend(prims.map(|(name, sig)| (name, Arc::unwrap_or_clone(sig))));
    fns.append(p.fns.make_mut());
    p.fns = fns.into();
    let origins = origins.into_iter().map(|(_, o)| o).collect();
    Ok((p, origins, logic))
}

/// Give each of `items` that names others that name it the group it is declared
/// in, in the order of their paths (`core.decl.inductive.group`). A snapshot
/// type has its group already ([`Env::declare_groups`]).
fn group_logical_types(items: &mut [proverb_core::proof_kernel::Inductive]) {
    let index: BTreeMap<&str, usize> = (items.iter().enumerate())
        .map(|(j, i)| (i.name.as_str(), j))
        .collect();
    let uses: Vec<Vec<usize>> = (items.iter())
        .map(|i| {
            let used = i.ctors.iter().flat_map(|ctor| ctor.r#type.constants());
            used.filter_map(|u| index.get(u).copied()).collect()
        })
        .collect();
    let mut groups: Vec<Vec<usize>> = vec![];
    components(&uses, |group| {
        if group.len() > 1 {
            groups.push(group.to_vec());
        }
    });
    for group in groups {
        let mut names: Vec<String> = group.iter().map(|&j| items[j].name.clone()).collect();
        names.sort();
        for j in group {
            if items[j].group.is_empty() {
                items[j].group = names.clone();
            }
        }
    }
}

/// `items`, each after those that its constructors name, with those that are
/// declared together side by side.
fn inductives_in_order(
    items: Vec<proverb_core::proof_kernel::Inductive>,
) -> Vec<proverb_core::proof_kernel::Inductive> {
    let ordered = order::ordered(
        declared_together(items),
        |group| group.iter().map(|i| i.name.as_str()).collect(),
        |group| {
            let ctors = group.iter().flat_map(|i| &i.ctors);
            let mut used: BTreeSet<&str> = ctors.flat_map(|ctor| ctor.r#type.constants()).collect();
            for i in group {
                used.remove(i.name.as_str());
            }
            used
        },
    );
    ordered.into_iter().flatten().collect()
}

/// `items` by group: each with the types that it is declared with, in the
/// group's order.
fn declared_together(
    items: Vec<proverb_core::proof_kernel::Inductive>,
) -> Vec<Vec<proverb_core::proof_kernel::Inductive>> {
    let mut out: Vec<Vec<proverb_core::proof_kernel::Inductive>> = vec![];
    let mut place: BTreeMap<String, usize> = BTreeMap::new();
    for i in items {
        let next = out.len();
        let at = match i.group.first() {
            Some(first) => *place.entry(first.clone()).or_insert(next),
            None => next,
        };
        match out.get_mut(at) {
            Some(group) => group.push(i),
            None => out.push(vec![i]),
        }
    }
    for group in &mut out {
        group.sort_by_key(|i| i.group.iter().position(|n| *n == i.name));
    }
    out
}

/// The names an inductive type's declaration uses.
fn inductive_uses(i: &proverb_core::proof_kernel::Inductive) -> BTreeSet<&str> {
    let mut used = i.r#type.constants();
    for ctor in &i.ctors {
        used.extend(ctor.r#type.constants());
    }
    used
}

/// `used`, each constructor or recursor (`T.c`, `T.rec`, `T.rec_k`) of
/// one of `types` by that type: a constructor's name extends its type's.
/// So does that of a definition among `defined`, which stays.
fn owned<'a, S: std::borrow::Borrow<str> + Ord>(
    used: BTreeSet<&'a str>,
    types: &BTreeSet<S>,
    defined: &BTreeSet<&str>,
) -> BTreeSet<&'a str> {
    used.into_iter()
        .map(|u| {
            if defined.contains(u) {
                return u;
            }
            let mut end = u.len();
            while let Some(dot) = u[..end].rfind('.') {
                if types.contains(&u[..dot]) {
                    return &u[..dot];
                }
                end = dot;
            }
            u
        })
        .collect()
}

/// The batch's inductive types that name a definition, its own or the
/// library's, or such a type: each is admitted after the definitions
/// before it (`core.syntax.decls`). The others come first, as before.
fn late_inductives(p: &c::Program, open: &Open<'_>, library: &c::Program) -> BTreeSet<String> {
    let Open {
        pending,
        deciders,
        propositions,
        sizes,
        ..
    } = open;
    let mut defined: BTreeSet<&str> = p.definitions.iter().map(|d| d.name.as_str()).collect();
    let declared: Vec<String> = propositions.iter().flat_map(|d| d.names()).collect();
    defined.extend(declared.iter().map(String::as_str));
    defined.extend(pending.iter().map(|d| d.name.as_str()));
    defined.extend(deciders.iter().map(|d| d.name.as_str()));
    defined.extend(
        sizes
            .iter()
            .flat_map(|d| d.names.iter().map(String::as_str)),
    );
    defined.extend(library.definitions.iter().map(|d| d.name.as_str()));
    let library_late: BTreeSet<&str> = library
        .inductives
        .iter()
        .filter(|i| i.after.is_some())
        .map(|i| i.name.as_str())
        .collect();
    let types: BTreeSet<&str> = p
        .inductives
        .iter()
        .chain(library.inductives.iter())
        .map(|i| i.name.as_str())
        .collect();
    let uses: Vec<(&str, BTreeSet<&str>)> = p
        .inductives
        .iter()
        .map(|i| (i.name.as_str(), owned(inductive_uses(i), &types, &defined)))
        .collect();
    // definitions follow a snapshot type
    let snaps: Vec<String> = p.snaps.iter().map(|d| d.type_name()).collect();
    let mut late: BTreeSet<&str> = snaps.iter().map(String::as_str).collect();
    late.extend((p.inductives.iter().filter(|i| has_cases(i))).map(|i| i.name.as_str()));
    loop {
        let before = late.len();
        for (name, used) in &uses {
            if !late.contains(name)
                && used
                    .iter()
                    .any(|u| defined.contains(u) || library_late.contains(u) || late.contains(u))
            {
                late.insert(name);
            }
        }
        if late.len() == before {
            break;
        }
    }
    late.into_iter().map(str::to_owned).collect()
}

/// Whether definitions follow the logical type `i`: case analysis on it
/// (`core.decl.inductive.cases`). A snapshot type has its own.
fn has_cases(i: &proverb_core::proof_kernel::Inductive) -> bool {
    c::snaps::owner(&i.name).is_none() && c::snaps::has_more_motives(i)
}

/// What `p` declares, without its definitions and executable code.
fn declarations_of(p: &c::Program) -> c::Program {
    c::Program {
        pointer_width: p.pointer_width,
        scalar_align: p.scalar_align,
        inductives: p.inductives.clone(),
        snaps: p.snaps.clone(),
        definitions: Default::default(),
        structs: p.structs.clone(),
        enums: p.enums.clone(),
        traits: p.traits.clone(),
        impls: p.impls.clone(),
        fns: Default::default(),
        erased_fns: p.erased_fns.clone(),
        bodies: Default::default(),
        statics: p.statics.clone(),
        bound: p.bound.clone(),
        reserved: p.reserved.clone(),
        open: p.open.clone(),
        scope_trait: p.scope_trait.clone(),
        scope_trait_mut: p.scope_trait_mut.clone(),
        during_trait: p.during_trait.clone(),
        during_trait_mut: p.during_trait_mut.clone(),
        one_thread: p.one_thread.clone(),
    }
}

/// The logic fns whose bodies leave proofs to the search, as definitions
/// (`elab.hole`): with every definition after those it uses, each found
/// where its holes stand, read with a kernel that has admitted those
/// before it. That logic is returned, for the checker to start from.
#[allow(clippy::too_many_arguments)]
fn fill_definitions(
    st: &mut Store,
    p: &mut c::Program,
    open: Open<'_>,
    base: c::kernel::Base<'_>,
    env: &Env,
    sources: &Sources,
    late: &BTreeSet<String>,
    threads: usize,
    functions: Functions<'_>,
) -> R<CheckedLogicEnv> {
    let Open {
        ready,
        pending,
        uses,
        deciders,
        propositions,
        sizes,
    } = open;
    // Admission reads the data and logic declarations. Keep client
    // executable bodies and signatures out of the temporary program.
    // An inductive that names a definition waits until it is admitted.
    let waiting = (p.inductives.iter()).filter(|i| late.contains(&i.name));
    let waiting = declared_together(waiting.cloned().collect());
    let mut search = declarations_of(p).linked_after(base.program);
    search.fns.clear();
    search.bodies.clear();
    // the base's definitions are checked (the prelude, or a library
    // checked when it was built, whose proofs it does not keep)
    let mut k = c::kernel::Admission::new_waiting(st, &search, base, late);
    for key in c::any::static_keys(p) {
        k.admit_definition_located(st, key)
            .map_err(|error| sources.not_admitted("a static's key", error, None))?;
    }
    // Already elaborated definitions take priority over open proofs.
    // Each admission can publish more than one name (e.g. equations).
    p.definitions = Default::default();
    let owners: BTreeSet<&str> = p.inductives.iter().map(|i| i.name.as_str()).collect();
    // A proposition admits all its names at once, with its constructors and
    // what is derived from it.
    let names_of: Vec<Vec<String>> = propositions.iter().map(|d| d.names()).collect();
    let mut computes = computes::Computes::new(env);
    let mut items: Vec<order::Item<'_>> = vec![];
    // What a pending definition is at its own turn: a fn that is in a cycle
    // with others is only its functional, and all of them are defined once
    // each has that.
    let functionals = pending.iter().map(|d| match d.cycle() {
        [] => None,
        _ => Some(fuel::body_name(&d.name)),
    });
    let functionals: Vec<Option<String>> = functionals.collect();
    let cycles = pending.iter().filter(|d| !d.cycle().is_empty());
    let cycles = cycles.filter(|d| d.def.fuel.as_ref().is_some_and(|fuel| fuel.me == 0));
    let cycles = cycles.map(|d| ((d.file, d.node), d.cycle().to_vec()));
    let cycles: Vec<((u32, t::NodeId), Vec<fuel::Shape>)> = cycles.collect();
    let bodies_of = |shapes: &[fuel::Shape]| -> Vec<String> {
        shapes.iter().map(|s| fuel::body_name(&s.path)).collect()
    };
    let cycle_bodies: Vec<Vec<String>> = cycles.iter().map(|(_, s)| bodies_of(s)).collect();
    let names = ready.iter().map(|d| d.name.as_str());
    let pending_names = pending.iter().zip(&functionals);
    let names = names.chain(pending_names.map(|(d, f)| f.as_deref().unwrap_or(&d.name)));
    for (name, uses) in names.zip(uses) {
        items.push(order::Item::new([name], uses));
    }
    // the search program has the library's definitions, not these
    let relations = k.view().relations(|p| laws::relations(st, p, ready.iter()));
    laws::order_after_laws(&mut items, &relations);
    // a decider brings its proof and its lemmas, all admitted at its turn
    let read: Vec<_> = deciders.iter().map(|d| d.uses(env)).collect();
    for (d, uses) in deciders.iter().zip(&read) {
        let uses = uses.iter().map(String::as_str).collect();
        items.push(order::Item::new([d.name.as_str()], uses));
    }
    for (d, names) in propositions.iter().zip(&names_of) {
        items.push(order::Item::new(names.iter().map(String::as_str), d.uses()));
    }
    for group in &waiting {
        // a term names a snapshot type by its struct, enum or union
        let of =
            |i: &proverb_core::proof_kernel::Inductive| c::snaps::declared_as(&p.snaps, &i.name);
        let names = group.iter().map(|i| i.name.as_str());
        let names = names.chain(group.iter().filter_map(of).map(|d| d.name.as_str()));
        let uses = group.iter().flat_map(inductive_uses).collect();
        items.push(order::Item::new(names, uses));
    }
    for d in &sizes {
        let uses = d.uses.iter().map(String::as_str).collect();
        items.push(order::Item::new(d.names.iter().map(String::as_str), uses));
    }
    for ((_, shapes), bodies) in cycles.iter().zip(&cycle_bodies) {
        let uses = bodies.iter().map(String::as_str).collect();
        let names = shapes.iter().map(|s| s.path.as_str());
        items.push(order::Item::new(names, uses));
    }
    let size_names = sizes
        .iter()
        .flat_map(|d| d.names.iter().map(String::as_str));
    let size_names: BTreeSet<&str> = size_names.collect();
    for item in &mut items {
        item.uses = owned(mem::take(&mut item.uses), &owners, &size_names);
        item.names.iter().for_each(|name| {
            item.uses.remove(name);
        });
    }
    // Those whose proofs are searched for are taken in rounds, all that can
    // be found side by side at once.
    let searched = ready.len()..ready.len() + pending.len();
    let steps = order::steps(&items, ready.len(), |i| searched.contains(&i));
    drop(items);
    // The pending definitions, those that can be filled first at the end.
    let parallel = proverb_work::workers(threads) > 1;
    let mut unfilled_yet: Vec<_> = steps
        .iter()
        .filter_map(|s| Some((s.after, s.item.checked_sub(ready.len())?)))
        .filter(|&(_, slot)| slot < pending.len())
        .collect();
    unfilled_yet.sort_by_key(|&(after, _)| std::cmp::Reverse(after));
    let mut ahead: Vec<Option<(Vec<Certified>, Option<c::TmTree>)>> =
        pending.iter().map(|_| None).collect();
    let mut tried = vec![false; pending.len()];
    // the filled body of each fn whose decider is written from it
    let mut bodies: BTreeMap<String, c::TmTree> = BTreeMap::new();
    let first_decider = ready.len() + pending.len();
    let first_declared = first_decider + deciders.len();
    // Each declaration says which definition it is admitted after, so that
    // the checker can start from the logic admitted here.
    let mut places = Places::after(
        base.program,
        propositions
            .iter()
            .flat_map(|d| d.uses())
            .chain(waiting.iter().flatten().flat_map(inductive_uses))
            .collect(),
    );
    let mut placed = 0;
    // One that waits is declared again where it is admitted.
    p.inductives.make_mut().retain(|i| !late.contains(&i.name));
    let mut waiting: Vec<_> = waiting.into_iter().map(Some).collect();
    let first_size = first_declared + propositions.len() + waiting.len();
    let first_cycle = first_size + sizes.len();
    for (turn, step) in steps.iter().enumerate() {
        let i = step.item;
        if let Some(i) = i.checked_sub(first_cycle) {
            let (at, shapes) = &cycles[i];
            let value = |body: &String| {
                let mut all = p.definitions.iter().rev();
                let d = all.find(|d| d.name == *body).expect("admitted before");
                c::tree::embed(&d.value)
            };
            let values: Vec<_> = cycle_bodies[i].iter().map(value).collect();
            let mut made = vec![];
            admit_recursion(st, &mut k, env, sources, *at, shapes, &values, &mut made)?;
            p.definitions.extend(made);
            continue;
        }
        if let Some(d) = i.checked_sub(first_size).map(|i| &sizes[i]) {
            let first = &d.group[0].name;
            let rec = format!("{first}.rec");
            let stored = |name: &str| env.size_functions(name);
            let level_params = k.view().level_params_of(first);
            let made = sizes::definitions(st, &d.group, &stored, level_params, |st, u| {
                k.view().recursor_type(st, &rec, u)
            });
            let refused = |name: &str, error| sources.not_admitted(name, error, None);
            let made =
                made.map_err(|why| refused(first, c::kernel::Unadmitted::snapshot(first, why)))?;
            for d in made {
                k.admit_definition_located(st, d.clone())
                    .map_err(|error| refused(&d.name, error))?;
                p.definitions.push(d);
            }
            continue;
        }
        if i < ready.len() {
            let d = ready.get(i).unwrap();
            k.admit_definition_located(st, d.clone())
                .map_err(|error| sources.not_admitted(&d.name, error, None))?;
            p.definitions.set_from(p.definitions.len(), ready, i);
            continue;
        }
        if i >= first_declared {
            let i = i - first_declared;
            for d in p.definitions.iter_after(placed) {
                places.define(&d.name);
            }
            placed = p.definitions.len();
            let Some(d) = propositions.get(i) else {
                let mut group = waiting[i - propositions.len()].take().unwrap();
                places.declare(&mut group);
                k.admit_group(st, group.clone())
                    .map_err(|error| sources.not_admitted(&group[0].name, error, None))?;
                for ind in &group {
                    let made = match c::snaps::declared_as(&p.snaps, &ind.name) {
                        Some(d) => snaps::definitions(st, k.view(), d, search.types()),
                        None if has_cases(ind) => {
                            let rec = format!("{}.rec", ind.name);
                            c::snaps::logical_cases(st, ind, |st, u| {
                                k.view().recursor_type(st, &rec, u)
                            })
                        }
                        None => continue,
                    };
                    let made = made.map_err(|why| {
                        sources.not_admitted(
                            &ind.name,
                            c::kernel::Unadmitted::snapshot(&ind.name, why),
                            None,
                        )
                    })?;
                    for d in made {
                        k.admit_definition_located(st, d.clone())
                            .map_err(|error| sources.not_admitted(&d.name, error, None))?;
                        p.definitions.push(d);
                    }
                }
                p.inductives.extend(group);
                continue;
            };
            let at = Some((d.file, d.node));
            let declared = d.filled(k.view(), st, env.type_decls())?;
            let Some((cases, with)) = props::derived(&declared) else {
                return unsupported(d.node, "a proposition of this form");
            };
            let mut admit = |st: &mut Store, mut i: proverb_core::proof_kernel::Inductive| {
                places.declare(std::slice::from_mut(&mut i));
                k.admit_inductive(st, i.clone())
                    .map_err(|error| sources.not_admitted(&i.name, error, at))?;
                p.inductives.push(i);
                Ok(())
            };
            admit(st, declared)?;
            let mut definitions = vec![cases];
            if let Some((with, rest)) = with {
                admit(st, with)?;
                definitions.extend(rest);
            }
            for def in definitions {
                k.admit_definition_located(st, def.clone())
                    .map_err(|error| sources.not_admitted(&def.name, error, at))?;
                p.definitions.push(def);
            }
            continue;
        }
        if i >= first_decider {
            let d = &deciders[i - first_decider];
            admit_decider(
                st,
                p,
                &mut k,
                env,
                sources,
                d,
                bodies.get(&d.of),
                &mut computes,
            )?;
            continue;
        }
        let slot = i - ready.len();
        // Every definition that uses only what is admitted by now can be
        // filled and checked on its own, so the workers take them all. One
        // worker does the same: which lemmas a search knows of must not
        // depend on the number of threads.
        if !tried[slot] {
            let from = unfilled_yet.partition_point(|&(after, _)| after > turn);
            let batch = unfilled_yet.split_off(from);
            for &(_, slot) in &batch {
                tried[slot] = true;
            }
            if batch.len() > 1 {
                let shared = k.shared();
                let found = holes::each(
                    st,
                    threads,
                    batch.len(),
                    |st| {
                        let k = shared.admission();
                        move || (k(), Store::over_sealed(st))
                    },
                    |(k, st), i| {
                        let job = &pending[batch[i].1];
                        let Filled { value, marked } = fill_value(k, st, env, sources, job).ok()?;
                        let made: Option<Vec<_>> = k.trial(|k| {
                            let made = admit_filled(k, st, env, sources, job, value);
                            made.ok()?.iter().map(|d| k.certified(&d.name)).collect()
                        });
                        Some((made?, marked))
                    },
                );
                drop(shared);
                for ((_, slot), found) in batch.into_iter().zip(found) {
                    ahead[slot] = found;
                }
            }
        }
        // They still become visible one definition at a time, in order. One
        // no worker finished is done again here, for its error.
        let job = &pending[slot];
        let marked = match ahead[slot].take() {
            Some((made, marked)) => {
                for d in made {
                    k.admit_certified(st, &d).map_err(|error| {
                        sources.not_admitted(&job.name, error, Some((job.file, job.node)))
                    })?;
                    p.definitions.push(d.definition().clone());
                }
                marked
            }
            None => {
                let Filled { value, marked } = fill_value(&k, st, env, sources, job)?;
                let made = admit_filled(&mut k, st, env, sources, job, value)?;
                p.definitions.extend(made);
                marked
            }
        };
        if let Some(marked) = marked {
            bodies.insert(job.name.clone(), marked);
        }
    }
    // Then the contracts, with every definition admitted.
    let sigs = functions(st, p)?;
    let logic = k.logic();
    let mut k = k.finish();
    let fns = &p.fns;
    let find = |k: &mut c::kernel::Kernel<'_>, st: &mut Store, i: usize| {
        let (_, sig) = &fns[sigs[i].slot];
        k.rescope(sig.type_params.clone());
        fill_sig(k, st, sig)
    };
    let found = if parallel && sigs.len() > 1 {
        let shared = k.shared();
        let fork = |st| {
            let k = shared.worker();
            move || (k(), Store::over_sealed(st))
        };
        holes::each(st, threads, sigs.len(), fork, |(k, st), i| find(k, st, i))
    } else {
        (0..sigs.len()).map(|i| find(&mut k, st, i)).collect()
    };
    for (PendingSig { slot, file, holes }, found) in sigs.into_iter().zip(found) {
        let node = holes.first().map(|h| h.node).unwrap_or(t::NodeId(0));
        let found = found.map_err(|e| {
            let form = "a contract whose proofs stand under this form";
            unfilled(e, file, node, &holes, form)
        })?;
        let (_, sig) = &mut p.fns[slot];
        let entries = sig.needs.iter_mut().map(|q| &mut q.ty);
        let entries = entries.chain(sig.gives.iter_mut().map(|(_, a)| a));
        for (entry, filled) in entries.zip(found) {
            if let (c::LogicalTy::Ty { r#type }, Some(filled)) = (entry, filled) {
                *r#type = c::tree::id(st, &filled);
            }
        }
    }
    Ok(logic)
}

/// The value of a pending definition, no proof in it left open.
struct Filled {
    value: c::terms::TmId,
    /// The value with its marks, for a fn whose decider is written from it.
    marked: Option<c::TmTree>,
}

/// The value of the pending definition, with the proofs it leaves to the
/// search.
fn fill_value(
    k: &c::kernel::Admission<'_>,
    st: &mut Store,
    env: &Env,
    sources: &Sources,
    pending: &Pending,
) -> R<Filled> {
    let Pending {
        name,
        file,
        node: decl,
        def,
    } = pending;
    let node = def.holes.first().map(|h| h.node).unwrap_or(*decl);
    // the marks go with the proofs found, for the fn's decider
    let decided = env.decidable.contains(name).then_some(());
    let marked = decided.and(def.marked.as_deref());
    let levels = env.function_slots(name).len() as u32;
    let scoped = (levels != 0).then(|| k.view().under_definition(levels));
    let view = scoped.as_ref().unwrap_or(k.view());
    let filled = match marked {
        Some(marked) => {
            let value = c::tree::id(st, marked);
            holes::fill_marked(view, st, value, &def.parameters)
        }
        None => {
            let value = (def.value.intern(st)).expect("a built term fits the store");
            holes::fill(view, st, c::terms::TmId(value), &def.parameters)
        }
    };
    let value = filled.map_err(|e| {
        if let holes::Unfilled::Unproved { l, .. } = &e
            && let Some(failed) = holes::misstated(k.view(), st, env.type_decls(), l)
            && let Some(error) = sources.failed_annotation(name, &failed)
        {
            return error;
        }
        let form = "a logic fn whose proofs stand under this form";
        unfilled(e, *file, node, &def.holes, form)
    })?;
    if marked.is_none() {
        return Ok(Filled {
            value,
            marked: None,
        });
    }
    let marked = c::tree::tree(st, value);
    let value = c::tree::id(st, &deciding::plain(&marked));
    Ok(Filled {
        value,
        marked: Some(marked),
    })
}

/// Admit the pending definition at `value`, its value with no proof left
/// open, with what comes with it, such as the equation of a recursive logic
/// fn. The answer is each definition admitted, in order.
fn admit_filled(
    k: &mut c::kernel::Admission<'_>,
    st: &mut Store,
    env: &Env,
    sources: &Sources,
    pending: &Pending,
    value: c::terms::TmId,
) -> R<Vec<proverb_core::proof_kernel::Definition>> {
    let mut made = vec![];
    let Pending {
        name,
        file,
        node: decl,
        def,
    } = pending;
    let (file, decl) = (*file, *decl);
    let node = def.holes.first().map(|h| h.node).unwrap_or(decl);
    let refused = |_| unsupported(node, "a logic fn the proof checker does not represent");
    let value = c::kernel::lower_closed_at(st, env.type_decls(), value).or_else(refused)?;
    if let Some(shape) = &def.fuel {
        let at = (file, decl);
        if shape.group.len() > 1 {
            // the fn itself is defined once each fn of its cycle has this
            admit_functional(st, k, env, sources, at, shape, value, &mut made)?;
            return Ok(made);
        }
        let equation = admit_measured(st, k, env, sources, at, shape, value, &mut made)?;
        if shape.own().level == 1 {
            // The standard library's power (language item
            // `logic.pow`): its recursion equations, from its equation,
            // and from them `pow(2, n) = pow2(n)` ([`pow2_lemma`]), by
            // which the search moves between the library's statements
            // and Core's shifts, stated with the prelude's `pow2`.
            if env.pow_fn.as_deref() == Some(name.as_str()) {
                let named = equation.then(|| pow_equations(name)).and_then(|ds| {
                    ds.into_iter()
                        .map(|(n, ty, v)| {
                            let d = proverb_core::proof_kernel::Definition {
                                level_params: 0,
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
                        made.extend(ds);
                    }
                    None => {
                        return Err(Unsupported {
                            node,
                            construct: "a power whose recursion equations are not shown".into(),
                            internal: false,
                            file: None,
                            diagnostic: None,
                        });
                    }
                }
            }
        }
        return Ok(made);
    }
    let d = proverb_core::proof_kernel::Definition {
        level_params: env.function_slots(name).len() as u32,
        r#type: def.ty.lowered(st, env.type_decls()).or_else(refused)?,
        value,
        name: name.clone(),
        opaque_body: def.opaque,
    };
    // a decider is proved by the equation of its fn
    let ds = match def.opaque && env.source_logic.get(&d.name) == Some(&true) {
        true => def
            .with_equation(env, &d)
            .or_else(|_| unsupported(decl, "the equation of this logic fn"))?,
        false => vec![d],
    };
    for d in ds {
        k.admit_definition_located(st, d.clone())
            .map_err(|error| sources.not_admitted(&d.name, error, Some((file, decl))))?;
        made.push(d);
    }
    Ok(made)
}

/// Admits a logic fn with a measure that is in no cycle with others
/// (`logic.fn.total`), whose functional is `functional`: `f.body`, `f.fuel`,
/// `f`, then the equation `f.unfold`. Gives whether it has that equation.
#[allow(clippy::too_many_arguments)]
fn admit_measured(
    st: &mut Store,
    k: &mut c::kernel::Admission<'_>,
    env: &Env,
    sources: &Sources,
    at: (u32, t::NodeId),
    shape: &fuel::Fuel,
    functional: SharedTerm,
    made: &mut Vec<proverb_core::proof_kernel::Definition>,
) -> R<bool> {
    let body = c::tree::embed(&functional);
    admit_functional(st, k, env, sources, at, shape, functional, made)?;
    admit_recursion(st, k, env, sources, at, &shape.group, &[body], made)
}

/// A definition that the recursion of a logic fn at `at` is made of.
fn fuel_definition(
    st: &mut Store,
    env: &Env,
    at: (u32, t::NodeId),
    d: &fuel::Def,
) -> R<proverb_core::proof_kernel::Definition> {
    let mut lower = |t: &c::TmTree| {
        c::tree::lower_closed_at(st, env.type_decls(), t)
            .or_else(|_| unsupported(at.1, "a logic fn the proof checker does not represent"))
    };
    Ok(proverb_core::proof_kernel::Definition {
        level_params: 0,
        name: d.name.clone(),
        r#type: lower(&d.ty)?,
        value: lower(&d.value)?,
        opaque_body: false,
    })
}

/// Admits `f.body`, the functional of a logic fn with a measure, and adds it
/// to `made`.
#[allow(clippy::too_many_arguments)]
fn admit_functional(
    st: &mut Store,
    k: &mut c::kernel::Admission<'_>,
    env: &Env,
    sources: &Sources,
    at: (u32, t::NodeId),
    shape: &fuel::Fuel,
    functional: SharedTerm,
    made: &mut Vec<proverb_core::proof_kernel::Definition>,
) -> R<()> {
    let name = &shape.own().path;
    let ty = c::tree::lower_closed_at(st, env.type_decls(), &fuel::body_type(shape))
        .or_else(|_| unsupported(at.1, "a logic fn the proof checker does not represent"))?;
    let d = proverb_core::proof_kernel::Definition {
        level_params: 0,
        name: fuel::body_name(name),
        r#type: ty,
        value: functional,
        opaque_body: false,
    };
    k.admit_definition_located(st, d.clone())
        .map_err(|error| sources.not_admitted(name, error, Some(at)))?;
    made.push(d);
    Ok(())
}

/// Admits the recursion that defines the logic fns `shapes`, whose
/// functionals, `functionals`, are admitted, then each fn, then their
/// equations. Gives whether they have those: where a congruence does not pass
/// the body of one they are left without, and `unfold!` of them then finds no
/// proof. Adds each definition admitted to `made`, in order.
#[allow(clippy::too_many_arguments)]
fn admit_recursion(
    st: &mut Store,
    k: &mut c::kernel::Admission<'_>,
    env: &Env,
    sources: &Sources,
    at: (u32, t::NodeId),
    shapes: &[fuel::Shape],
    functionals: &[c::TmTree],
    made: &mut Vec<proverb_core::proof_kernel::Definition>,
) -> R<bool> {
    for d in fuel::definitions(shapes) {
        let d = fuel_definition(st, env, at, &d)?;
        k.admit_definition_located(st, d.clone())
            .map_err(|error| sources.not_admitted(&shapes[0].path, error, Some(at)))?;
        made.push(d);
    }
    if shapes.iter().all(|shape| shape.level != 1) {
        return Ok(false);
    }
    let Ok(theorems) = fuel::equations(k.view(), st, shapes, functionals) else {
        return Ok(false);
    };
    for t in theorems {
        let d = fuel_definition(st, env, at, &t)?;
        if k.admit_definition(st, d.clone()).is_err() {
            return Ok(false);
        }
        made.push(d);
    }
    Ok(true)
}

/// Admits the decider `d` of a logic fn, and the lemmas by which the search
/// reads it (`logic.decide.fn`). `body` is the fn's own as filled.
#[allow(clippy::too_many_arguments)]
fn admit_decider(
    st: &mut Store,
    p: &mut c::Program,
    k: &mut c::kernel::Admission<'_>,
    env: &Env,
    sources: &Sources,
    d: &PendingDecider,
    body: Option<&c::TmTree>,
    computes: &mut computes::Computes<'_>,
) -> R<()> {
    let at = (d.file, d.node);
    let equation = "the decider of a logic fn with this body";
    let lower = |st: &mut Store, t: &c::TmTree| {
        c::tree::lower_closed_at(st, env.type_decls(), t)
            .or_else(|_| unsupported(d.node, "a decider the proof checker does not represent"))
    };
    let definition = |st: &mut Store, (name, ty, value): &declared::Definition, opaque_body| {
        Ok(proverb_core::proof_kernel::Definition {
            level_params: 0,
            name: name.clone(),
            r#type: lower(st, ty)?,
            value: lower(st, value)?,
            opaque_body,
        })
    };
    let made = d.write(env, body)?;
    if let Some(way) = computes.classical(made.bool()) {
        // what a proof states is a call of the decider, the first on the way
        let (node, name, way) = match (&d.by, way.as_slice()) {
            (Some((_, node, _)), [called, way @ ..]) => (*node, called, way),
            _ => (d.node, &d.name, way.as_slice()),
        };
        return Err(does_not_compute((d.file, node), name, way));
    }
    let (mut ds, proved) = match made {
        declared::Decides::Plain { decider, proved } => {
            let of = &env.logic_fns[&d.of];
            let decider = definition(st, &decider, of.opaque)?;
            let whole = (d.by.is_none() && of.recursive).then_some(of.level);
            let ds = match of.opaque {
                true => declared::with_equation(&decider, whole)
                    .or_else(|_| unsupported(d.node, equation))?,
                false => vec![decider],
            };
            (ds, proved)
        }
        declared::Decides::Measured {
            decider,
            ok,
            proved,
        } => {
            let ((name, shape, functional), (ok, ok_shape, proof)) = (*decider, *ok);
            // `ok` is proved from the equations of both fns, and a fn may be
            // without one
            if k.view().statement(st, &fuel::unfold_name(&d.of)).is_none() {
                return unsupported(d.node, equation);
            }
            let mut made = vec![];
            for (name, shape, value) in [(&name, &shape, &functional), (&ok, &ok_shape, &proof)] {
                let value = lower(st, value)?;
                let whole = admit_measured(st, k, env, sources, at, shape, value, &mut made)?;
                // the proof reads the decider by its equation
                if !whole && *name == d.name {
                    return unsupported(d.node, equation);
                }
            }
            p.definitions.extend(made);
            (vec![], proved)
        }
    };
    for lemma in &proved {
        ds.push(definition(st, lemma, false)?);
    }
    for d in ds {
        k.admit_definition_located(st, d.clone())
            .map_err(|error| sources.not_admitted(&d.name, error, Some(at)))?;
        p.definitions.push(d);
    }
    Ok(())
}

/// `same` of the implementation of `DecidableEq` that `d` is, where it is
/// written by hand: one that a derive writes calls only those of its fields.
fn written_equality<'e>(env: &'e Env, d: &t::TypedDecl) -> Option<&'e LogicDef> {
    let t::DeclKind::Impl(i) = &d.kind else {
        return None;
    };
    let path = d.path_of(i.r#trait.as_ref()?.r#trait);
    if env.decidable_eq.as_deref() != Some(path) {
        return None;
    }
    let (_, same) = i.members.iter().find(|(name, _)| name == "same")?;
    let def = env.logic_fns.get(d.path_of(*same))?;
    def.derived.is_none().then_some(def)
}

/// The error at a decider whose `bool` uses `classical!` by way of the logic
/// fns `way` (`logic.decide.computes`).
fn does_not_compute((file, node): (u32, t::NodeId), decider: &str, way: &[String]) -> Unsupported {
    let short = |path: &str| deciding::shown(path.rsplit("::").next().unwrap_or(path));
    let decider = short(decider);
    let calls: String = way
        .iter()
        .map(|f| format!("calls `{}`, which ", short(f)))
        .collect();
    Unsupported {
        node,
        construct: "a decider".into(),
        internal: false,
        file: Some(file),
        diagnostic: Some(SourceError {
            file,
            code: crate::codes::NO_DECIDER.0,
            message: SourceMessage::Text(
                format!("`{decider}` does not compute: it {calls}uses `classical!`").into(),
            ),
            help: "Evaluation finds the value of a decider, so it and the logic fns it calls use `decide!` alone. The proof that it decides its proposition may use `classical!`.".into(),
        }),
    }
}

/// The error for a definition or contract with `holes`, one of them not
/// filled. `form` says what is not supported where the walk stopped.
fn unfilled(
    e: holes::Unfilled,
    file: u32,
    node: t::NodeId,
    holes: &[holes::Hole],
    form: &'static str,
) -> Unsupported {
    let error = |node, construct: &'static str, diagnostic, internal| Unsupported {
        node,
        construct: construct.into(),
        diagnostic,
        internal,
        file: None,
    };
    let (id, why) = match e {
        holes::Unfilled::Unproved { id, why, .. } => (id, why),
        holes::Unfilled::Form => return error(node, form, None, false),
    };
    let hole = holes.iter().find(|h| h.id == id);
    let node = hole.map_or(node, |h| h.node);
    let unproved = |why| {
        let e = Unproved {
            file,
            callee: hole.map(|h| h.callee.clone()).unwrap_or_default(),
            below: hole.and_then(|h| h.below.clone()),
            why,
        };
        error(node, "a proof", Some(e.into()), false)
    };
    match why {
        Some(Why::Strategy(e)) => {
            let e = SourceError {
                file,
                code: e.code,
                help: e.help.clone(),
                message: SourceMessage::Unfound(e),
            };
            error(node, "a proof", Some(e), false)
        }
        Some(Why::Broken(what)) => Unsupported {
            construct: String::from(what).into(),
            ..error(node, "", None, true)
        },
        Some(Why::Note(note)) => unproved(Some(note.into())),
        None => unproved(None),
    }
}

/// The natural exponent `W - 1` for a positive width `W = e + 1`.
/// Keep its checked coercion from Int identical to the power equations.
fn predecessor(e: c::TmTree) -> (c::TmTree, c::TmTree, c::TmTree, c::TmTree) {
    use c::tree::{app, apps, c as k, nat};
    let se = app(k("Nat.succ", &[]), e.clone());
    let one_le = apps(
        k("Nat.succ_le_succ", &[]),
        [nat(0), e.clone(), app(k("Nat.zero_le", &[]), e)],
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
    (se, one_le, nonneg, pred)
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
        domain: Arc::new(n()),
        body: Arc::new(body),
    };
    let lam = |body: c::TmTree| c::TmTree::Lam {
        domain: Arc::new(n()),
        body: Arc::new(body),
    };
    let pow = |x: c::TmTree, e: c::TmTree| apps(k(f, &[]), [x, e]);
    let unfold = |x: c::TmTree, e: c::TmTree| apps(k(&fuel::unfold_name(f), &[]), [x, e]);
    let times = |x: c::TmTree, e: c::TmTree| apps(k("Nat.mul", &[]), [x.clone(), pow(x, e)]);
    // Under `b` (#1) and `e` (#0).
    let (se, one_le, nonneg, pred) = predecessor(b(0));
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
        domain: Arc::new(n()),
        body: Arc::new(times(b(2), b(0))),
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
        domain: Arc::new(claim(b(0))),
        body: Arc::new(step_body),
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

/// Where the definitions of a program come from, for the errors found when
/// the proof checker admits them.
struct Sources<'a> {
    /// The file and the declaration of each definition that has no holes.
    sites: &'a BTreeMap<String, (u32, t::NodeId)>,
    /// of the logic fns, each with its place
    origins: &'a [(usize, FnOrigins)],
}

impl Sources<'_> {
    fn origin(&self, name: &str) -> Option<&FnOrigins> {
        let mut origins = self.origins.iter().map(|(_, o)| o);
        origins.find(|o| o.name == name)
    }

    fn failed_annotation(
        &self,
        name: &str,
        failed: &proverb_core::proof_kernel::Term,
    ) -> Option<Unsupported> {
        self.origin(name)?
            .failed_annotation(failed)
            .map(|(e, node)| wrong_proof(e, node))
    }

    /// The proof checker rejected a definition of the logic fn `name`,
    /// declared at `at`. The typer checks every logical type but a proof's
    /// proposition, so a proof of another proposition is the program's
    /// error (`logic.prop`). Anything else is the compiler's fault
    /// (`design/diagnostics.md`), located where known.
    fn not_admitted(
        &self,
        name: &str,
        error: c::kernel::Unadmitted,
        at: Option<(u32, t::NodeId)>,
    ) -> Unsupported {
        use proverb_core::proof_kernel::{FailedBinding, WRONG_PROOF, WRONG_RESULT};
        let c::kernel::Unadmitted { decl, why, binding } = error;
        if let Some(FailedBinding::Leading(_, term) | FailedBinding::Nested(term)) = &binding
            && let Some(error) = self.failed_annotation(name, term)
        {
            return error;
        }
        if why.ends_with(WRONG_RESULT)
            && let Some((error, node)) = self.origin(name).and_then(FnOrigins::rejected_proof)
        {
            return wrong_proof(error, node);
        }
        let at = at.or_else(|| self.sites.get(name).copied());
        if let Some((file, node)) = at
            && (why.ends_with(WRONG_PROOF) || why.ends_with(WRONG_RESULT))
        {
            let error = SourceError {
                file,
                code: 312,
                message: SourceMessage::Plain(
                    "a proof in this definition does not prove the proposition it is passed for",
                ),
                help: "Check each proof passed to a call against the proposition its parameter states.".into(),
            };
            return wrong_proof(error, node);
        }
        Unsupported {
            node: at.map_or(t::NodeId(0), |a| a.1),
            construct: format!("the proof checker rejected the definition of `{decl}`: {why}")
                .into(),
            internal: true,
            file: at.map(|a| a.0),
            diagnostic: None,
        }
    }
}

/// `error`, a proof that is not of what it should be, at `node`.
fn wrong_proof(error: SourceError, node: t::NodeId) -> Unsupported {
    Unsupported {
        node,
        construct: "a proof".into(),
        internal: false,
        file: Some(error.file),
        diagnostic: Some(error),
    }
}

/// Fill the holes of a function's contract (`elab.hole`), with its type
/// parameters in the kernel's scope: each `needs` entry's proposition is
/// read with the
/// logical parameters and the parameters' snapshots as locals, and the
/// entries before it as facts; each `gives` entry's also with every
/// `needs` entry, the result and each `&mut` parameter's final value,
/// except in an accessor's entry that names no final value.
/// The answer has each entry of `needs`, then of `gives`, that had holes.
fn fill_sig(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    sig: &c::FnSig,
) -> Result<Vec<Option<c::TmTree>>, holes::Unfilled> {
    let mut l: Vec<(String, c::LogicalTy)> = sig.generic.clone();
    for (x, (_, ty)) in &sig.params {
        l.push((x.clone(), k.snap(st, ty)));
    }
    let mut out = vec![];
    let mut fill = |st: &mut Store, l: &mut Vec<_>, x: &str, a: &c::LogicalTy| {
        let mut a = a.clone();
        let mut found = None;
        if let c::LogicalTy::Ty { r#type } = &mut a
            && st.info(r#type.0).has_hole()
        {
            *r#type = holes::fill_in(k, st, l, *r#type)?;
            found = Some(c::tree::tree(st, *r#type));
        }
        out.push(found);
        l.push((x.to_owned(), a));
        Ok(())
    };
    for q in &sig.needs {
        fill(st, &mut l, &q.name, &q.ty)?;
    }
    match &sig.ret {
        c::FnResult::Owned { ty } => l.push((sig.result.clone(), k.snap(st, ty))),
        // Returned places have the value they are lent with and a final one.
        c::FnResult::Places { components } => {
            let ty = match components.as_slice() {
                [(_, ty)] => ty.clone(),
                _ => c::Ty::tuple(components.iter().map(|(_, ty)| ty.clone()).collect()),
            };
            let snap = k.snap(st, &ty);
            l.push((sig.result.clone(), snap.clone()));
            l.push((c::kernel::final_name(&sig.result), snap));
        }
    }
    for (x, (m, ty)) in &sig.params {
        if *m == c::Mode::Mut {
            l.push((c::kernel::final_name(x), k.snap(st, ty)));
        }
    }
    // The caller of an accessor learns an entry about a final value only
    // when the loan ends (`fn.accessor.yield`). A proof inside an entry it
    // learns at once must therefore not rest on such a value or entry.
    let accessor = matches!(sig.ret, c::FnResult::Places { .. });
    let mut at_once = l.clone();
    at_once.retain(|(x, _)| !c::kernel::is_final(x));
    for (x, a) in &sig.gives {
        if accessor && !k.mentions_final(st, a) {
            fill(st, &mut at_once, x, a)?;
            l.extend(at_once.last().cloned());
        } else {
            fill(st, &mut l, x, a)?;
        }
    }
    Ok(out)
}

/// The names that each of `ready`, then of `pending`, uses in its type and
/// its value. A library has thousands of them, each read on its own.
fn definition_uses<'a>(
    ready: &'a Definitions,
    pending: &'a [Pending],
    threads: usize,
) -> Vec<BTreeSet<&'a str>> {
    proverb_work::map_items(ready.len() + pending.len(), threads, |i| {
        let (mut uses, value) = match ready.get(i) {
            Some(d) => (d.r#type.constants(), d.value.constants()),
            None => {
                let def = &pending[i - ready.len()].def;
                (def.ty.constants(), def.value.constants())
            }
        };
        uses.extend(value);
        uses
    })
}

/// A definition's name and where it is written.
type Dependent<'a> = (&'a str, Option<(u32, t::NodeId)>);

/// A logical definition that depends on itself through other definitions
/// (`core.check.generic-logic`, `logic.fn.total`; owner decision 3, P0326):
/// a trait member's implementation
/// that, through a helper or another trait's member at some type, needs
/// that same implementation, can never be admitted. Reported at the first
/// such definition written, with the chain of definitions it uses until
/// it comes back. A definition whose own strategy names or runs it is one
/// (`logic.strategy.names`), and so is one that uses itself otherwise than by
/// recursion.
fn logical_cycles(
    st: &Store,
    env: &Env,
    p: &c::Program,
    open: &Open<'_>,
    sites: &BTreeMap<String, (u32, t::NodeId)>,
) -> R<()> {
    let Open {
        pending,
        uses,
        deciders,
        propositions,
        ..
    } = open;
    // each definition of this batch and where it is written
    let mut defs: Vec<Dependent<'_>> = vec![];
    for d in p.definitions.iter() {
        defs.push((d.name.as_str(), sites.get(&d.name).copied()));
    }
    for d in pending.iter() {
        defs.push((d.name.as_str(), Some((d.file, d.node))));
    }
    // what those that `uses` does not cover use
    let decided: Vec<_> = deciders.iter().map(|d| d.uses(env)).collect();
    let mut others: Vec<BTreeSet<&str>> = vec![];
    for (d, uses) in deciders.iter().zip(&decided) {
        defs.push((d.name.as_str(), Some((d.file, d.node))));
        others.push(uses.iter().map(String::as_str).collect());
    }
    let first_proposition = defs.len();
    for d in propositions {
        defs.push((d.name.as_str(), Some((d.file, d.node))));
        others.push(d.uses());
    }
    // what a declaration brings beside itself is it
    let brought: Vec<(String, usize)> = propositions
        .iter()
        .enumerate()
        .flat_map(|(i, d)| {
            d.names()
                .into_iter()
                .map(move |x| (x, first_proposition + i))
        })
        .collect();
    let mut index: BTreeMap<&str, usize> = defs.iter().enumerate().map(|(i, d)| (d.0, i)).collect();
    index.extend(brought.iter().map(|(x, i)| (x.as_str(), *i)));
    // The fns that are defined by one recursion are the first of them: its
    // terms name no other by a call (`logic.fn.total.group`).
    let first_pending = p.definitions.len();
    let mut cycles: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for d in pending.iter().filter(|d| !d.cycle().is_empty()) {
        let member = |s: &fuel::Shape| index.get(s.path.as_str()).copied();
        let members: Vec<usize> = d.cycle().iter().filter_map(member).collect();
        cycles.insert(members[0], members);
    }
    for (&first, members) in &cycles {
        for &i in members {
            index.insert(defs[i].0, first);
        }
    }
    let mut edges: Vec<Vec<usize>> = uses
        .iter()
        .chain(&others)
        .map(|used| used.iter().filter_map(|u| index.get(u).copied()).collect())
        .collect();
    // the definitions of this batch that the strategies in one name or run
    let asked = |i: usize| -> Vec<usize> {
        let d = i.checked_sub(p.definitions.len());
        let d = d.and_then(|i| pending.get(i)).into_iter();
        d.flat_map(|d| [&d.def.ty, &d.def.value])
            .flat_map(holes::requested)
            .filter_map(|x| index.get(x.as_str()).copied())
            .collect()
    };
    for (i, uses) in edges.iter_mut().enumerate() {
        uses.extend(asked(i).into_iter().filter(|&used| used == i));
    }
    for (&first, members) in &cycles {
        for &i in members.iter().filter(|&&i| i != first) {
            let uses = mem::take(&mut edges[i]);
            edges[first].extend(uses);
        }
    }
    // Most batches have no cycle, and a search from each definition would
    // walk all that it uses.
    let cyclic = proverb_work::graph::on_cycle(&edges);
    // the shortest way back to `from`, by breadth-first search
    let back_to = |from: usize| -> Option<Vec<usize>> {
        let mut prev = vec![None; defs.len()];
        let mut queue = std::collections::VecDeque::from([from]);
        while let Some(i) = queue.pop_front() {
            for &j in &edges[i] {
                if j == from {
                    let mut path = vec![i];
                    let mut k = i;
                    while let Some(q) = prev[k] {
                        path.push(q);
                        k = q;
                    }
                    path.reverse();
                    return Some(path);
                }
                if prev[j].is_none() && j != from {
                    prev[j] = Some(i);
                    queue.push_back(j);
                }
            }
        }
        None
    };
    // the first one written that is on a cycle
    let mut on_cycle: Vec<(u32, t::NodeId, Vec<usize>)> = vec![];
    for (i, (_, site)) in defs.iter().enumerate() {
        if cyclic[i]
            && let Some((file, node)) = site
            && let Some(path) = back_to(i)
        {
            on_cycle.push((*file, *node, path));
        }
    }
    let Some((file, node, mut path)) = on_cycle.into_iter().min_by_key(|(f, n, _)| (*f, n.0))
    else {
        return Ok(());
    };
    if let Some(members) = path.iter().find_map(|i| cycles.get(i)) {
        let of = |i: usize| &pending[i - first_pending];
        let names: Vec<String> = members.iter().map(|&i| defs[i].0.to_string()).collect();
        for &i in members {
            if let Some(other) = cycles::in_signature(env, defs[i].0, &names) {
                let at = (of(i).file, of(i).node);
                let n = names.len();
                return Err(cycles::signature_names(env, at, defs[i].0, &other, n));
            }
        }
    }
    let declared = path.iter().any(|&i| i >= first_proposition);
    let by_strategy = path
        .iter()
        .any(|&i| asked(i).iter().any(|i| path.contains(i)));
    // a measure allows calls, not a proof by a fact that is being proved
    if !by_strategy && let Some(error) = cycles::lacks_measure(env, p, st, &path, &defs) {
        return Err(error);
    }
    // a fn, its equation and the proofs in its signature are written at one
    // place: one step of the chain
    let place = |i: usize| defs[i].1.ok_or(defs[i].0);
    let start = path.iter().position(|&i| !defs[i].0.starts_with('$'));
    path.rotate_left(start.unwrap_or(0));
    path.dedup_by_key(|i| place(*i));
    if path.len() > 1 && path.last().map(|&i| place(i)) == Some(place(path[0])) {
        path.pop();
    }
    let names: Vec<String> = path
        .iter()
        .map(|&i| readable(st, p, holes::signature_of(defs[i].0)))
        .collect();
    // A declared proposition is declared from what its conditions use
    // (`logic.prop.decl.mutual`).
    if declared && names.len() > 1 {
        let short: Vec<String> = names
            .iter()
            .map(|n| format!("`{}`", n.rsplit("::").next().unwrap_or(n)))
            .collect();
        let (last, first) = short.split_last().expect("a cycle");
        return Err(Unsupported {
            node,
            construct: "propositions declared in terms of each other".into(),
            internal: false,
            file: Some(file),
            diagnostic: Some(SourceError {
                file,
                code: crate::codes::RECURSIVE_PROP.0,
                message: SourceMessage::Text(
                    format!(
                        "{} and {last} are declared in terms of each other",
                        first.join(", ")
                    )
                    .into(),
                ),
                help: "Declare one proposition with a parameter that says which of them it states."
                    .into(),
            }),
        });
    }
    let chain = names
        .iter()
        .skip(2)
        .map(|n| format!(", which uses `{n}`"))
        .collect::<String>();
    let (message, help) = match path.as_slice() {
        [i] => {
            let path = holes::signature_of(defs[*i].0);
            let name = path.rsplit("::").next().unwrap_or(path);
            let help = if by_strategy {
                format!(
                    "The strategy of a proof in `{name}` names `{name}` or runs it, and `{name}` is checked only once its proofs are found. Name what the proof needs in its place, or call `{name}` in the proof if it is recursive."
                )
            } else {
                let mut result = env.logic_fns.get(path).map(|d| -> &c::TmTree { &d.ty });
                while let Some(c::TmTree::Pi { body, .. }) = result {
                    result = Some(body);
                }
                // only a `bool` decides anything (`logic.decide.itself`)
                let decides = match result == Some(&c::tree::bool_ty()) {
                    true => format!(" `decide!` of what `{name}` decides is a use of `{name}`."),
                    false => String::new(),
                };
                format!(
                    "`{name}` can use itself only by a call on a smaller part of a parameter, or with a smaller measure.{decides}"
                )
            };
            let message = format!("`{name}` depends on itself");
            (SourceMessage::Text(message.into()), help)
        }
        _ => (
            SourceMessage::Plain(
                "this logical definition depends on itself through the definitions it uses",
            ),
            format!(
                "`{}` uses `{}`{chain}, which uses `{}` again. Prove one of them without the others, or override the default that closes the cycle.",
                names[0], names[1], names[0]
            ),
        ),
    };
    Err(Unsupported {
        node,
        construct: "a proof".into(),
        internal: false,
        file: Some(file),
        diagnostic: Some(SourceError {
            file,
            code: crate::codes::LOGICAL_CYCLE.0,
            message,
            help,
        }),
    })
}

/// A logical definition's name as written: a trait member's
/// implementation as `<T as Trait>::member`, any other without its
/// package.
fn readable(st: &Store, p: &c::Program, name: &str) -> String {
    let short = |path: &str| path.rsplit("::").next().unwrap_or(path).to_string();
    let member = short(name);
    for i in p.impls.iter() {
        let witness = c::tree::tree(st, i.witness);
        if witness.constants().contains(name) {
            // the type's paths without their modules
            let ty = shorten_paths(&c::print::ty(st, &i.ty));
            return format!("<{ty} as {}>::{member}", short(&i.r#trait));
        }
    }
    deciding::shown(name.split_once("::").map_or(name, |(_, rest)| rest))
}

/// Each `a::b::C` in `text` as `C`.
fn shorten_paths(text: &str) -> String {
    let mut out = String::new();
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        out.push_str(word.rsplit("::").next().unwrap_or(word));
        word.clear();
    };
    for ch in text.chars() {
        if ch.is_alphanumeric() || ch == '_' || ch == ':' {
            word.push(ch);
        } else {
            flush(&mut word, &mut out);
            out.push(ch);
        }
    }
    flush(&mut word, &mut out);
    out
}

/// The program's logical declarations and definitions, each after what it
/// uses, in source order otherwise. Core admits its inductive declarations
/// before its definitions, except that a declared proposition whose
/// conditions use a definition follows it (`core.decl.prop`), as does what
/// uses that proposition.
fn in_admission_order(p: &mut c::Program, base: &c::Program) {
    use proverb_core::proof_kernel::{Definition, Inductive};
    enum Item {
        Inductives(Vec<Inductive>),
        Definition(Definition),
    }
    let inductives = mem::take(p.inductives.make_mut());
    let definitions = mem::take(&mut p.definitions).into_vec();
    let owners: BTreeMap<String, String> = inductives
        .iter()
        .flat_map(|i| props::owned(i).map(|x| (x, i.name.clone())))
        .collect();
    let belongs = |x: &str| owners.get(x).cloned().unwrap_or_else(|| x.to_string());
    let own: BTreeSet<String> = inductives
        .iter()
        .map(|i| i.name.clone())
        .chain(definitions.iter().map(|d| d.name.clone()))
        .collect();
    let items: Vec<(Vec<String>, BTreeSet<String>, Item)> = declared_together(inductives)
        .into_iter()
        .map(|group| {
            let used = group.iter().flat_map(inductive_uses).map(belongs).collect();
            let names = group.iter().map(|i| i.name.clone()).collect();
            (names, used, Item::Inductives(group))
        })
        .chain(definitions.into_iter().map(|d| {
            let mut used = d.r#type.constants();
            used.extend(d.value.constants());
            let used = used.into_iter().map(belongs).collect();
            (vec![d.name.clone()], used, Item::Definition(d))
        }))
        .collect();
    let sorted = order::ordered(
        items,
        |(names, ..)| names.iter().map(String::as_str).collect(),
        |(names, used, _)| {
            let others = used.iter().filter(|u| !names.contains(u));
            others.map(String::as_str).collect()
        },
    );
    let mut places = Places::after(
        base,
        sorted
            .iter()
            .filter(|(.., item)| matches!(item, Item::Inductives(_)))
            .flat_map(|(_, used, _)| used.iter().map(String::as_str))
            .filter(|u| !own.contains(*u))
            .collect(),
    );
    for (_, _, item) in sorted {
        match item {
            Item::Definition(d) => {
                places.define(&d.name);
                p.definitions.push(d);
            }
            Item::Inductives(mut group) => {
                places.declare(&mut group);
                p.inductives.extend(group);
            }
        }
    }
}

/// Which definition each inductive declaration follows
/// ([`proverb_core::proof_kernel::Inductive::after`]), as definitions and
/// declarations are added in the order they are admitted.
#[derive(Default)]
struct Places {
    /// The definitions so far.
    names: Vec<String>,
    /// The place in `names` of each definition, and of the definition that
    /// each declaration, its recursor and its constructors follow.
    at: BTreeMap<String, usize>,
}

impl Places {
    /// Those of `base` that `wanted` names.
    fn after<'a>(base: &'a c::Program, mut wanted: BTreeSet<&'a str>) -> Places {
        let mut places = Places::default();
        if wanted.is_empty() {
            return places;
        }
        let follows: Vec<(&proverb_core::proof_kernel::Inductive, &str)> = base
            .inductives
            .iter()
            .filter_map(|i| Some((i, i.after.as_deref()?)))
            .filter(|(i, _)| {
                wanted.contains(i.name.as_str())
                    || c::snaps::owner(&i.name).is_some_and(|n| wanted.contains(n))
                    || props::owned(i).any(|x| wanted.contains(x.as_str()))
            })
            .collect();
        wanted.extend(follows.iter().map(|(_, after)| after));
        for d in base.definitions.iter() {
            if wanted.contains(d.name.as_str()) {
                places.define(&d.name);
            }
        }
        for (i, after) in follows {
            if let Some(&at) = places.at.get(after) {
                places.put(i, at);
            }
        }
        places
    }

    fn define(&mut self, name: &str) {
        self.at.insert(name.to_string(), self.names.len());
        self.names.push(name.to_string());
    }

    /// Place `group`, types that are declared together, after the last
    /// definition that one uses, directly or through another declaration.
    fn declare(&mut self, group: &mut [proverb_core::proof_kernel::Inductive]) {
        let uses = group.iter().flat_map(inductive_uses);
        let last = uses.filter_map(|u| self.at.get(u)).max().copied();
        for i in group {
            i.after = last.map(|at| self.names[at].clone());
            if let Some(at) = last {
                self.put(i, at);
            }
        }
    }

    fn put(&mut self, i: &proverb_core::proof_kernel::Inductive, at: usize) {
        self.at.insert(i.name.clone(), at);
        // terms name a snapshot type by its struct, enum or union
        self.at
            .extend(c::snaps::owner(&i.name).map(|n| (n.to_string(), at)));
        self.at.extend(props::owned(i).map(|x| (x, at)));
    }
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
    if *from == c::Ty::Char || *to == c::Ty::Char {
        let (key, op) = if *to == c::Ty::Char {
            ("char_from", c::Intrinsic::CharFrom)
        } else {
            ("char_code", c::Intrinsic::CharCode)
        };
        return intrinsic_sig(st, key, op, std::slice::from_ref(from), to);
    }
    if matches!(from, c::Ty::Float { .. }) || matches!(to, c::Ty::Float { .. }) {
        return intrinsic_sig(
            st,
            "float_bits",
            c::Intrinsic::FloatBits,
            std::slice::from_ref(from),
            to,
        );
    }
    let mode = |mode| c::Intrinsic::Convert { mode };
    let from = std::slice::from_ref(from);
    match intrinsic_sig(st, "convert.proved", mode(c::OpMode::Proved), from, to) {
        Some(x) => Some(x),
        None => intrinsic_sig(st, "convert", mode(c::OpMode::Wrapping), from, to),
    }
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
    // Two conversions from the same source can have different results.
    if matches!(i, c::Intrinsic::Convert { .. }) {
        name.push_str(".to.");
        name.push_str(&c::print::ty(st, ret));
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
            ty: c::LogicalTy::Ty {
                r#type: c::check::prim_bound(st, i, &named, ret)?,
            },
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
        c_abi: false,
        drop_def: false,
        erased: false,
        intrinsic: Some(i),
        closed: vec![],
        module: None,
    };
    c::check::intrinsic_ok(i, &sig, &mut |_| false, None).then_some((name, sig))
}

/// The Core name of a function's `i`th local, as [`local_names`] names it,
/// read from the locals before it alone.
/// `ty`, `d` binders in, with each variable `names` lists replaced by the
/// bound variable that many binders out (`types.tuple.dependent`): a
/// tuple's element `i` is under a binder for each element before it.
fn bind_ty(st: &mut Store, ty: c::Ty, names: &[(proverb_store::terms::Sym, u32)], d: u32) -> c::Ty {
    if names.is_empty() {
        return ty;
    }
    map_ty_terms(st, ty, d, &mut |st, t, d| {
        proverb_core::chapter13::terms::bind_names(st, t, names, d)
    })
}

/// The type of the logic `a`, of the form `form`.
fn logical_ty(st: &mut Store, a: &c::TmTree, form: c::Form) -> c::Ty {
    let r#type = c::tree::id(st, a);
    c::Ty::Logical {
        ty: c::LogicalTy::Ty { r#type },
        form,
    }
}

/// `ty`, `d` binders in, with each term in it replaced by what `f` gives
/// at its depth.
fn map_ty_terms(
    st: &mut Store,
    ty: c::Ty,
    d: u32,
    f: &mut dyn FnMut(&mut Store, c::Tm, u32) -> c::Tm,
) -> c::Ty {
    let mut one = |st: &mut Store, t: Box<c::Ty>| Box::new(map_ty_terms(st, *t, d, f));
    match ty {
        c::Ty::Ptr { target } => c::Ty::Ptr {
            target: one(st, target),
        },
        c::Ty::Array { elem, len } => c::Ty::Array {
            elem: one(st, elem),
            len,
        },
        c::Ty::Slice { elem } => c::Ty::Slice {
            elem: one(st, elem),
        },
        c::Ty::Named {
            name,
            args,
            indices,
            evidence,
        } => c::Ty::Named {
            name,
            args: (args.into_iter())
                .map(|a| map_ty_terms(st, a, d, f))
                .collect(),
            indices: indices.into_iter().map(|t| f(st, t, d)).collect(),
            evidence: map_ev_terms(st, evidence, d, f),
        },
        c::Ty::Assoc {
            r#trait,
            name,
            args,
            indices,
            evidence,
        } => c::Ty::Assoc {
            r#trait,
            name,
            args: (args.into_iter())
                .map(|a| map_ty_terms(st, a, d, f))
                .collect(),
            indices: indices.into_iter().map(|t| f(st, t, d)).collect(),
            evidence: map_ev_terms(st, evidence, d, f),
        },
        c::Ty::Tuple { elems, proofs } => c::Ty::Tuple {
            proofs,
            elems: (elems.into_iter().enumerate())
                .map(|(k, e)| map_ty_terms(st, e, d + k as u32, f))
                .collect(),
        },
        c::Ty::Logical {
            ty: c::LogicalTy::Ty { r#type },
            form,
        } => c::Ty::Logical {
            ty: c::LogicalTy::Ty {
                r#type: f(st, r#type, d),
            },
            form: form.map(&mut |t| map_ty_terms(st, t.clone(), d, f)),
        },
        ty => ty,
    }
}

/// [`map_ty_terms`] on the types and terms of evidence: it stays evidence
/// for the type that carries it (`core.check.evidence`).
fn map_ev_terms(
    st: &mut Store,
    evidence: c::Evidence,
    d: u32,
    f: &mut dyn FnMut(&mut Store, c::Tm, u32) -> c::Tm,
) -> c::Evidence {
    let mut one = |e: c::Ev| match e {
        c::Ev::Impl {
            name,
            types,
            indices,
            reqs,
        } => c::Ev::Impl {
            name,
            types: (types.into_iter())
                .map(|t| map_ty_terms(st, t, d, f))
                .collect(),
            indices: indices.into_iter().map(|t| f(st, t, d)).collect(),
            reqs: map_ev_terms(st, c::Evidence(reqs), d, f).0,
        },
        c::Ev::Bound { recv, k, via } => c::Ev::Bound {
            recv: map_ty_terms(st, recv, d, f),
            k,
            via,
        },
    };
    c::Evidence(evidence.0.into_iter().map(&mut one).collect())
}

fn local_name(f: &t::FnDecl, i: usize) -> String {
    let name = &f.locals[i].name;
    lexical_name(
        name,
        f.locals[..i].iter().filter(|l| l.name == *name).count(),
    )
}

/// A typed binding has lexical scope even when the exporter synthesized
/// it (for example, the shared operand of a comparison chain). Reserve
/// leading `$` for elaboration temporaries ended by `end_temps`.
fn lexical_name(name: &str, shadow: usize) -> String {
    let mut out = if name.starts_with('$') {
        format!("local{name}")
    } else {
        name.to_owned()
    };
    if shadow != 0 {
        out.push('\'');
        out.push_str(&shadow.to_string());
    }
    out
}

/// Whether a result type has a proof part beside run-time ones, its
/// proposition written in the signature (`types.tuple.dependent`).
/// The declared result of a function whose callers take its result's type
/// from the declaration ([`Env::dependent_results`]), with the names Core
/// instantiates at a call (`core.check.call`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct DependentResult {
    /// The run-time parameters, in order.
    pub params: Vec<String>,
    /// The type parameters: a trait member's trait's `Self` and
    /// parameters first.
    pub types: Vec<String>,
    /// Each type parameter's bounds, by trait path, in declaration order.
    pub bounds: Vec<Vec<String>>,
    /// The generic logical parameters, an implementation's first.
    pub generic: Vec<String>,
    /// The logical results the result begins with
    /// (`types.tuple.dependent`), which `ty`, the type of the rest, names.
    pub results: Vec<String>,
    pub ty: c::Ty,
}

/// The traits of each type parameter's bounds, by path, in declaration
/// order.
fn bound_traits(d: &t::TypedDecl, params: &[t::TyParam]) -> Vec<Vec<String>> {
    let traits = |q: &t::TyParam| {
        q.bounds
            .iter()
            .map(|b| d.path_of(b.r#trait).to_string())
            .collect()
    };
    params.iter().map(traits).collect()
}

/// Whether `ty` has an index the typer keeps no term for, a hole that is
/// no other component of the same tuple (`TypedDecl` of a written index
/// term in a callee's signature): a tuple's or a type argument's, at any
/// depth.
fn has_open_index(d: &t::TypedDecl, ty: t::TyId) -> bool {
    has_index(d, ty, &|k| matches!(k, t::ExprKind::Hole))
}

/// Whether `ty` has an index: a callee's result whose instance a caller's
/// typer may keep no term for ([`has_open_index`]), as for one written as
/// a term (`{full()}`) or one of a generic logical parameter the typer
/// found no term for.
fn has_any_index(d: &t::TypedDecl, ty: t::TyId) -> bool {
    has_index(d, ty, &|_| true)
}

/// Whether some index of `ty`, a tuple's or a type argument's at any
/// depth, is a term of a kind `p` holds of.
fn has_index(d: &t::TypedDecl, ty: t::TyId, p: &dyn Fn(&t::ExprKind) -> bool) -> bool {
    match d.ty(ty) {
        t::Ty::Tuple(parts) => parts.iter().any(|&q| has_index(d, q, p)),
        t::Ty::Adt { args, indices, .. } => {
            indices.iter().any(|&i| p(&d.term(i).kind)) || args.iter().any(|&a| has_index(d, a, p))
        }
        _ => false,
    }
}

/// The first entry of the accessor `f` that says what its place wraps.
fn wraps(d: &t::TypedDecl, f: &t::FnDecl) -> Option<Wraps> {
    use t::ExprKind as K;
    fn read(mut e: &t::Expr) -> &t::Expr {
        while let K::Model(p) | K::Use { place: p, .. } = &e.kind {
            e = p;
        }
        e
    }
    if f.ret_mode == t::Mode::Val || !f.ret_places.is_empty() {
        return None;
    }
    let entries = f.gives.iter().filter(|g| !g.at_release).enumerate();
    entries.into_iter().find_map(|(entry, g)| {
        let t::Ty::Proof(p) = d.ty(g.ty) else {
            return None;
        };
        let K::LogicOp {
            op: t::LogicOp::StrictEq,
            args,
        } = &d.term(*p).kind
        else {
            return None;
        };
        let [view, of] = args.as_slice() else {
            return None;
        };
        let K::Field { base, field, .. } = &read(view).kind else {
            return None;
        };
        let (K::Local(view), K::Local(of)) = (&read(base).kind, &read(of).kind) else {
            return None;
        };
        let param = f.params.iter().position(|p| p.local == *of)?;
        (f.result == Some(*view) || f.result_parts == [*view]).then_some(Wraps {
            entry,
            field: field.clone(),
            param,
        })
    })
}

fn result_has_proof(d: &t::TypedDecl, ty: t::TyId) -> bool {
    match d.ty(ty) {
        t::Ty::Dependent { .. } => true,
        t::Ty::Tuple(parts) => {
            !t::is_evidence(&d.tys, ty) && parts.iter().any(|&p| result_has_proof(d, p))
        }
        t::Ty::Adt { args, .. } => args.iter().any(|&a| result_has_proof(d, a)),
        t::Ty::FnPtr { needs, gives, .. } => {
            let mut entries = needs.iter().map(|(_, ty)| ty).chain(gives);
            entries.any(|&ty| matches!(d.ty(ty), t::Ty::Proof(_)))
        }
        _ => false,
    }
}

/// Core names for the locals of a function: a source name stays as it is
/// where one local has it, and shadowed names are numbered after it. A
/// type parameter is a variable of Core's logic too, so a local of its name
/// is numbered as if it shadowed it.
fn local_names(f: &t::FnDecl) -> Vec<String> {
    names_for(&f.type_params, &f.locals)
}

/// Callers need only the names in a signature. Keep the prefix through
/// the last such binding so intervening binders count towards shadowing
/// exactly as they do when the owning worker names the whole body.
fn signature_names(f: &t::FnDecl) -> Vec<String> {
    let end = f
        .generic
        .iter()
        .map(|g| g.0)
        .chain(f.params.iter().map(|p| p.local))
        .chain(f.needs.iter().map(|n| n.local))
        .chain(f.result)
        .chain(f.result_parts.iter().copied())
        .chain(f.logical_results.iter().copied())
        .chain(f.gives.iter().map(|g| g.local))
        .max()
        .map_or(0, |id| id.0 as usize + 1);
    names_for(&f.type_params, &f.locals[..end])
}

fn names_for(type_params: &[t::TyParam], locals: &[t::LocalDecl]) -> Vec<String> {
    let mut seen: BTreeMap<&str, usize> =
        type_params.iter().map(|p| (p.name.as_str(), 1)).collect();
    locals
        .iter()
        .map(|l| {
            let n = seen.entry(l.name.as_str()).or_insert(0);
            let name = lexical_name(&l.name, *n);
            *n += 1;
            name
        })
        .collect()
}

/// The locals of an associated type's value under their Core names: one of
/// its own parameters may have the name of an index or a type parameter of
/// its implementation.
fn assoc_locals(i: &t::ImplDecl, a: &t::AssocValue) -> Vec<t::LocalDecl> {
    let names = names_for(&i.type_params, &a.locals);
    (a.locals.iter().zip(names))
        .map(|(l, name)| t::LocalDecl { name, ..l.clone() })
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

impl Element {
    /// Read the snapshot before applying the element's model. Contracts
    /// and body aliases differ only in how they discharge the index bound.
    fn read(
        self,
        width: u32,
        base: c::TmTree,
        hole: impl FnOnce(c::TmTree) -> R<c::TmTree>,
    ) -> R<c::TmTree> {
        use c::tree as tr;
        let Self { snapshot, len, i } = self;
        // as Core reads an element (`Kernel::elem`): an array's
        // bound is its type's length, which its proof equates
        // with its list's
        let (xs, h) = match len {
            Some(n) => {
                let xs = tr::array_list(snapshot.clone(), n.clone(), base.clone());
                let pf = tr::apps(
                    tr::c("PSigma.snd", &[1, 0]),
                    [
                        tr::list_ty(snapshot.clone()),
                        tr::array_range(snapshot.clone(), n.clone()),
                        base,
                    ],
                );
                let h = hole(tr::nat_lt(i.clone(), n.clone()))?;
                let h = tr::apps(
                    tr::c("List.index_lt", &[1]),
                    [snapshot.clone(), xs.clone(), i.clone(), n, h, pf],
                );
                (xs, h)
            }
            None => {
                let xs = tr::slice_list(width, snapshot.clone(), base);
                let len = tr::list_len(snapshot.clone(), xs.clone());
                (xs.clone(), hole(tr::nat_lt(i.clone(), len))?)
            }
        };
        Ok(tr::apps(tr::c("List.get", &[1]), [snapshot, xs, i, h]))
    }
}

/// A range `array[0..hi]` that covers its array.
#[derive(Clone)]
struct Covering {
    array: c::Place,
    hi: c::Operand,
    /// the snapshot type of the array's elements
    snapshot: c::TmTree,
    len: c::TmTree,
}

#[derive(Clone, Copy)]
struct Types<'a> {
    /// Runtime parameters in scope at a call, including fresh names
    /// introduced by trait value patterns.
    runtime_scope: &'a [c::TyParam],
    env: &'a Env,
    d: &'a t::TypedDecl,
    reads: Option<&'a live::Reads>,
    /// The locals index terms read in place of the declaration's: an
    /// associated type's value reads its own indices (`t::AssocValue`).
    locals: Option<&'a [t::LocalDecl]>,
    /// The terms of the type arguments seen so far, where many are asked for.
    arguments: Option<&'a logic::ArgumentTerms>,
    /// Set where the terms of an associated type were asked for and are not
    /// known yet ([`Env::assoc_terms`]).
    waits: Option<&'a std::cell::Cell<bool>>,
}

impl<'a> Types<'a> {
    fn new(env: &'a Env, d: &'a t::TypedDecl) -> Self {
        Self {
            env,
            d,
            runtime_scope: &[],
            reads: None,
            locals: None,
            arguments: None,
            waits: None,
        }
    }

    /// Only a declaration's own elaboration and an explicit unfolding
    /// need the definition. Record the selected implementation path,
    /// including lookups that did not find a lowered definition.
    fn definition(&self, name: &str) -> Option<&'a LogicDef> {
        if let Some(reads) = self.reads {
            reads
                .borrow_mut()
                .insert(live::Read::Definition(name.to_owned()));
        }
        self.env.logic_fns.get(name)
    }

    // Record absent entries too. Adding the first postcondition changes
    // the number of binders a previously unchanged caller must emit.
    fn gives_count(&self, path: &str) -> GiveCounts {
        if let Some(reads) = self.reads {
            reads
                .borrow_mut()
                .insert(live::Read::Gives(path.to_owned()));
        }
        self.env.gives.get(path).cloned().unwrap_or_default()
    }

    /// What fixes the indices of each parameter's type of the function at
    /// `path` ([`Env::param_indices`]).
    fn param_indices(&self, path: &str) -> Option<&'a Vec<Option<ParamIndices>>> {
        if let Some(reads) = self.reads {
            reads
                .borrow_mut()
                .insert(live::Read::Proofs(path.to_owned()));
        }
        self.env.param_indices.get(path)
    }

    /// What the declaration of the static at `path` says of it.
    fn static_decl(&self, path: &str) -> Option<&'a Static> {
        if let Some(reads) = self.reads {
            reads
                .borrow_mut()
                .insert(live::Read::Static(path.to_owned()));
        }
        self.env.statics.get(path)
    }

    fn proof_patterns(&self, path: &str) -> Option<&'a (Vec<String>, Vec<c::TmTree>)> {
        if let Some(reads) = self.reads {
            reads
                .borrow_mut()
                .insert(live::Read::Proofs(path.to_owned()));
        }
        self.env.fn_proofs.get(path)
    }
}

impl Types<'_> {
    /// What a static starts with: the constant expression `e`, evaluated
    /// (`const.expr`).
    fn datum(&self, st: &mut Store, e: &t::Expr) -> R<c::Datum> {
        use t::ExprKind as K;
        let all = |st: &mut Store, es: &[t::Expr]| {
            es.iter().map(|e| self.datum(st, e)).collect::<R<Vec<_>>>()
        };
        Ok(match &e.kind {
            K::Lit(lit) => c::Datum::Const {
                c: self.literal(st, e, lit)?,
            },
            K::Tuple(es) if es.is_empty() => c::Datum::Const { c: c::Const::Unit },
            K::Tuple(es) => c::Datum::Fields { xs: all(st, es)? },
            K::Struct { fields, base: None } => {
                let declared = match self.ty(st, e.node, e.ty)? {
                    c::Ty::Named { name, .. } => self.env.structs.get(&*name),
                    _ => None,
                };
                let Some(declared) = declared else {
                    return unsupported(e.node, "a struct of this type");
                };
                let xs = declared
                    .fields
                    .iter()
                    .map(|(f, _)| match fields.iter().find(|(g, _)| g == f) {
                        Some((_, x)) => self.datum(st, x),
                        None => unsupported(e.node, "a struct with a field left out"),
                    })
                    .collect::<R<_>>()?;
                let data = c::Datum::Fields { xs };
                // the constant that builds a sealed struct is of its module:
                // type checking has seen that its fields are visible there
                match &declared.sealed {
                    Some(m) => c::Datum::Within {
                        m: m.clone(),
                        x: Box::new(data),
                    },
                    None => data,
                }
            }
            K::Variant { variant, fields } => c::Datum::Variant {
                v: variant.clone(),
                xs: all(st, fields)?,
            },
            K::Array(es) => c::Datum::Array { xs: all(st, es)? },
            K::Repeat { value, .. } => c::Datum::Repeated {
                x: Box::new(self.datum(st, value)?),
            },
            _ => return unsupported(e.node, "this static initializer"),
        })
    }

    fn literal(&self, st: &mut Store, e: &t::Expr, lit: &t::Lit) -> R<c::Const> {
        Ok(match lit {
            t::Lit::Int(digits) => {
                let c::Ty::Int {
                    width,
                    signed,
                    size,
                } = self.ty(st, e.node, e.ty)?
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

    /// The struct a `Model` implementation gives its own model and that
    /// model (`types.logical.model.replace`), where the implementation is
    /// for the struct at its own type parameters, in order, and its `model`
    /// function takes them in that order: the model type is then over the
    /// struct's parameters' variables, and the function a definition over
    /// them.
    fn own_model(
        &self,
        i: &t::ImplDecl,
        inputs: &DeclarationIndex<'_>,
    ) -> Option<(String, OwnModel)> {
        let t::Ty::Adt { path, args, .. } = self.d.ty(i.self_ty) else {
            return None;
        };
        let target = self.d.path_of(*path);
        let f = i
            .members
            .iter()
            .find(|(m, _)| m == "model")
            .map(|(_, f)| self.d.path_of(*f))?;
        let params = inputs.structs.get(target)?;
        let (_, model) = inputs.logic_fn(f)?;
        if args.len() != params.len()
            || args.len() != model.type_params.len()
            || !args
                .iter()
                .zip(*params)
                .zip(&model.type_params)
                .all(|((&arg, p), q)| {
                    let (t::Ty::Param(n) | t::Ty::Const(t::LenKey::Param(n))) = self.d.ty(arg)
                    else {
                        return false;
                    };
                    *n == p.name && *n == q.name
                })
        {
            return None;
        }
        let (_, m) = i.assoc_tys.iter().find(|(n, _)| n == "M")?;
        let ty = self.model_type(self.d.node, *m).ok()?;
        Some((
            target.to_string(),
            OwnModel {
                ty,
                r#fn: f.to_string(),
                form: None,
            },
        ))
    }

    /// A declaration's name in Core: its path, or the name of Core's own
    /// declaration a std language item binds it to.
    fn path(&self, p: t::PathId) -> c::Name {
        let path = self.d.name_of(p);
        self.env.bound.get(&*path).map_or(path, c::Name::from)
    }

    /// [`Self::path`] of a declaration by its path.
    fn core_name(&self, path: &str) -> String {
        self.env.core_trait(path)
    }

    /// `a` stands for a logical type, its own model: a type parameter of
    /// the logic fn being elaborated, or of a struct or enum, whose logical
    /// type or model inductive takes it as a parameter. Any other is a
    /// run-time type parameter, of a fn, trait or implementation, whose
    /// model Core gives a variable of its own (`core.check.trait`).
    fn logic_generic(&self, a: &str) -> bool {
        match &self.d.kind {
            // a struct's own model function is a definition over its type
            // parameters' variables (`types.logical.model.replace`)
            t::DeclKind::LogicFn(_)
                if self.env.own_model_fns.contains(self.d.path_of(self.d.path)) =>
            {
                false
            }
            // a trait member's first parameters are the trait's
            t::DeclKind::LogicFn(f) => {
                let path = self.d.path_of(self.d.path);
                let own = match self.env.members.get(path) {
                    Some(m) => m.trait_arity,
                    None => 0,
                };
                // an implementation's run-time parameters
                // (`Env::runtime_params`)
                if self
                    .env
                    .runtime_params
                    .get(path)
                    .is_some_and(|r| r.iter().any(|x| x == a))
                {
                    return false;
                }
                f.type_params.iter().skip(own).any(|q| q.name == a)
            }
            // a declared proposition's are the kernel's parameters
            t::DeclKind::Prop(_) => true,
            t::DeclKind::Struct(s) => s.logical,
            t::DeclKind::Enum(e) => e.logical,
            // a permission step is a logic fn: its type parameters are
            // logical types (`logic.fn.kinds`)
            t::DeclKind::Fn(f) if f.attrs.erased => f
                .type_params
                .iter()
                .enumerate()
                .any(|(i, q)| q.name == a && !self.step_type(i, q)),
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

    /// Whether the local `l` of `f` is a term of the logic: every one of a
    /// logic fn, and of a run-time function those of a logical type.
    fn logical_local(&self, f: &t::FnDecl, l: t::LocalId) -> bool {
        matches!(self.d.kind, t::DeclKind::LogicFn(_))
            || self.env.logical(self.d, f.locals[l.0 as usize].ty)
    }

    /// An index term of a type: a logical parameter of the declaration
    /// (`types.logical.opaque`), by its Core name.
    fn index_tm(&self, node: t::NodeId, id: t::TermId) -> R<c::TmTree> {
        let e = self.d.term(id);
        if let t::ExprKind::Lit(lit) = &e.kind {
            return self.lit_at(e.node, e.ty, lit);
        }
        if let t::ExprKind::Component { depth, index } = e.kind {
            return Ok(c::TmTree::Var {
                x: logic::component_name(depth, index),
            });
        }
        if let (Some(locals), t::ExprKind::Local(l)) = (self.locals, &e.kind) {
            return match locals.get(l.0 as usize) {
                Some(local) => Ok(c::TmTree::Var {
                    x: local.name.clone(),
                }),
                None => unsupported(node, "an index term outside a parameter's scope"),
            };
        }
        let t::ExprKind::Local(l) = self.d.term(id).kind else {
            // a call's logical argument that is no name (`R::empty()`):
            // the term, over the function's logical locals by their names
            // in a struct, a field's index term (`Grant<T, a, {full()}>`):
            // over its indices and siblings, as its field facts are
            if let t::DeclKind::Struct(st) = &self.d.kind {
                let names: Vec<String> = st.locals.iter().map(|l| l.name.clone()).collect();
                let (logical, modeled): (Vec<_>, Vec<_>) = (0..st.locals.len())
                    .map(|i| t::LocalId(i as u32))
                    .partition(|id| {
                        let i = id.0 as usize;
                        i < st.indices.len() || self.env.logical(self.d, st.locals[i].ty)
                    });
                let mut s = logic::Scope::new(&logical, &modeled, &names);
                return self.term(e, &mut s);
            }
            // in an implementation's head (`impl PlaceMut<T, a> for Grant<T,
            // a, {full()}>`): over its logical parameters, by their names
            if let t::DeclKind::Impl(i) = &self.d.kind {
                let names: Vec<String> = i.locals.iter().map(|l| l.name.clone()).collect();
                let logical: Vec<t::LocalId> = (0..i.locals.len() as u32).map(t::LocalId).collect();
                let mut s = logic::Scope::new(&logical, &[], &names);
                return self.term(e, &mut s);
            }
            // in the type of a static, which has no parameters
            if let t::DeclKind::Static { .. } = &self.d.kind {
                return self.term(e, &mut logic::Scope::new(&[], &[], &[]));
            }
            let (t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f)) = &self.d.kind else {
                return unsupported(node, "an index term that is not a parameter");
            };
            let names = local_names(f);
            let (logical, modeled): (Vec<_>, Vec<_>) = (0..f.locals.len() as u32)
                .map(t::LocalId)
                .partition(|&l| self.logical_local(f, l));
            let mut s = logic::Scope::new(&logical, &modeled, &names);
            if matches!(self.d.kind, t::DeclKind::Fn(_)) {
                s.entry = f
                    .params
                    .iter()
                    .map(|p| p.local)
                    .filter(|x| !self.env.logical(self.d, f.locals[x.0 as usize].ty))
                    .collect();
            }
            return self.term(e, &mut s);
        };
        let name = match &self.d.kind {
            // a run-time local is its snapshot, and the index is its model
            t::DeclKind::Fn(f) if !self.logical_local(f, l) => {
                let at = c::TmTree::Var {
                    x: local_name(f, l.0 as usize),
                };
                return self.model_of(node, f.locals[l.0 as usize].ty, at);
            }
            t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f) => local_name(f, l.0 as usize),
            // a run-time sibling field is its snapshot; an index of a
            // logical type takes its model (`types.param.index`), as the
            // checker types the field of a place (`core.check.place`)
            t::DeclKind::Struct(s)
                if l.0 as usize >= s.indices.len()
                    && !self.env.logical(self.d, s.locals[l.0 as usize].ty) =>
            {
                let local = &s.locals[l.0 as usize];
                let at = c::TmTree::Var {
                    x: local.name.clone(),
                };
                return self.model_of(node, local.ty, at);
            }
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

    /// Whether `ty` has an index the typer keeps no term for
    /// (`Grant<T, a, {full()}>` in a callee's result), which the
    /// declaration the value comes from gives: a tuple's or a type
    /// argument's, at any depth.
    fn has_open_index(&self, ty: t::TyId) -> bool {
        has_open_index(self.d, ty)
    }

    /// Whether `ty` has a proof part whose proposition is left to where
    /// its value stands: a tuple's or a type argument's, at any depth.
    fn has_proof(&self, ty: t::TyId) -> bool {
        match self.d.ty(ty) {
            t::Ty::Proof(_) => true,
            t::Ty::Tuple(parts) => parts.iter().any(|&p| self.has_proof(p)),
            t::Ty::Adt { args, .. } => args.iter().any(|&a| self.has_proof(a)),
            t::Ty::FnPtr { needs, gives, .. } => {
                (needs.iter().map(|(_, ty)| ty).chain(gives)).any(|&ty| self.has_proof(ty))
            }
            _ => false,
        }
    }

    /// Whether only the declaration a value comes from gives the whole of
    /// its type `ty`: a proof part's proposition or an index is left open.
    fn has_open_part(&self, ty: t::TyId) -> bool {
        self.has_proof(ty) || self.has_open_index(ty)
    }

    fn tys(&self, st: &mut Store, node: t::NodeId, ids: &[t::TyId]) -> R<Vec<c::Ty>> {
        ids.iter().map(|i| self.ty(st, node, *i)).collect()
    }

    /// Model relations dispatch on the carrier whose image the kernel
    /// checks against the witness. Keep generic arguments visible to
    /// implementation matching and its structural descent check. A
    /// logical term alone would hide those arguments.
    fn impl_carrier(
        &self,
        st: &mut Store,
        node: t::NodeId,
        id: t::TyId,
        interface: t::PathId,
    ) -> R<c::Ty> {
        // an implementation for the structural model of `S<..>` is chosen by
        // `S<..>`, whatever its trait (RFC 0072)
        if let t::Ty::Assoc { r#trait, args, .. } = self.d.ty(id)
            && self.path(*r#trait) == MODEL
            && args.len() == 1
            && matches!(self.d.ty(args[0]), t::Ty::Adt { .. })
        {
            return self.ty(st, node, args[0]);
        }
        if self.d.langs.iter().any(|(id, name)| {
            *id == interface
                && matches!(
                    name.as_str(),
                    "logic.partial_equiv"
                        | "logic.equiv"
                        | "logic.exact_equiv"
                        | "logic.total_order"
                )
        }) {
            // The model of [T] is List<ModelOf<T>> (RFC 0031).
            if let t::Ty::Adt {
                path,
                args,
                indices,
            } = self.d.ty(id)
                && self
                    .env
                    .bound
                    .get(self.d.path_of(*path))
                    .is_some_and(|n| n == "List")
                && indices.is_empty()
                && args.len() == 1
            {
                return Ok(c::Ty::Slice {
                    elem: Box::new(self.ty(st, node, args[0])?),
                });
            }
        }
        self.ty(st, node, id)
    }

    fn ty(&self, st: &mut Store, node: t::NodeId, id: t::TyId) -> R<c::Ty> {
        self.ty_in(st, node, id, None)
    }

    fn tys_in(
        &self,
        st: &mut Store,
        node: t::NodeId,
        ids: &[t::TyId],
        mut s: Option<&mut logic::Scope>,
    ) -> R<Vec<c::Ty>> {
        ids.iter()
            .map(|i| self.ty_in(st, node, *i, s.as_deref_mut()))
            .collect()
    }

    /// The Core type of `id`, with `s` the scope a tuple type's proof
    /// components are read in: the signature's or the body's. A tuple
    /// type whose components name one another needs it.
    fn ty_in(
        &self,
        st: &mut Store,
        node: t::NodeId,
        id: t::TyId,
        s: Option<&mut logic::Scope>,
    ) -> R<c::Ty> {
        Ok(match self.d.ty(id) {
            t::Ty::Int(i) => self.int_ty(*i),
            t::Ty::Bool => c::Ty::Bool,
            t::Ty::Char => c::Ty::Char,
            t::Ty::Float { width } => c::Ty::Float { width: *width },
            t::Ty::Str => c::Ty::Str,
            t::Ty::Never => c::Ty::Never,
            // a component that names one before it, as an inferred type or
            // a call's whole result does (`$component0.j`): that
            // component's binder (`types.tuple.dependent`), as
            // [`Self::dependent`] binds the written names
            t::Ty::Tuple(es) => {
                let mut parts = self.tys_in(st, node, es, s)?;
                for (ty, &id) in parts.iter_mut().zip(es) {
                    self.logical_part(st, node, id, ty)?;
                }
                let named: Vec<_> = (0..parts.len() as u32)
                    .map(|j| st.sym(&logic::component_name(0, j)))
                    .collect();
                for (i, ty) in parts.iter_mut().enumerate() {
                    let before: Vec<_> = named[..i].iter().rev().copied().zip(0..).collect();
                    *ty = bind_ty(st, ty.clone(), &before, 0);
                }
                c::Ty::tuple(parts)
            }
            t::Ty::Dependent { parts, names } => match s {
                Some(s) => self.dependent(st, node, parts, names, s)?,
                None => {
                    return unsupported(node, "a tuple type whose components name one another");
                }
            },
            t::Ty::Array { elem, len } => c::Ty::Array {
                elem: Box::new(self.ty_in(st, node, *elem, s)?),
                len: logic::core_len(len),
            },
            t::Ty::Const(n) => c::Ty::Const {
                arg: logic::core_len(n),
            },
            t::Ty::Slice(e) => c::Ty::Slice {
                elem: Box::new(self.ty_in(st, node, *e, s)?),
            },
            t::Ty::Ptr(e) => c::Ty::Ptr {
                target: Box::new(self.ty_in(st, node, *e, s)?),
            },
            // A share's Core type comes from the binding that introduced it:
            // a rule's `gives`, a `needs` or `gives` entry, an annotated
            // `let`. One the typed tree inferred has no index terms, and
            // lowering it would guess them.
            t::Ty::Adt { path, indices, .. }
                if self
                    .env
                    .bound
                    .get(self.d.path_of(*path))
                    .is_some_and(|c| c == "Share") =>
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
                let a = self.logical_type(node, id)?;
                self.of_logic(st, node, id, &a)?
            }
            t::Ty::Adt {
                path,
                args,
                indices,
            } => {
                if self.env.perms.contains(self.d.path_of(*path)) {
                    return unsupported(node, "a permission type");
                }
                if let Some(record) = self.env.structs.get(self.d.path_of(*path))
                    && record.value_indices > 0
                    && indices.len() != record.indices
                {
                    return Err(Unsupported {
                        node, file: None, construct: "a record without its logical indices".into(), internal: false,
                        diagnostic: Some(SourceError {
                            file: self.d.file, code: proverb_types::codes::WRONG_COUNT.0,
                            message: SourceMessage::Plain("this record needs its logical indices"),
                            help: "Write a type annotation with the record's index arguments in parentheses.".into(),
                        }),
                    });
                }
                let name = self.path(*path);
                self.stored_in(node, self.d.path_of(*path), args)?;
                let args = self.tys_in(st, node, args, s)?;
                c::Ty::Named {
                    name,
                    indices: self.index_ids(st, node, indices)?.into(),
                    evidence: self.instance_evidence(st, node, id, &args)?,
                    args: args.into(),
                }
            }
            t::Ty::Param(x) => c::Ty::Param {
                name: x.clone().into(),
            },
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
                self.of_logic(st, node, id, &r#type)?
            }
            t::Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } => {
                // a projection on a type that is not a parameter carries what
                // meets its trait (`core.check.evidence`)
                let args = self.tys(st, node, args)?;
                let evidence = match self.d.type_impls.iter().find(|(t, _)| *t == id) {
                    Some((_, impls)) => impls
                        .iter()
                        .map(|r| self.evidence(st, node, r, &args, &[]))
                        .collect::<R<Vec<_>>>()?,
                    None => vec![],
                };
                c::Ty::Assoc {
                    r#trait: self.path(*r#trait),
                    name: name.clone().into(),
                    args: args.into(),
                    indices: self.index_ids(st, node, indices)?.into(),
                    evidence: c::Evidence(evidence.into()),
                }
            }
            // the entries are the last parameters and parts of the result,
            // as in the function's signature (`fn.contract.entries`)
            t::Ty::FnPtr {
                modes,
                params,
                ret,
                needs,
                gives,
                result,
            } => {
                // proofs come after permissions, which are ordinary
                // parameters and parts of the function's own result
                let proof = |ty: t::TyId| matches!(self.d.ty(ty), t::Ty::Proof(_));
                let (proofs, needs): (Vec<_>, Vec<_>) = needs.iter().partition(|q| proof(q.1));
                let (given, gives): (Vec<t::TyId>, Vec<_>) =
                    gives.iter().partition(|&&ty| proof(ty));
                let mut params = self.tys(st, node, params)?;
                for (_, ty) in &needs {
                    params.push(self.ty(st, node, *ty)?);
                }
                let mut parts = vec![*ret];
                parts.extend(gives);
                let ret = if proofs.is_empty() && given.is_empty() {
                    match parts[..] {
                        [ret] => self.ty(st, node, ret)?,
                        _ => c::Ty::tuple(self.tys(st, node, &parts)?),
                    }
                } else {
                    let Some(s) = s else {
                        return unsupported(node, "a function pointer type with a proof here");
                    };
                    for (_, ty) in &proofs {
                        let prop = self.entry_type(node, *ty, s)?;
                        params.push(c::Ty::Logical {
                            ty: logic::entry_core(st, &prop),
                            form: c::Form::Plain,
                        });
                    }
                    let mut names = vec![*result];
                    names.resize(parts.len() + given.len(), None);
                    parts.extend(&given);
                    match parts[..] {
                        [ret] => self.ty_in(st, node, ret, Some(s))?,
                        _ if given.is_empty() => c::Ty::tuple(self.tys(st, node, &parts)?),
                        _ => self.dependent(st, node, &parts, &names, s)?,
                    }
                };
                let modes = (modes.iter())
                    .chain(needs.iter().map(|(m, _)| m))
                    .chain(proofs.iter().map(|(m, _)| m));
                c::Ty::FnPtr {
                    modes: modes.map(|m| mode(*m)).collect(),
                    params: params.into(),
                    ret: Box::new(ret),
                }
            }
            t::Ty::ExternFn { modes, params, ret } => c::Ty::ExternFn {
                modes: modes.iter().map(|m| mode(*m)).collect(),
                params: self.tys(st, node, params)?.into(),
                ret: Box::new(self.ty(st, node, *ret)?),
            },
            t::Ty::Closure(_) => return unsupported(node, "a closure"),
            // `core.any.type`: each binder's bounds, its traits with their
            // arguments after the receiver; a binder in the body or a
            // bound is the parameter that names it
            t::Ty::Any { binders, body } => {
                let mut out = Vec::with_capacity(binders.len());
                for b in binders {
                    if b.copy {
                        return unsupported(node, "a trait value type whose hidden type is `Copy`");
                    }
                    let mut bounds = Vec::with_capacity(b.bounds.len());
                    for r in &b.bounds {
                        if !r.indices.is_empty() {
                            return unsupported(node, "an indexed trait value bound");
                        }
                        let mut b = self.bound(st, node, r)?;
                        if let Some(iface) = self.env.interfaces.get(b.r#trait.as_str()) {
                            b.bindings
                                .sort_by_key(|(n, _)| iface.assocs.iter().position(|m| m == n));
                        }
                        bounds.push(c::AnyBound(b.r#trait, b.args, b.bindings));
                    }
                    out.push((
                        bounds.into(),
                        c::BinderMarks {
                            maybe_linear: b.maybe_linear,
                            maybe_local: b.maybe_local,
                        },
                    ));
                }
                // Evidence in the payload refers to this binder's bounds.
                // Shift outer binder names exactly as independent Core does.
                let scope = c::any::in_any(self.runtime_scope, &out);
                let inner = Types {
                    runtime_scope: &scope,
                    ..*self
                };
                c::Ty::Any {
                    binders: out.into(),
                    logicals: Default::default(),
                    body: Box::new(inner.ty(st, node, *body)?),
                }
            }
            t::Ty::Bound { depth, index } => c::Ty::Param {
                name: c::any_binder(*depth as usize, *index as usize).into(),
            },
            t::Ty::Infer => return unsupported(node, "a type its arguments do not determine"),
            // A logical value in a run-time position (a field, a
            // parameter): its logical type (`core.syntax.types`).
            t::Ty::Nat | t::Ty::IntLogic | t::Ty::Prop | t::Ty::Arrow { .. } => {
                let a = self.logical_type(node, id)?;
                self.of_logic(st, node, id, &a)?
            }
            t::Ty::Proof(_) => {
                return unsupported(node, "a proof in this position");
            }
            // a snapshot in a run-time position: a logical value of the
            // snapshot type (`types.logical.snapshot`)
            t::Ty::Snap(u) => {
                let a = self.snapshot_type(node, *u)?;
                self.of_logic(st, node, id, &a)?
            }
        })
    }

    /// The type `id` of the logic, `a` to proofs, in a run-time position.
    fn of_logic(&self, st: &mut Store, node: t::NodeId, id: t::TyId, a: &c::TmTree) -> R<c::Ty> {
        let form = self.form(st, node, id)?;
        Ok(logical_ty(st, a, form))
    }

    /// Which type of the logic `id` is, as far as what it is to proofs doesn't
    /// say it (`core.type.logical`).
    fn form(&self, st: &mut Store, node: t::NodeId, id: t::TyId) -> R<c::Form> {
        let parts = |st: &mut Store, ts: &[t::TyId]| -> R<c::Form> {
            let forms = ts.iter().map(|u| self.part_form(st, node, *u));
            Ok(c::Form::Parts {
                forms: forms.collect::<R<_>>()?,
            })
        };
        Ok(match self.d.ty(id) {
            t::Ty::Snap(u) => c::Form::Snap {
                ty: Box::new(self.ty(st, node, *u)?),
            },
            t::Ty::Assoc { r#trait, args, .. } if self.path(*r#trait) == MODEL => c::Form::Model {
                ty: Box::new(self.ty(st, node, args[0])?),
            },
            t::Ty::Arrow { param, ret } => parts(st, &[*param, *ret])?,
            t::Ty::Adt { args, .. } => {
                let types = args.iter().copied();
                let types = types.filter(|u| !matches!(self.d.ty(*u), t::Ty::Const(_)));
                match types.collect::<Vec<_>>() {
                    types if types.is_empty() => c::Form::Plain,
                    types => parts(st, &types)?,
                }
            }
            _ => c::Form::Plain,
        })
    }

    /// The form of `id` as a part of a type of the logic, or of a run-time type
    /// where it stands for one: a type parameter that is `Logical`, say.
    fn part_form(&self, st: &mut Store, node: t::NodeId, id: t::TyId) -> R<c::Form> {
        // two proof types are one if their propositions are
        if let t::Ty::Proof(_) = self.d.ty(id) {
            return Ok(c::Form::Plain);
        }
        Ok(match self.ty(st, node, id)? {
            c::Ty::Logical { form, .. } => form,
            ty => c::Form::Itself { ty: Box::new(ty) },
        })
    }

    /// The type `f` returns in Core: a checked result's run-time parts, and
    /// any other result whole. The declaration and the temporary that
    /// receives a call both have it, with compound indices instantiated.
    fn returned_ty(
        &self,
        st: &mut Store,
        node: t::NodeId,
        f: &t::FnDecl,
        scope: &mut logic::Scope,
    ) -> R<c::Ty> {
        if let Some(layout) = self.split_result(f) {
            return layout.runtime_type(self, st, node);
        }
        let mut ty = self.ty_in(st, node, f.ret, Some(scope))?;
        // A direct tuple index uses $component0.j. A compound
        // expression such as next(a) still refers to the earlier
        // result by its local name. Scope it at the same depth.
        if let c::Ty::Tuple { elems, .. } = &mut ty
            && elems.len() == f.result_parts.len()
        {
            for (i, elem) in elems.iter_mut().enumerate().skip(1) {
                let earlier = f.result_parts[..i]
                    .iter()
                    .rev()
                    .enumerate()
                    .map(|(j, id)| (st.sym(&scope.names[id.0 as usize]), j as u32))
                    .collect::<Vec<_>>();
                *elem = bind_ty(st, elem.clone(), &earlier, 0);
            }
        }
        Ok(ty)
    }

    /// A tuple's component `ty`, lowered from `id`, of an associated type
    /// declared `Logical`: a logical component, as one of type `Nat` is,
    /// whatever the type is at an implementation.
    fn logical_part(&self, st: &mut Store, node: t::NodeId, id: t::TyId, ty: &mut c::Ty) -> R<()> {
        if let t::Ty::Assoc { r#trait, name, .. } = self.d.ty(id)
            && (self.env.logical_assocs.get(self.d.path_of(*r#trait)))
                .is_some_and(|ns| ns.contains(name))
        {
            let form = self.part_form(st, node, id)?;
            *ty = logical_ty(st, &self.logical_type(node, id)?, form);
        }
        Ok(())
    }

    /// A tuple type whose components name one another
    /// (`types.tuple.dependent`): component `i` mentions component
    /// `j < i` as the bound variable `i - 1 - j`, and a tuple within it
    /// sits under the binders of the tuples around it, as Core's record
    /// shapes do. A proof component is read in `s` with the earlier
    /// components bound; any other names them by local, bound after.
    fn dependent(
        &self,
        st: &mut Store,
        node: t::NodeId,
        parts: &[t::TyId],
        names: &[Option<t::LocalId>],
        s: &mut logic::Scope,
    ) -> R<c::Ty> {
        let mut elems = Vec::with_capacity(parts.len());
        let mut proofs = vec![];
        let outer = s.binder_count();
        for (i, &part) in parts.iter().enumerate() {
            let ty = match self.d.ty(part) {
                t::Ty::Proof(_) => {
                    proofs.push(i);
                    let prop = self.entry_type(node, part, s)?;
                    logical_ty(st, &prop, c::Form::Plain)
                }
                _ => {
                    let mut ty = self.ty_in(st, node, part, Some(s))?;
                    self.logical_part(st, node, part, &mut ty)?;
                    let named: Vec<(proverb_store::terms::Sym, u32)> = names[..i]
                        .iter()
                        .rev()
                        .enumerate()
                        .filter_map(|(k, x)| Some((st.sym(&s.names[(*x)?.0 as usize]), k as u32)))
                        .collect();
                    bind_ty(st, ty, &named, 0)
                }
            };
            elems.push(ty);
            s.components(&names[i..=i]);
        }
        s.leave_components(outer);
        Ok(c::Ty::Tuple {
            elems: elems.into(),
            proofs: proofs.into(),
        })
    }

    fn int_ty(&self, i: t::IntTy) -> c::Ty {
        let (width, signed) = self.int(i);
        let size = matches!(i, t::IntTy::Isize | t::IntTy::Usize);
        c::Ty::Int {
            width,
            signed,
            size,
        }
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

    /// [`Env::trait_bounds`] of the trait `tr` with the arguments, if one of
    /// its bounds has any.
    fn bounds_with_args(&self, st: &mut Store, tr: &t::TraitDecl) -> R<Option<TraitBounds>> {
        let mut bounds = self.env.bounds_of(self.d, tr);
        let (supers, assocs) = self.env.core_bounds(self.d, tr);
        let declared = supers.into_iter().chain(assocs.into_iter().map(|(_, b)| b));
        for (to, b) in bounds.all_mut().zip(declared) {
            to.args = self.tys(st, self.d.node, &b.args)?;
        }
        Ok(bounds.has_args().then_some(bounds))
    }

    /// A bound with its indices and the associated types it fixes
    /// (`core.ty.assoc`).
    fn bound(&self, st: &mut Store, node: t::NodeId, b: &t::TraitRef) -> R<c::Bound> {
        Ok(c::Bound {
            r#trait: self.path(b.r#trait),
            args: self.tys(st, node, &b.args)?.into(),
            indices: self.index_ids(st, node, &b.indices)?.into(),
            bindings: b
                .bindings
                .iter()
                .map(|(n, u)| Ok((n.into(), self.ty(st, node, *u)?)))
                .collect::<R<_>>()?,
        })
    }

    /// A bound on the receiver `recv`, a type parameter or `Self`: one whose
    /// trait's interface takes the receiver's snapshot type
    /// (`build_interface`) also fixes that hidden associated type to the
    /// receiver's own, so Core sees through it as the logic functions do
    /// (`core.ty.assoc`).
    fn bound_on(
        &self,
        st: &mut Store,
        node: t::NodeId,
        b: &t::TraitRef,
        recv: &str,
        supertrait: bool,
    ) -> R<c::Bound> {
        let mut out = self.bound(st, node, b)?;
        // The dictionary in Core's scope must use the same snapshots as
        // generic_binders, including Item = A and unconstrained outputs.
        let path = self.d.path_of(b.r#trait);
        if let Some(iface) = self.env.interfaces.get(path) {
            let mut bindings = out.bindings.to_vec();
            for n in &iface.assocs {
                if bindings.iter().any(|(m, _)| m == n) {
                    continue;
                }
                // a supertrait's associated type is that of the receiver
                let me = c::Ty::Param { name: recv.into() };
                if let Some(ty) = super_projection(self.env, n, me) {
                    bindings.push((n.into(), ty));
                    continue;
                }
                let snapshot = if n == RECEIVER_SNAPSHOT {
                    c::TmTree::Var { x: recv.into() }
                } else if argument_snapshot(n).is_some()
                    || assoc_snapshot(n).is_some_and(|m| {
                        // A supertrait with an open output obtains its
                        // snapshot from the selected implementation.
                        !supertrait || b.bindings.iter().any(|(a, _)| a == m)
                    })
                {
                    self.assoc_term(node, recv, path, &b.args, n)?
                } else {
                    continue;
                };
                let ty = c::LogicalTy::Ty {
                    r#type: c::tree::id(st, &snapshot),
                };
                bindings.push((n.into(), c::Ty::logical(ty)));
            }
            out.bindings = bindings.into();
        }
        Ok(out)
    }

    fn ty_params(&self, st: &mut Store, node: t::NodeId, ps: &[t::TyParam]) -> R<Vec<c::TyParam>> {
        ps.iter()
            .map(|p| {
                let bounds = p
                    .bounds
                    .iter()
                    .filter(|b| self.path(b.r#trait) != MODEL)
                    .map(|b| self.bound_on(st, node, b, &p.name, false))
                    .collect::<R<Vec<_>>>()?;
                Ok(c::TyParam {
                    any_level: p.bounds.iter().all(|b| {
                        let path = self.d.path_of(b.r#trait);
                        path == MODEL
                            || self
                                .env
                                .interfaces
                                .get(path)
                                .is_some_and(|iface| self.env.adt_slots(&iface.name).contains(&0))
                    }) && self
                        .env
                        .type_levels
                        .get(self.d.path_of(self.d.path))
                        .is_some_and(|sig| {
                            sig.params.iter().any(|(n, marked)| n == &p.name && *marked)
                        }),
                    name: p.name.clone().into(),
                    r#const: p.r#const,
                    bounds,
                    maybe_linear: p.maybe_linear,
                    maybe_local: p.maybe_local,
                    copy: p.copy,
                    phantom: false,
                    maybe_foreign: p.maybe_foreign,
                })
            })
            .collect()
    }

    /// A member call needs the same owner and indices whether the call
    /// is erased or executed. Only a selected concrete override can
    /// bypass the trait's member signature.
    fn call_target(
        &self,
        st: &mut Store,
        node: t::NodeId,
        callee: &t::Callee,
        types: Vec<c::Ty>,
        indices: Vec<c::Tm>,
        selected: Option<Selected>,
    ) -> R<c::Target> {
        let path = self.path(callee.item);
        Ok(match self.env.members.get(path.as_str()) {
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
                // a call that selects an implementation calls its own fn,
                // at the implementation's arguments and then the
                // member's, and so sees its signature as it wrote it
                // (`gen.trait.contract.restate`)
                if let Some(at) = selected
                    && let Some(f) = self
                        .env
                        .impl_members
                        .get(&at.path)
                        .and_then(|ms| ms.get(&m.name))
                {
                    let evidence =
                        self.override_evidence(st, node, callee, m.trait_arity, f, &types)?;
                    return Ok(c::Target {
                        callee: c::Callee::Fn {
                            g: f.clone().into(),
                        },
                        types: at.types.into_iter().chain(own.iter().cloned()).collect(),
                        indices: at.indices.into_iter().chain(own_indices).collect(),
                        evidence: evidence.into(),
                    });
                }
                let arity = Some(m.trait_arity);
                let evidence = self.call_evidence(st, node, callee, arity, &types, &indices)?;
                c::Target {
                    callee: c::Callee::Member {
                        r#trait: m.r#trait.clone().into(),
                        args: args.to_vec().into(),
                        m: m.name.clone().into(),
                        indices: indices.into(),
                    },
                    types: own.to_vec().into(),
                    indices: own_indices.into(),
                    evidence: evidence.into(),
                }
            }
            None => c::Target {
                evidence: self
                    .call_evidence(st, node, callee, None, &types, &[])?
                    .into(),
                callee: c::Callee::Fn { g: path },
                types: types.into(),
                indices: indices.into(),
            },
        })
    }

    /// Owners and bounds used for member selection require Core types.
    /// Other step parameters range over logical carriers, including
    /// types with no runtime representation.
    fn step_type(&self, i: usize, q: &t::TyParam) -> bool {
        let owner = self.env.members.get(self.d.path_of(self.d.path));
        owner.is_some_and(|m| i < m.trait_arity)
            || q.bounds.iter().any(|b| {
                let path = self.d.path_of(b.r#trait);
                path != MODEL && !self.env.interfaces.contains_key(path)
            })
    }

    /// A proof parameter has the same proposition in a caller's
    /// inference pattern and in the owner's leading Core needs entry.
    /// Carry the hole numbering across parameters in source order.
    fn proof_pattern(
        &self,
        p: &t::Param,
        mut scope: logic::Scope<'_>,
        holes: &mut Vec<holes::Hole>,
    ) -> R<c::TmTree> {
        scope.holes = Some(mem::take(holes));
        let prop = self.entry_type(self.d.node, p.ty, &mut scope)?;
        *holes = scope.holes.take().unwrap_or_default();
        Ok(prop)
    }

    /// Each name of a part of `f`'s result, with its place in the value
    /// `result` that Core returns: a proof returned beside the run-time
    /// parts is not in it, and a value of `gives` comes after them
    /// (`fn.contract.entries`).
    fn result_part_terms(&self, f: &t::FnDecl, result: &c::TmTree) -> Vec<(t::LocalId, c::TmTree)> {
        let split = self.split_result(f);
        let field = |i: usize| c::TmTree::Field {
            t: Arc::new(result.clone()),
            f: i.to_string(),
        };
        let parts = f.result_parts.iter().enumerate().filter_map(|(i, p)| {
            let term = match split {
                None => field(i),
                Some(layout) => match layout.data_slot(&self.d.tys, i)? {
                    (_, true) => result.clone(),
                    (j, false) => field(j),
                },
            };
            Some((*p, term))
        });
        let named = f.result.filter(|_| !self.value_gives(f).is_empty());
        parts.chain(named.map(|l| (l, field(0)))).collect()
    }

    fn sig(
        &self,
        st: &mut Store,
        f: &t::FnDecl,
        names: &[String],
        logical: &[t::LocalId],
        opened: &mut restate::Sites,
    ) -> R<(c::FnSig, Vec<holes::Hole>)> {
        let node = self.d.node;
        if f.attrs.erased {
            return unsupported(node, "a permission step");
        }
        // A trusted std fn with no body stays a Core fn with no body, as it
        // was before the typed tree said which are trusted; those bound to
        // Core's own rules never reach here.
        // A function of `std` that is a primitive of the core carries its
        // language item and has no body (`core.check.intrinsic`).
        let intrinsic = match &f.attrs.lang {
            None => None,
            // std's `abort(&Abort) -> !` ends the run (RFC 0080 D7)
            Some(item) if item == ABORT && f.body.is_none() => Some(c::Intrinsic::Abort),
            Some(item) if item == UNREACHABLE => None,
            // an ordinary Core function, whose mark type checking read
            Some(item)
                if t::PROJECTIONS.contains(&item.as_str())
                    && f.attrs.trusted
                    && f.body.is_some() =>
            {
                None
            }
            // std's grant of the roots to the entry is a trusted erased fn
            Some(item) if item == START && f.attrs.trusted && f.body.is_none() => None,
            Some(item)
                if matches!(
                    item.as_str(),
                    "ref.deref"
                        | "ref_mut.deref"
                        | "ref_mut.deref_mut"
                        | "ref_mut.freeze"
                        | "mem.range_slice"
                        | "mem.range_slice_mut"
                        | "foreign.get"
                        | "foreign.get_mut"
                        | "c.str.from_bytes"
                        | "c.str.first_bytes"
                ) && f.attrs.trusted
                    && f.body.is_none() =>
            {
                None
            }
            // the target's layout constants (`mach.value`)
            Some(item) if f.body.is_none() && mem_intrinsic(item).is_some() => {
                mem_intrinsic(item).map(|op| c::Intrinsic::Mem { op })
            }
            // an atomic step (`mach.atomic`)
            Some(item) if f.body.is_none() && atomic_op(item).is_some() => {
                atomic_op(item).map(|op| c::Intrinsic::Atomic { op })
            }
            Some(item) => match intrinsic_of_lang_item(item, self.d.ty(f.ret)) {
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
                None => return unsupported(node, "a language item the compiler does not bind"),
            },
        };
        // A proof parameter is a `needs` entry of Core's signature, before
        // the declared ones: proofs are erased (`types.proof`).
        let (proofs, runtime) = proof_params(self.d, f);
        let mut modeled: Vec<t::LocalId> = runtime.iter().map(|p| p.local).collect();
        // a parameter's or the result's type may be a tuple whose proof
        // components mention the parameters
        let runtime_locals = modeled.clone();
        let mut in_sig = logic::Scope::new(logical, &runtime_locals, names);
        let mut params = runtime
            .iter()
            .map(|p| {
                Ok((
                    names[p.local.0 as usize].clone(),
                    (mode(p.mode), self.ty_in(st, node, p.ty, Some(&mut in_sig))?),
                ))
            })
            .collect::<R<Vec<_>>>()?;
        // a value entry of `needs` is an ordinary parameter after the
        // written ones (`fn.contract.entries`)
        for q in f.needs.iter().filter(|q| self.value_entry(q.ty)) {
            if q.after.is_some() {
                return unsupported(node, "a value given back at another type");
            }
            params.push((
                names[q.local.0 as usize].clone(),
                (mode(q.mode), self.ty(st, node, q.ty)?),
            ));
            modeled.push(q.local);
        }
        // a value entry of `gives` is a part of the result after the
        // written one (`fn.contract.entries`): a named result is then the
        // first part of what Core returns
        let value_gives = self.value_gives(f);
        let result = match f.result {
            Some(l) if value_gives.is_empty() => {
                modeled.push(l);
                names[l.0 as usize].clone()
            }
            // no source name has a space
            _ if signature_names(f).iter().any(|x| x == "result") => "the result".into(),
            _ => "result".into(),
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
        let params_only = &modeled[..params.len()];
        let mut needs = vec![];
        let mut sig_holes = vec![];
        for p in &proofs {
            let prop = self.proof_pattern(
                p,
                logic::Scope::new(logical, params_only, names),
                &mut sig_holes,
            )?;
            needs.push(c::NeedsParam {
                name: names[p.local.0 as usize].clone(),
                ty: c::LogicalTy::Ty {
                    r#type: c::tree::id(st, &prop),
                },
            });
        }
        for q in f.needs.iter().filter(|q| !self.value_entry(q.ty)) {
            if q.after.is_some() {
                return unsupported(node, "a permission given back at another type");
            }
            let mut s = logic::Scope::new(logical, params_only, names);
            s.holes = Some(mem::take(&mut sig_holes));
            let ty = self.entry_type(node, q.ty, &mut s)?;
            if !s.openings.is_empty() {
                opened.insert(restate::Slot::Need(needs.len()), s.openings);
            }
            let ty = logic::entry_core(st, &ty);
            sig_holes = s.holes.take().unwrap_or_default();
            needs.push(c::NeedsParam {
                name: names[q.local.0 as usize].clone(),
                ty,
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
        // Erased results follow written gives. Both can refer to the
        // runtime component by its source name, at its projected type.
        let split = self.split_result(f);
        let returned = split.map(|layout| ("$returned".to_string(), layout.output));
        if !value_gives.is_empty() && (split.is_some() || f.ret_mode != t::Mode::Val) {
            return unsupported(node, "a value in `gives` beside a checked result");
        }
        for (name, ty) in f
            .gives
            .iter()
            .filter(|g| !self.value_entry(g.ty))
            .map(|g| (names[g.local.0 as usize].clone(), g.ty))
            .chain(returned)
        {
            let mut s = logic::Scope::new(logical, &modeled, names);
            s.parts = self.result_part_terms(f, &c::TmTree::Var { x: result.clone() });
            s.holes = Some(mem::take(&mut sig_holes));
            let ty = logic::entry_core(st, &self.entry_type(node, ty, &mut s)?);
            if !s.openings.is_empty() {
                opened.insert(restate::Slot::Give(gives.len()), s.openings);
            }
            sig_holes = s.holes.take().unwrap_or_default();
            gives.push((name, ty));
        }
        let mut sig = c::FnSig {
            type_params: self.ty_params(st, node, &f.type_params)?,
            generic,
            params,
            needs,
            // an accessor yields its result place in the result's mode
            // (`core.check.accessor-def`)
            ret: match f.ret_mode {
                t::Mode::Val if !value_gives.is_empty() => {
                    let mut elems = vec![self.ty(st, node, f.ret)?];
                    for g in &value_gives {
                        elems.push(self.ty(st, node, g.ty)?);
                    }
                    c::FnResult::Owned {
                        ty: c::Ty::tuple(elems),
                    }
                }
                t::Mode::Val => c::FnResult::Owned {
                    ty: self.returned_ty(st, node, f, &mut in_sig)?,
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
            c_abi: f.attrs.c_abi,
            drop_def: false,
            erased: f.attrs.erased || f.attrs.erase,
            intrinsic,
            closed: f
                .type_params
                .iter()
                .filter(|p| p.closed)
                .map(|p| p.name.clone())
                .collect(),
            module: (!self.d.module.is_empty()).then(|| self.d.module.clone()),
        };
        // A runtime call assigns its owned slot to a place. Logical
        // results must instead be bound by the call (core.syntax.functions).
        // Catch an unsplit signature here, even when it has no callers.
        if matches!(
            &sig.ret,
            c::FnResult::Owned {
                ty: c::Ty::Logical {
                    ty: c::LogicalTy::Ty { .. },
                    ..
                }
            }
        ) {
            return Err(Unsupported {
                node,
                construct: "a logical value in the runtime result slot".into(),
                internal: false,
                file: None,
                diagnostic: Some(SourceError {
                    file: self.d.file,
                    code: crate::codes::NOT_YET.0,
                    message: SourceMessage::Plain(
                        "returning a standalone logical value from a runtime function is not supported yet",
                    ),
                    help: "Use a logic function if the computation is entirely logical.".into(),
                }),
            });
        }
        let vars: Vec<_> = self
            .env
            .runtime_level_names(&sig.type_params)
            .into_iter()
            .enumerate()
            .map(|(i, n)| {
                (
                    n,
                    proverb_core::proof_kernel::Level::Param { index: i as u32 },
                )
            })
            .collect();
        if !vars.is_empty() {
            for ty in sig
                .generic
                .iter_mut()
                .chain(&mut sig.gives)
                .map(|(_, ty)| ty)
                .chain(sig.needs.iter_mut().map(|n| &mut n.ty))
            {
                if matches!(ty, c::LogicalTy::Ty { .. })
                    && let Some(mut t) = trees::prop_of(st, ty)
                {
                    self.env.field_levels(&mut t, &vars);
                    *ty = trees::prop(st, &t);
                }
            }
        }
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
    copy: &dyn Fn(&c::Ty) -> bool,
) -> R<(c::Stmt, BTreeMap<String, Arc<c::FnSig>>)> {
    let i = sig.intrinsic.take().expect("an intrinsic");
    // a memory operation (`size_of<T>()`, `mach.value`): the primitive is
    // the declaration itself without its `gives`, at its own type
    // parameters, and its result is what the kernel defines it to be
    // (`core.check.prim`)
    if let c::Intrinsic::Mem { .. } = i {
        let Some(item) = f.attrs.lang.as_deref() else {
            return unsupported(node, "a primitive operation without its language item");
        };
        if !matches!(sig.ret, c::FnResult::Owned { .. }) {
            return unsupported(node, "a primitive operation that returns a place");
        }
        let g = format!("${item}");
        let mut prim = sig.clone();
        prim.intrinsic = Some(i);
        prim.gives = vec![];
        prim.results = 0;
        let types = sig.type_params.iter().map(c::TyParam::arg).collect();
        // at the declaration's own logical parameters, moving each argument
        // and the result that is not `Copy`
        let indices = sig
            .generic
            .iter()
            .map(|(x, _)| c::tree::id(st, &c::TmTree::Var { x: x.clone() }))
            .collect();
        return Ok(prim_call_body(st, sig, g, types, indices, copy, prim));
    }
    let Some(key) = f
        .attrs
        .lang
        .as_deref()
        .and_then(|item| item.strip_prefix("intrinsic."))
        .and_then(|k| k.rsplit_once('.'))
        .map(|(k, _)| {
            if k.starts_with("convert.wrapping.") {
                "convert.wrapping"
            } else {
                k
            }
        })
    else {
        return unsupported(node, "a primitive operation without its language item");
    };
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
    Ok(prim_call_body(
        st,
        sig,
        g,
        List::new(),
        List::new(),
        &|_| true,
        prim,
    ))
}

/// `r := g(params; needs); return r`, each `gives` of `sig` a hole: the
/// body of a function that is the primitive `g` at the types `types` and
/// the logical indices `indices`, with what it gives proved from what the
/// primitive computes. A parameter and the result are copied where `copy`
/// says their type is `Copy`, and moved otherwise.
#[allow(clippy::too_many_arguments)]
fn prim_call_body(
    st: &mut Store,
    sig: &c::FnSig,
    g: String,
    types: List<c::Ty>,
    indices: List<c::Tm>,
    copy: &dyn Fn(&c::Ty) -> bool,
    prim: c::FnSig,
) -> (c::Stmt, BTreeMap<String, Arc<c::FnSig>>) {
    let take = |p: c::Place, t: &c::Ty| match copy(t) {
        true => c::Operand::Copy { p },
        false => c::Operand::Move { p },
    };
    let c::FnResult::Owned { ty: ret } = &sig.ret else {
        unreachable!("a primitive operation returns a value")
    };
    let r = "$r".to_string();
    let local = |x: &str| c::Place::Loc { x: x.to_string() };
    let call = c::RVal::Call {
        f: c::Target {
            callee: c::Callee::Fn {
                g: g.clone().into(),
            },
            types,
            indices,
            evidence: List::new(),
        },
        args: sig
            .params
            .iter()
            .map(|p| c::Arg::Val {
                o: take(local(&p.0), &p.1.1),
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
                o: take(local(&r), ret),
                gives,
            }),
        }),
    };
    (body, BTreeMap::from([(g, prim.into())]))
}

/// The primitive a language item `intrinsic.<op>.<mode>.<type>` names
/// (`mod.std.lang`, RFC 0018), with the integer type it is at; an
/// operation with no mode leaves `<mode>` out.
/// The machine operation a bodyless function of `foundation::mem` is, by
/// its language item.
fn mem_intrinsic(item: &str) -> Option<c::MemOp> {
    Some(match item {
        "mem.ptr_cast" => c::MemOp::PtrCast,
        "mem.offset" => c::MemOp::Offset,
        "mem.fresh_empty" => c::MemOp::FreshEmpty,
        "mem.reserve_system" => c::MemOp::ReserveSystem,
        "mem.return_system" => c::MemOp::ReturnSystem,
        "mem.enter_inline" => c::MemOp::EnterInline,
        "mem.leave_inline" => c::MemOp::LeaveInline,
        "mem.inline_bytes" => c::MemOp::InlineBytes,
        "mem.inline_block" => c::MemOp::InlineBlock,
        "mem.static_mark" => c::MemOp::StaticMark,
        "mem.static_storage" => c::MemOp::StaticStorage,
        "mem.static_unmark" => c::MemOp::StaticUnmark,
        "mem.via" | "mem.static_read" => c::MemOp::Via,
        "mem.via_mut" | "mem.static_write" => c::MemOp::ViaMut,
        "mem.load" => c::MemOp::Load,
        "mem.take" | "mem.finish" => c::MemOp::Take,
        "mem.store" | "mem.begin" => c::MemOp::Store,
        "mem.size_of" => c::MemOp::SizeOf,
        "mem.align_of" => c::MemOp::AlignOf,
        _ => return None,
    })
}

/// The atomic step a bodyless function of `foundation::corp::atomic` is, by
/// its language item (`mach.atomic`).
fn atomic_op(item: &str) -> Option<c::AtomicOp> {
    use c::AtomicOp as A;
    Some(match item.strip_prefix("atomic.")? {
        "load" => A::Load,
        "store" => A::Store,
        "swap" => A::Swap,
        "compare_exchange" => A::CompareExchange,
        "fetch_add" => A::Add,
        "fetch_sub" => A::Sub,
        "fetch_and" => A::And,
        "fetch_or" => A::Or,
        "fetch_xor" => A::Xor,
        "fetch_min" => A::Min,
        "fetch_max" => A::Max,
        "fence" => A::Fence,
        _ => return None,
    })
}

/// The order of atomic steps a struct stands for, by its language item.
fn atomic_order(item: &str) -> Option<c::Order> {
    Some(match item.strip_prefix("order.")? {
        "relaxed" => c::Order::Relaxed,
        "acquire" => c::Order::Acquire,
        "release" => c::Order::Release,
        "acq_rel" => c::Order::AcqRel,
        "seq_cst" => c::Order::SeqCst,
        _ => return None,
    })
}

fn intrinsic_of_lang_item(item: &str, ret: &t::Ty) -> Option<(c::Intrinsic, t::IntTy)> {
    use c::{ArithOp as A, CmpOp as C, Intrinsic as I, OpMode as M};
    let parts: Vec<&str> = item.strip_prefix("intrinsic.")?.split('.').collect();
    let mode = |m: &str| match m {
        "proved" => Some(M::Proved),
        "wrapping" => Some(M::Wrapping),
        "overflowing" => Some(M::Overflowing),
        _ => None,
    };
    let (i, ty) = match parts.as_slice() {
        ["convert", "wrapping", ty, dst] if matches!(ret,t::Ty::Int(i) if *i == intrinsic_integer(dst)?) => {
            (I::Convert { mode: M::Wrapping }, *ty)
        }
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
    Some((i, intrinsic_integer(ty)?))
}

fn intrinsic_integer(ty: &str) -> Option<t::IntTy> {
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
    Some(ty)
}

/// Locals bound directly in logic. Value entries lower to ordinary
/// parameters and result parts, including those erased after checking.
fn contract_locals(d: &t::TypedDecl, f: &t::FnDecl) -> Vec<t::LocalId> {
    f.generic
        .iter()
        .map(|g| g.0)
        .chain(
            f.params
                .iter()
                .filter(|p| t::is_evidence(&d.tys, p.ty))
                .map(|p| p.local),
        )
        .chain(
            f.needs
                .iter()
                .filter(|q| !entries::value_entry(d, q.ty))
                .map(|q| q.local),
        )
        .chain(f.logical_results.iter().copied())
        .chain(
            f.gives
                .iter()
                .filter(|g| !entries::value_entry(d, g.ty))
                .map(|g| g.local),
        )
        .collect()
}

/// A function's parameters whose types are proofs, which Core takes as
/// `needs` entries, and its run-time ones.
fn proof_params<'f>(d: &t::TypedDecl, f: &'f t::FnDecl) -> (Vec<&'f t::Param>, Vec<&'f t::Param>) {
    f.params.iter().partition(|p| t::is_evidence(&d.tys, p.ty))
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
    pub node: t::NodeId,
    /// The expression producing an assigned value. The destination can
    /// belong to an enclosing let, assignment or branching expression.
    value: t::NodeId,
    pub children: Vec<Vec<Origin>>,
}

/// The origins of a body: one per statement of its chain.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Origins {
    /// Bounds obligations may occur inside operands of the same statement.
    pub bounds: BTreeMap<u32, t::NodeId>,
    /// The ranges whose bounds are stated as facts, each fact's statement
    /// having the range as its node.
    pub ranges: Vec<t::NodeId>,
    /// Uses of unavailable opaque locals whose lowered type is Copy.
    pub moved_reads: Vec<t::NodeId>,
    /// Where the strategy that fills a hole is written.
    pub strategies: BTreeMap<u32, t::NodeId>,
    /// The holes of the function's `gives`, proved where a try block that
    /// is its result is left (`ops.try.block`).
    pub guarantees: BTreeSet<u32>,
    pub chain: Vec<Origin>,
}

impl Origins {
    /// The node of the statement a core error's path names: `[n]` is the
    /// `n`th statement of the chain, `[n, i, ..]` the rest of the path in
    /// the `i`th chain statement `n` holds.
    pub fn node_at(&self, path: &[u32]) -> Option<t::NodeId> {
        self.origin_at(path).map(|o| o.node)
    }

    pub(crate) fn value_at(&self, path: &[u32]) -> Option<t::NodeId> {
        self.origin_at(path).map(|o| o.value)
    }

    fn origin_at(&self, path: &[u32]) -> Option<&Origin> {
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

/// An unsigned `a / m`, `a % m` or `a & m`: the values of its operands and
/// their type.
struct Operation {
    op: c::ArithOp,
    a: c::Tm,
    m: c::Tm,
    ty: c::Ty,
}

/// A statement waiting for the rest of its block.
enum Frame {
    Var {
        x: String,
        ty: c::Ty,
    },
    Assign {
        p: c::Place,
        r: c::RVal,
        value: t::NodeId,
    },
    End {
        x: String,
    },
    /// End the plain value in a place (`clear`, RFC 0032).
    Clear {
        p: c::Place,
    },
    /// Name the logical value a place holds, which stays there
    /// (`core.check.bind`): a proof bound by a pattern.
    Bind {
        x: String,
        p: c::Place,
    },
    /// Open a struct or tuple place, so its fields move one by one.
    Unpack {
        p: c::Place,
    },
    /// Close an open struct whose fields are all whole (`core.check.pack`).
    Pack {
        p: c::Place,
    },
    /// Open a whole owned `!Discard` struct and consume its obligation
    /// (`core.check.destruct`): a by-value pattern takes it apart.
    /// Open a trait value place for the rest of the path
    /// (`core.any.open`), which ends in jumps out of it.
    OpenAny {
        p: c::Place,
        ty: c::Ty,
        types: Vec<String>,
    },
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
        o: c::Operand,
        v: String,
        proof: c::Tm,
        h: String,
        binds: Vec<String>,
    },
    /// Move an owned enum whose variant a guarded arm tested (`Case` by
    /// value): the rest of the block is the tested variant's arm, which
    /// binds its payload; every other arm is already closed (an `absurd`).
    Commit {
        o: c::Operand,
        h: String,
        v: String,
        /// Each variant in declaration order, with its binders and, for
        /// every variant but `v`, its closed arm.
        arms: Vec<(String, Vec<String>, Option<Closed>)>,
    },
    /// A fact: `let x: @P := t`.
    LetE {
        x: String,
        ty: c::LogicalTy,
        value: c::Tm,
    },
    /// One arm exits. The continuation is in the other arm, where
    /// the checker still has the case evidence (logic.facts.flow).
    Guard {
        o: c::Operand,
        h: String,
        continues_on_true: bool,
        exit: Closed,
    },
    /// A join point: the rest of the block is its body.
    Join {
        j: String,
        listed: Vec<c::Listed>,
        /// The proofs each jump passes.
        params: Vec<(String, c::LogicalTy)>,
        rest: Closed,
    },
    /// A join point whose code is already written: the rest of the block
    /// jumps to it, and is not the code after it.
    Shared {
        j: String,
        listed: Vec<c::Listed>,
        params: Vec<(String, c::LogicalTy)>,
        body: Closed,
    },
    /// A lexical borrow of a path. The name is a Core local for the
    /// duration of the hold, so reborrows are rooted in that local.
    Enter {
        v: String,
        f: c::Target,
        x: String,
        args: Vec<c::Arg>,
        binds: Vec<String>,
    },
    Hold {
        x: String,
        exclusive: bool,
        p: c::Place,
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
        listed: Vec<c::Listed>,
        exit_listed: Vec<c::Listed>,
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
const START: &str = "start";

/// A form whose value comes from more than one arm.
fn arms(e: &t::Expr) -> bool {
    matches!(
        e.kind,
        t::ExprKind::Block(_)
            | t::ExprKind::If { .. }
            | t::ExprKind::IfLet { .. }
            | t::ExprKind::Match { .. }
            | t::ExprKind::TryBlock { .. }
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

/// Keep arm origins in the same order as Core's alternatives, even when
/// one of them contains the continuation of the enclosing block.
fn bool_case(o: c::Operand, h: String, yes: Closed, no: Closed) -> (c::Stmt, Vec<Vec<Origin>>) {
    (
        c::Stmt::Case {
            o,
            h,
            arms: vec![
                ("true".into(), (None, yes.0)),
                ("false".into(), (None, no.0)),
            ],
        },
        vec![yes.1, no.1],
    )
}

/// Whether one arm binds a part by value, or leaves it in place with `_`,
/// where another arm tests a variant at or inside it (`Item(Ready(t))`
/// and `Item(rest)`, `V(t)` and `_`), as paths of components.
fn binds_above_a_test(arms: &[t::Arm]) -> bool {
    fn walk(
        p: &t::Pat,
        at: &mut Vec<usize>,
        tests: &mut Vec<Vec<usize>>,
        binds: &mut Vec<Vec<usize>>,
    ) {
        let parts: &[t::Pat] = match &p.kind {
            t::PatKind::Bind { mode, sub, .. } => {
                if *mode == t::BindMode::ByValue && !at.is_empty() {
                    binds.push(at.clone());
                }
                if let Some(sub) = sub {
                    walk(sub, at, tests, binds);
                }
                return;
            }
            t::PatKind::Or(alts) => {
                for a in alts {
                    walk(a, at, tests, binds);
                }
                return;
            }
            t::PatKind::Deref(inner) => return walk(inner, at, tests, binds),
            // a wildcard leaves its part in place, which the arm's code
            // may still use whole
            t::PatKind::Wild => {
                binds.push(at.clone());
                return;
            }
            t::PatKind::Variant { fields, .. } => {
                tests.push(at.clone());
                fields
            }
            t::PatKind::Tuple(fields) => fields,
            t::PatKind::Struct { fields, .. } => {
                for (i, (_, f)) in fields.iter().enumerate() {
                    at.push(i);
                    walk(f, at, tests, binds);
                    at.pop();
                }
                return;
            }
            _ => return,
        };
        for (i, f) in parts.iter().enumerate() {
            at.push(i);
            walk(f, at, tests, binds);
            at.pop();
        }
    }
    let (mut tests, mut binds) = (vec![], vec![]);
    for a in arms {
        walk(&a.pat, &mut vec![], &mut tests, &mut binds);
    }
    binds.iter().any(|b| tests.iter().any(|t| t.starts_with(b)))
}

/// The variant of `p` whose payload `q` is a part of.
fn tested_variant(q: &c::Place, p: &c::Place) -> Option<String> {
    match q {
        c::Place::Payload { p: inner, variant } if **inner == *p => Some(variant.clone()),
        c::Place::Field { p: inner, .. } | c::Place::Payload { p: inner, .. } => {
            tested_variant(inner, p)
        }
        _ => None,
    }
}

/// `q`, a part of the payload of variant `v` of `p`, as the same part of
/// the payload moved into `xs`: its component `i` is the local `xs[i]`.
fn rebased(q: &c::Place, p: &c::Place, v: &str, xs: &[(String, c::Ty)]) -> Option<c::Place> {
    match q {
        c::Place::Field { p: inner, f } if matches!(&**inner, c::Place::Payload { p: whole, variant } if **whole == *p && variant == v) =>
        {
            let i: usize = f.parse().ok()?;
            Some(c::Place::Loc {
                x: xs.get(i)?.0.to_string(),
            })
        }
        c::Place::Field { p: inner, f } => Some(c::Place::Field {
            p: Box::new(rebased(inner, p, v, xs)?),
            f: f.clone(),
        }),
        c::Place::Payload { p: inner, variant } => Some(c::Place::Payload {
            p: Box::new(rebased(inner, p, v, xs)?),
            variant: variant.clone(),
        }),
        _ => None,
    }
}

fn close(frames: Vec<(t::NodeId, Frame)>, tail: Closed) -> Closed {
    // Frames wrap their continuation from last to first. Keep the
    // origins reversed as well, so each statement costs one push
    // instead of copying the entire suffix. Restore source order
    // whenever the chain becomes a child or leaves this function.
    fn reverse(mut chain: Vec<Origin>) -> Vec<Origin> {
        chain.reverse();
        chain
    }

    let tail = (tail.0, reverse(tail.1));
    let closed = frames
        .into_iter()
        .rev()
        .fold(tail, |(rest, chain), (node, f)| {
            let rest = Box::new(rest);
            let value = match &f {
                Frame::Assign { value, .. } => *value,
                _ => node,
            };
            let (stmt, children, mut chain) = match f {
                Frame::Var { x, ty } => (c::Stmt::Var { x, ty, rest }, vec![], chain),
                Frame::Assign { p, r, .. } => (c::Stmt::Assign { p, r, rest }, vec![], chain),
                Frame::End { x } => (c::Stmt::EndE { x, rest }, vec![], chain),
                Frame::Clear { p } => (c::Stmt::Clear { p, rest }, vec![], chain),
                Frame::Unpack { p } => (c::Stmt::Unpack { p, rest }, vec![], chain),
                Frame::Bind { x, p } => (c::Stmt::Bind { x, p, rest }, vec![], chain),
                Frame::Select { p, v, proof } => {
                    (c::Stmt::Select { p, v, proof, rest }, vec![], chain)
                }
                Frame::SelectVal {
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
                Frame::Pack { p } => (
                    c::Stmt::Pack {
                        p,
                        proofs: vec![],
                        rest,
                    },
                    vec![],
                    chain,
                ),
                Frame::OpenAny { p, ty, types } => (
                    c::Stmt::OpenAny {
                        p,
                        ty,
                        types,
                        logicals: vec![],
                        body: rest,
                    },
                    vec![],
                    chain,
                ),
                Frame::Destruct { p } => (c::Stmt::Destruct { p, rest }, vec![], chain),
                Frame::Enter {
                    v,
                    f,
                    x,
                    args,
                    binds,
                } => (
                    c::Stmt::Enter {
                        v,
                        f,
                        x,
                        args,
                        binds,
                        rest,
                    },
                    vec![],
                    chain,
                ),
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
                Frame::LetE { x, ty, value } => {
                    (c::Stmt::LetE { x, ty, value, rest }, vec![], chain)
                }
                Frame::Commit { o, h, v, arms } => {
                    let mut live = Some((*rest, reverse(chain)));
                    let mut stmts = vec![];
                    let mut children = vec![];
                    for (w, binds, closed) in arms {
                        let (stmt, origin) = match closed {
                            Some(closed) => closed,
                            None => {
                                debug_assert_eq!(w, v);
                                live.take().expect("one arm continues")
                            }
                        };
                        stmts.push((w, (Some(binds), stmt)));
                        children.push(origin);
                    }
                    (c::Stmt::Case { o, h, arms: stmts }, children, vec![])
                }
                Frame::Guard {
                    o,
                    h,
                    continues_on_true,
                    exit,
                } => {
                    let live = (*rest, reverse(chain));
                    let (stmt, children) = if continues_on_true {
                        bool_case(o, h, live, exit)
                    } else {
                        bool_case(o, h, exit, live)
                    };
                    (stmt, children, vec![])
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
                    vec![reverse(chain), rchain],
                    vec![],
                ),
                Frame::Shared {
                    j,
                    listed,
                    params,
                    body: (b, bchain),
                } => (
                    c::Stmt::Join {
                        j,
                        listed,
                        params,
                        body: Box::new(b),
                        rest,
                    },
                    vec![bchain, chain],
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
                    vec![bchain, reverse(chain)],
                    vec![],
                ),
            };
            chain.push(Origin {
                node,
                value,
                children,
            });
            (stmt, chain)
        });
    (closed.0, reverse(closed.1))
}

/// The entries written with `#` as anything but a local, which are
/// evaluated with the call's arguments, after them.
fn passed(entries: &[t::Entry]) -> Vec<&t::Expr> {
    let passed = entries.iter().filter_map(|e| match e {
        t::Entry::Passed(arg) => Some(&**arg),
        _ => None,
    });
    passed.collect()
}

/// Explicit arguments reserve their places before any implicit choice.
/// Keep the original slot so Core always receives declaration order.
fn ordered_entries(entries: &[t::Entry]) -> impl Iterator<Item = (usize, &t::Entry)> {
    let explicit = |e: &&t::Entry| {
        matches!(
            e,
            t::Entry::Perm {
                explicit: Some(_),
                ..
            }
        )
    };
    let all = || entries.iter().enumerate();
    all()
        .filter(move |(_, e)| explicit(e))
        .chain(all().filter(move |(_, e)| !explicit(e)))
}

impl Types<'_> {
    /// Compare tuple elements recursively. For a struct,
    /// enum or permission, require the same path and arguments and
    /// matching index terms (for example, two uses of `Alive<k>`).
    fn same_ty(&self, a: t::TyId, b: t::TyId) -> bool {
        if a == b {
            return true;
        }
        let d = self.d;
        match (d.ty(a), d.ty(b)) {
            (t::Ty::Tuple(xs), t::Ty::Tuple(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.same_ty(*x, *y))
            }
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

    /// A permission moved into a binding written at another type it cannot
    /// be moved to (`perm.index-eq`).
    fn mismatched_permission(&self, node: t::NodeId) -> Unsupported {
        Unsupported {
            node,
            construct: "a permission at another type".into(),
            internal: false,
            file: None,
            diagnostic: Some(SourceError {
                file: self.d.file,
                code: crate::codes::PERMISSION_NOT_IN_SCOPE.0,
                message: SourceMessage::Plain("the permission does not match its binding"),
                help: "Check the permission type and its indices against the value being bound."
                    .into(),
            }),
        }
    }

    /// No local in scope gives a value entry of a call's `needs`
    /// (`fn.contract.entries`).
    fn not_mut_entry(&self, node: t::NodeId, name: &str) -> Unsupported {
        Unsupported {
            node,
            construct: "an entry lent by `&mut` that is not `mut`".into(),
            internal: false,
            file: None,
            diagnostic: Some(SourceError {
                file: self.d.file,
                code: crate::codes::PERMISSION_NOT_IN_SCOPE.0,
                message: SourceMessage::NotMut(name.into()),
                help: format!("Declare it `mut {name}` to lend it by `&mut`."),
            }),
        }
    }

    fn taken_entry(&self, node: t::NodeId, ty: t::TyId) -> Unsupported {
        Unsupported {
            node,
            construct: "an entry that finds its permission taken".into(),
            internal: false,
            file: None,
            diagnostic: Some(SourceError {
                file: self.d.file,
                code: crate::codes::PERMISSION_NOT_IN_SCOPE.0,
                message: SourceMessage::TakenEntry(self.written(ty).into()),
                help: "Only entries that borrow it with `&` can share one permission. \
                       Pass another one with `# (..)`, or add it to this function's `needs`."
                    .into(),
            }),
        }
    }

    fn missing_entry(&self, node: t::NodeId, ty: t::TyId, mode: t::Mode) -> Unsupported {
        Unsupported {
            node,
            construct: "a missing entry".into(),
            internal: false,
            file: None,
            diagnostic: Some(SourceError {
                file: self.d.file,
                code: crate::codes::PERMISSION_NOT_IN_SCOPE.0,
                message: SourceMessage::MissingEntry(mode, self.written(ty).into()),
                help: "Pass the value with `# (..)`, or add it to this function's `needs`.".into(),
            }),
        }
    }

    /// What the `drop` of a value of type `of` gave is let go, though it must
    /// be consumed (`values.drop.call`).
    fn lost_give(&self, node: t::NodeId, of: t::TyId, gives: t::TyId, which: &str) -> Unsupported {
        let (of, gives) = (self.written(of), self.written(gives));
        Unsupported {
            node,
            construct: "an unconsumed linear value".into(),
            internal: false,
            file: None,
            diagnostic: Some(SourceError {
                file: self.d.file,
                code: crate::codes::UNCONSUMED_LINEAR.0,
                message: SourceMessage::Text(
                    format!("the `drop` of `{of}` runs here and gives `{gives}`, {which}").into(),
                ),
                help: format!(
                    "List `{gives}` in this function's `gives`, or pass it on to a call that takes it."
                ),
            }),
        }
    }

    /// The error of a value of type `ty` that ends where what its `drop`
    /// borrows is missing (`values.drop.call`), from that of the call.
    fn unmet_drop(&self, mut e: Unsupported, ty: t::TyId) -> Unsupported {
        if let Some(found) = &mut e.diagnostic
            && let SourceMessage::MissingEntry(mode, needed) = &found.message
        {
            let borrow = if *mode == t::Mode::Mut { "&mut " } else { "&" };
            let text = format!(
                "a value of type `{}` is dropped here and its `drop` needs `{borrow}{needed}`",
                self.written(ty)
            );
            found.message = SourceMessage::Text(text.into());
            found.help =
                "Add it to this function's `needs`, or move the value to where it is held.".into();
        }
        e
    }

    /// A logical argument of a type, for a message: a local by its name, a
    /// number as it is.
    fn written_index(&self, term: t::TermId) -> String {
        match (&self.d.term(term).kind, &self.d.kind) {
            (t::ExprKind::Lit(t::Lit::Int(n)), _) => n.clone(),
            (t::ExprKind::Local(l), t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f)) => {
                f.locals[l.0 as usize].name.clone()
            }
            _ => "_".into(),
        }
    }

    /// `ty` as the source writes it, for a message: a declared type by
    /// its own name, with its arguments.
    fn written(&self, ty: t::TyId) -> String {
        let list = |tys: &[t::TyId]| tys.iter().map(|&t| self.written(t)).collect::<Vec<_>>();
        match self.d.ty(ty) {
            t::Ty::Adt {
                path,
                args,
                indices,
                ..
            } => {
                let path = self.d.path_of(*path);
                let name = path.rsplit("::").next().unwrap_or(path);
                let mut of: Vec<String> = indices.iter().map(|&i| self.written_index(i)).collect();
                of.extend(list(args));
                if of.is_empty() {
                    name.to_owned()
                } else {
                    format!("{name}<{}>", of.join(", "))
                }
            }
            t::Ty::Tuple(parts) => format!("({})", list(parts).join(", ")),
            t::Ty::Param(name) => name.clone(),
            t::Ty::Int(i) => format!("{i:?}").to_lowercase(),
            t::Ty::Bool => "bool".into(),
            t::Ty::Char => "char".into(),
            t::Ty::Str => "str".into(),
            // The lowered receiver may be the private representation of
            // a Some result. Name the public trait that declares the entry.
            t::Ty::Assoc {
                r#trait,
                name,
                args,
                ..
            } => {
                if let Some(&receiver) = args.first()
                    && let t::Ty::Param(param) = self.d.ty(receiver)
                {
                    return format!("{param}::{name}");
                }
                let path = self.d.path_of(*r#trait);
                format!("{}::{name}", path.rsplit("::").next().unwrap_or(path))
            }
            _ => "_".into(),
        }
    }
}

/// What elaboration knows of the locals at a point: those in scope, in
/// declaration order, those whole there, and those open
/// (`values.open.move`). A local in neither is moved-out or unavailable.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Flow {
    /// Immutable bindings declared without a value. True means assigned
    /// on at least one incoming path, even if moved out since then.
    once: BTreeMap<String, bool>,
    scope: Vec<String>,
    whole: BTreeSet<String>,
    open: BTreeMap<String, Opened>,
    /// For each kept binding, what was written on this path since its
    /// current proof was bound (`logic.kept`).
    dirty: Stale,
    /// What the paths to here wrote. The difference to another point on the
    /// way is what they wrote since (`elab.loop.writes`, `elab.join`).
    written: Writes,
}

/// The fields of an open place that are not whole; the others are.
type Opened = BTreeMap<String, Part>;

/// A field of an open place that is not whole.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Part {
    Moved,
    Open(Opened),
}

/// Whether nothing was moved out of an open place, at any depth.
fn all_there(open: &Opened) -> bool {
    open.values()
        .all(|part| matches!(part, Part::Open(inner) if all_there(inner)))
}

/// The statements of one path through a body, from its start or from an
/// arm's.
struct Seg {
    frames: Vec<(t::NodeId, Frame)>,
    flow: Flow,
    /// The statement that ended the path, after which nothing runs.
    tail: Option<Closed>,
    /// The logical value each run-time local that a type names has here,
    /// by the local (see `Body::name_values`). A path starts with its
    /// parent's: what a path binds is not bound past its end.
    values: BTreeMap<String, String>,
    /// The proof that this path hands on under each name that a `let` after
    /// a form with branches gives it (`fn.contract.tail.branches`).
    given: BTreeMap<t::LocalId, String>,
}

impl Seg {
    fn new(flow: Flow) -> Seg {
        Seg {
            frames: vec![],
            flow,
            tail: None,
            values: BTreeMap::new(),
            given: BTreeMap::new(),
        }
    }

    /// The path as an arm, which has ended.
    fn arm(self) -> Arm {
        let tail = self.tail.expect("an arm ends");
        let frames = self.frames;
        Arm { frames, tail }
    }
}

/// The statements of an arm that has ended.
struct Arm {
    frames: Vec<(t::NodeId, Frame)>,
    tail: Closed,
}

impl Arm {
    fn close(self) -> Closed {
        close(self.frames, self.tail)
    }
}

/// What the template of a kept binding reads at its current value.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Source {
    /// A local of the run-time code, by its name.
    Place(String),
    /// A kept binding that holds a value of the logic.
    Value(t::LocalId),
}

/// For each kept binding, the sources its template reads that were written
/// after its proof was bound: it proves the template at their earlier
/// values (`logic.kept`).
type Stale = BTreeMap<t::LocalId, BTreeSet<Source>>;

/// What the proposition of a kept binding's proof rests on, which goes with
/// the proof where paths meet.
#[derive(Clone, Default)]
struct Basis {
    /// The names of the values that some sources had where it was bound.
    past: BTreeMap<Source, String>,
    /// The names of the facts that prove what its template needs
    /// ([`Read::needs`]), at the values it is about. None where the binding
    /// had no template yet: the search finds them where the proof is passed.
    needs: Option<Vec<String>>,
}

/// A logical term of the body, as read where a statement stands.
struct Read {
    term: c::TmTree,
    openings: Vec<opening::Opening>,
    /// What its calls need, each after those it names itself.
    needs: Vec<Need>,
}

/// What a call in a logical term needs: in `xs[at] === top`, `at < xs.len()`.
struct Need {
    /// The name that the term has for the proof.
    name: String,
    prop: c::TmTree,
    /// The hole that its proof is, and the expression that left it.
    left: Option<(u32, t::NodeId)>,
    /// The proof, which leaves to the search what is still to be found.
    proof: c::TmTree,
}

impl Read {
    /// The current values and the holes in it.
    fn holes(&self) -> impl Iterator<Item = (u32, Option<String>)> {
        let needs = self.needs.iter().flat_map(|need| need.prop.holes());
        needs.chain(self.term.holes())
    }

    /// Whether it reads the logical variable `x`.
    fn mentions(&self, x: &str) -> bool {
        let needs = self.needs.iter().map(|need| &need.prop);
        needs
            .chain([&self.term])
            .any(|t| t.any_var(&|y: &str| y == x))
    }

    /// The names it has for the proofs of its needs.
    fn needs(&self) -> Vec<String> {
        self.needs.iter().map(|need| need.name.clone()).collect()
    }

    /// Its needs, then the proposition itself, which `x` proves: the
    /// parameters that carry the proof.
    fn entry(&self, x: &str) -> impl Iterator<Item = (String, &c::TmTree)> {
        let needs = (self.needs.iter()).map(|need| (need.name.clone(), &need.prop));
        needs.chain([(x.to_string(), &self.term)])
    }

    /// Write `values` in place of the current values with their numbers.
    fn fill(&mut self, values: &[(u32, c::TmTree)]) {
        for need in &mut self.needs {
            need.prop = need.prop.fill(values);
            need.proof = need.proof.fill(values);
        }
        self.term = self.term.fill(values);
    }
}

/// The logical parameters of a join point, a loop or its exit.
type LogicalParams = Vec<(String, c::LogicalTy)>;

/// Where a kept binding is declared.
#[derive(Clone)]
struct Declared {
    /// Its name there, before it is assigned again.
    name: String,
    /// The number of loops around it: one it is declared outside of carries
    /// it if it assigns it (`logic.kept.loop`).
    loops: usize,
}

/// What a jump to a join point leaves with of the kept bindings
/// ([`Body::join_kept`]).
struct Edge {
    /// The hole its arguments for them are written in place of.
    id: u32,
    /// The current proof or value of each, and what it rests on.
    proofs: BTreeMap<t::LocalId, (String, Basis)>,
    /// What was written since each was bound.
    dirty: Stale,
}

/// Where a value goes.
#[derive(Clone)]
enum Dest {
    SplitReturn,
    /// The function's return, whose first parts are its logical results
    /// ([`Body::return_results`]).
    Results,
    Discard,
    /// A proof produced by an expression with runtime control flow.
    Proof(t::LocalId),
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
    /// A try block's, which only its own `?`s leave by its label: an
    /// unlabeled `break` or `continue` is of the loop around it
    /// (`ops.try.control`).
    try_block: bool,
    /// Whether the code being elaborated is the loop's `else` block, which
    /// is outside the loop: an unlabeled `break` or `continue` there is of
    /// the loop around it (`ops.loop.gives`).
    in_else: bool,
    l: String,
    dest: Dest,
    depth: usize,
    /// The block depth the loop is at: an alias held inside its body is
    /// released at each jump out of an iteration.
    level: usize,
    conts: Vec<Flow>,
    breaks: Vec<Flow>,
    /// Owned locals to drop wherever an exit still has them whole.
    exit_drops: Vec<String>,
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
    /// The kept bindings some `break` leaves stale: the exit takes the
    /// earlier values as parameters before the proof, as a join point
    /// does ([`Body::kept_param`]).
    stale: Stale,
    /// The same, as found on this pass.
    stale_found: Stale,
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

/// How a loop's body is passed through.
enum Passes {
    /// Any number of times, with nothing carried.
    Plain,
    /// Any number of times, carrying a `for` loop's proof.
    Carrying(Box<Carried>),
    /// Once: a try block's body, which every path leaves (`ops.try.block`).
    Once,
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
/// (`LoopCx::carry`). The proof is stated as the signature of the law
/// `step` states the proof it takes, as `within_start`'s and
/// `within_step`'s results are: an implementation that writes `within` out
/// there shows it to the body (`gen.trait.contract.restate`).
struct Carried {
    origin: String,
    param: String,
    within: c::TmTree,
    step: c::TmTree,
    local: String,
    head: String,
    node: t::NodeId,
    ty: t::TyId,
    init: c::TmTree,
}

/// The proposition of `within_step`'s argument `w`, from the law's type at
/// its first two arguments: `(item) -> (a) -> (w: within(o, b)) -> ..`.
/// None where it mentions `item` or `a`.
fn proof_the_law_takes(law: &c::TmTree) -> Option<c::TmTree> {
    let c::TmTree::Pi { body: after, .. } = law else {
        return None;
    };
    let c::TmTree::Pi { body: proof, .. } = &**after else {
        return None;
    };
    let c::TmTree::Pi { domain, .. } = &**proof else {
        return None;
    };
    holes::unshift(domain, 2)
}

/// How an arm ends when its code does not.
enum Exit {
    Jump(String),
    Continue(usize),
}

#[derive(Clone)]
struct ScopeExit {
    exclusive: bool,
    target: c::Target,
    /// The block's own place for the permission `enter` gave, which has no
    /// name in the source (`ops.using.deed`).
    place: String,
    /// The type of that permission, which the exit call takes.
    held: c::Ty,
    /// The exit takes no permission but the proof that its period is over
    /// (`ops.using.period`): `place` and `held` are the period's.
    during: bool,
    /// The periods of the scope's block, all of which end before the first
    /// of its scopes is exited (`ops.using.period.one`).
    periods: std::sync::Arc<[PeriodEnd]>,
}

/// What makes a type implement a trait whose functions `using` calls.
struct Met {
    r#trait: String,
    of: c::Ty,
    /// The implementation, where one is declared for the type.
    selected: Option<Selected>,
    evidence: c::Ev,
}

/// How a `Period` that a `using` block began ends.
#[derive(Clone)]
struct PeriodEnd {
    target: c::Target,
    /// The block's place for the permission `begin` gave, and its type.
    place: String,
    held: c::Ty,
    node: t::NodeId,
}

/// The scopes of one `using` head once entered: the local bound to what
/// `enter` yields, or a tuple's scopes, each entered on its own.
enum Entered {
    One(String),
    Tuple(Vec<Entered>),
}

/// The value a held accessor's place wraps ([`Wraps`]).
#[derive(Clone)]
struct Wrapped {
    /// The entry's local, `view.f === p`.
    given: String,
    field: String,
    ty: t::TyId,
    of: WrappedValue,
}

/// A scope whose field is known to be another value: `given`, a proof of
/// `field === of` at `ty`, and the scope's model with [`WRAPPED`] for
/// the field.
struct ScopeWraps {
    given: c::TmTree,
    ty: c::TmTree,
    field: c::TmTree,
    of: c::TmTree,
    scope: c::TmTree,
}

/// Stands for the wrapped field in a [`ScopeWraps`]; no local has the name.
const WRAPPED: &str = "$wrapped";

/// The head of an application and its arguments, in order.
fn applied(t: &c::TmTree) -> Option<(c::TmTree, Vec<c::TmTree>)> {
    let mut args = vec![];
    let mut t = t;
    while let c::TmTree::App { f, a } = t {
        args.push((**a).clone());
        t = f;
    }
    args.reverse();
    matches!(t, c::TmTree::Const { .. }).then(|| (t.clone(), args))
}

#[derive(Clone)]
enum WrappedValue {
    /// A local lent whole by `&`, which stays as it is while held.
    Shared(c::Place),
    /// The snapshot, taken before the call, of another place.
    Before(String),
}

struct Body<'a> {
    st: &'a mut Store,
    tys: Types<'a>,
    /// The logical locals the body defines (`let x = t`), with their
    /// values: a call's indices and types name a value, not the local,
    /// since Core compares types without unfolding definitions.
    let_values: Vec<(String, c::Tm)>,
    /// The names a call returned as the caller's own result binds its
    /// logical results to.
    fresh_results: Vec<String>,
    /// What that call calls, and its arguments: its result's type is the
    /// declared one at these.
    fresh_call: Option<(c::Target, Vec<c::Arg>)>,
    /// The permissions calls with logical results gave: the type of each,
    /// which may name those results, is the one its local was declared at.
    given_with_results: BTreeSet<t::LocalId>,
    /// What the body's blocks and forms with branches hand on, by form, and
    /// the local each entry on the way goes to (`fn.contract.tail`).
    passed_on: &'a [t::PassedOn],
    passed_to: BTreeMap<t::LocalId, t::LocalId>,
    /// The proofs that a `let` names of the form with branches at the node,
    /// until its join point is made.
    naming: BTreeMap<t::NodeId, Vec<t::LocalId>>,
    /// Those of each join point, and the form's value.
    named_at: BTreeMap<String, (Vec<t::LocalId>, Option<String>)>,
    /// The node of the source form being elaborated.
    at: t::NodeId,
    /// The body's locals, and after them one for each value that a `drop`
    /// gave (`values.drop.call`), which no source names.
    locals: Cow<'a, [t::LocalDecl]>,
    names: Vec<String>,
    /// What each value that a `drop` gave is, by its place: the type of the
    /// value dropped, and that of the one given.
    given_by_drop: BTreeMap<String, (t::TyId, t::TyId)>,
    fresh: u32,
    seg: Seg,
    loops: Vec<LoopCx>,
    /// The type of each owned local: by-value parameters, declared locals
    /// and temporaries. A parameter held by `&` or `&mut` is not dropped.
    owned: BTreeMap<String, c::Ty>,
    /// The Core type of a local a `let` pattern binds from a call's
    /// result whose type only the callee's declaration gives
    /// ([`Self::dependent_call`]): that part of the result's type.
    binder_tys: BTreeMap<t::LocalId, c::Ty>,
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
    prims: BTreeMap<String, Arc<c::FnSig>>,
    /// The functions whose address is taken at a pointer type with proofs.
    pointers: BTreeMap<String, pointers::Wanted>,
    strings: BTreeMap<String, String>,
    /// The locals of the function's logic (`contract_locals`), then the
    /// proofs its body names.
    contract: Vec<t::LocalId>,
    /// The proposition each named proof of the body was bound with,
    /// captured where it is written (`logic.capture`).
    stated: Vec<(t::TermId, c::TmTree)>,
    /// The kept bindings in scope.
    kept: BTreeMap<t::LocalId, Declared>,
    /// What each proof of a kept binding rests on, by its name.
    bases: BTreeMap<String, Basis>,
    /// The jumps to each join point not made yet, with what they leave
    /// with of the kept bindings.
    edges: BTreeMap<String, Vec<Edge>>,
    /// The kept bindings some jump to a join point leaves stale, found by
    /// building its paths once ([`Body::with_drops`]).
    join_stale: BTreeMap<String, Stale>,
    /// What each jump passes for them, by the hole it stands in for.
    kept_args: BTreeMap<u32, Vec<c::LArg>>,
    /// For an unannotated proof conditional the typed tree leaves the
    /// proposition open. Its first producing arm supplies the template.
    inferred_proofs: BTreeMap<t::LocalId, t::TyId>,
    /// In the `drop` of a `Drop` implementation, `self`, whose remaining
    /// fields are dropped at each return (`core.check.drop-def`).
    drop_self: Option<String>,
    /// The next id of a hole or a current value (`elab.hole`).
    next_id: u32,
    /// When the last write was elaborated.
    last_write: writes::Time,
    bounds: BTreeMap<u32, t::NodeId>,
    /// The ranges whose bounds are facts of the block.
    ranges: Vec<t::NodeId>,
    /// Where the strategy that fills a hole is written.
    strategies: BTreeMap<u32, t::NodeId>,
    /// The holes of the `gives` proved at the exits of a try block.
    guarantees: BTreeSet<u32>,
    /// Locals a pattern binds by `&` or `&mut` (`ops.pat.modes`): each
    /// names the place it was bound from, as `p` itself would.
    aliases: BTreeMap<t::LocalId, c::Place>,
    /// Temporaries held by aliases (frozen indices and permissions) live to
    /// the end of the block, as the alias does, not to the end of the
    /// statement.
    alias_temps: BTreeSet<String>,
    /// The types of the temporaries that hold operands: the type of a call's
    /// result may name one's value ([`Self::captured_now`]).
    operand_temps: BTreeMap<String, t::TyId>,
    /// Each element place an alias was bound to, by its sequence's place
    /// and its frozen index: what logic reads the alias as.
    elements: Vec<(c::Place, c::Operand, Element)>,
    /// Each range that covers an array (`core.check.element`).
    covering: Vec<Covering>,
    /// Contract outputs in declaration order, including owned permissions.
    split_result: Option<results::Split>,
    /// The Core type of an owned result, which a result whose proof
    /// components the body leaves to their place is built at.
    ret_ty: Option<c::Ty>,
    /// The expression being written to a place whose type it is built at,
    /// its proof parts left to where it stands.
    placed: Option<(t::NodeId, c::Ty)>,
    /// Every local of the function, each read in a type by its name.
    all_locals: Vec<t::LocalId>,
    /// The run-time parameters, with their types.
    params: BTreeMap<String, c::Ty>,
    /// The locals the next call binds its logical results to, from the
    /// tuple pattern that receives it (`types.tuple.dependent`).
    call_results: Vec<Option<t::LocalId>>,
    /// How many logical results this function's result begins with: a
    /// return gives their terms first (`core.check.logical-results`).
    leading_results: usize,
    /// The function's logical results, which its result type names.
    logical_results: Vec<t::LocalId>,
    /// Those are all it returns: it has no run-time result.
    only_logical: bool,
    /// The logical results' terms the return being built gives first.
    result_terms: Vec<c::LArg>,
    gives: &'a [t::Give],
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
    /// The body result's joins whose arms return instead, with the
    /// result's type: a hold is live at the tail, so the `gives` about the
    /// places it lends are proved after it ends (`elab.result-arms`).
    returning: BTreeMap<String, (c::Ty, t::NodeId)>,
    /// An accessor's body: its tails and returns yield places.
    accessor: bool,
    mutable_results: usize,
    /// How many places it yields, where its result is a tuple of them
    /// (`fn.accessor.one`); 0 otherwise.
    places: usize,
    /// Whether each place it yields is exclusive.
    yields: Vec<bool>,
    /// The accessor calls held now, innermost last: each is released
    /// once the value read through it is copied out (`elab.accessor-extent`).
    holds: Vec<String>,
    /// What [`Self::before_steps`] evaluated of the place that is being
    /// elaborated, each by its node until the place takes it.
    ahead: Ahead,
    /// Kept across sibling exit paths, like the accessor hold itself.
    release_counts: BTreeMap<String, usize>,
    /// The locals each held accessor call took as `needs` entries, and in
    /// which mode: a later call's lookup leaves them as the hold left
    /// them until it is released (`fn.contract.find.choice`).
    hold_entries: BTreeMap<String, Vec<(Held, t::Mode)>>,
    /// The locals each hold keeps for itself, a part or the whole: logic
    /// cannot read them until it is released.
    exclusive: BTreeMap<String, Vec<String>>,
    /// The locals the latest `value_args` took, for a hold to keep.
    lent: Vec<(Held, t::Mode)>,
    /// The accessor calls an alias names, each with the depth of the block
    /// it is bound in: held to the end of that block and released before
    /// each earlier exit from it (`elab.accessor-extent`), innermost last.
    alias_holds: Vec<(usize, String)>,
    /// What the path here found of the values that the `match`es around it
    /// take apart, outermost first.
    found: Vec<Found>,
    /// The locals and holds each hold's own places are parts of.
    held_from: BTreeMap<String, Vec<String>>,
    /// Whether the place being held is a `using` head's, so that an
    /// accessor call it is reached through records what it wraps.
    in_head: bool,
    /// What the place each such call yields wraps, by the call's hold.
    wrapped: BTreeMap<String, Wrapped>,
    /// Held names with a pinned capability. Every path that releases one
    /// must call its exit first, including early returns and loop jumps.
    exits: BTreeMap<String, ScopeExit>,
    /// The node that last emptied each entered scope's place.
    used_up: BTreeMap<String, t::NodeId>,
    /// Core sees these moves as a read followed by a clear. Preserve
    /// the distinction for diagnosing a later use of the local.
    opaque_moves: BTreeSet<String>,
    opaque_parameters: BTreeSet<String>,
    /// Source types of fields that can be listed independently at a join.
    opaque_fields: BTreeMap<String, BTreeMap<Vec<String>, (t::NodeId, t::TyId)>>,
    opaque: &'a [(t::NodeId, t::OpaqueUse)],
    opaque_linear: BTreeMap<String, Vec<Vec<String>>>,
    moved_reads: Vec<t::NodeId>,
    /// What leaves the `using` blocks here: a `return`, `break` or
    /// `continue`, or the block itself where its body ends.
    leaving: Option<t::NodeId>,
    /// The holds of accessor calls that yield a tuple of places: each is
    /// a tuple open from the start, never packed (`fn.accessor.one`).
    tuples: BTreeSet<String>,
    /// How many blocks the current statement is inside.
    level: usize,
    /// Names introduced by calls and proofs. Each is visible
    /// to implicit proof search until the end of its source block.
    /// The facts the enclosing source blocks established, each with the
    /// level of the block it belongs to.
    scoped_facts: Vec<(String, usize)>,
    /// For a join point the result reaches the return through, its
    /// parameters: the `gives` at the value each arm jumps with.
    join_proofs: BTreeMap<String, Vec<(String, c::LogicalTy)>>,
    /// The trait value places open (`core.any.open`), by the scope entry
    /// that closes each: the entry is in the flow's `whole` while the
    /// payload is, and its end packs the place (`core.any.close`) or, with
    /// the payload moved out, leaves the place moved-out
    /// (`core.any.exit`).
    any_opens: BTreeMap<String, c::Place>,
    /// A borrowed subplace is opened through a hold released after pack.
    any_holds: BTreeMap<String, String>,
    /// The parameters held by `&`, which nothing writes.
    shared: BTreeSet<String>,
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
    // a write on any path is a write at the join
    let mut dirty = Stale::new();
    for flow in arrivals {
        for (h, xs) in &flow.dirty {
            dirty.entry(*h).or_default().extend(xs.iter().cloned());
        }
    }
    let mut written = Writes::default();
    for flow in arrivals {
        written.extend(&flow.written);
    }
    Flow {
        once,
        scope: scope.to_vec(),
        whole,
        open,
        dirty,
        written,
    }
}

/// Visit the element steps of a place from its root outwards.
fn element_steps(p: &mut c::Place, visit: &mut impl FnMut(&mut c::Operand, &mut c::Tm)) {
    match p {
        c::Place::Elem { p, index, proof } => {
            element_steps(p, visit);
            visit(index, proof);
        }
        c::Place::Field { p, .. } | c::Place::Payload { p, .. } => element_steps(p, visit),
        _ => {}
    }
}

fn immutable_assignment(node: t::NodeId, file: u32) -> Unsupported {
    Unsupported {
        node,
        construct: "a second assignment to an immutable local".into(),
        diagnostic: Some(SourceError {
            file,
            code: 302,
            message: SourceMessage::Plain("an immutable local may already have been assigned"),
            help: "Assign it once on each path, or declare it with `let mut`.".into(),
        }),
        internal: false,
        file: None,
    }
}

/// A move out of what an accessor call or a step leads to (`ops.deref`,
/// `fn.accessor`).
fn moved_from_yielded(node: t::NodeId, file: u32) -> Unsupported {
    Unsupported {
        node,
        construct: "a move out of the place an accessor yields".into(),
        diagnostic: Some(SourceError {
            file,
            code: crate::codes::MOVED_FROM_SHARED.0,
            message: SourceMessage::Plain(
                "this value cannot be moved out of the value that it is reached through",
            ),
            help: "Lend it with `&`, or take the whole value it is in apart.".into(),
        }),
        internal: false,
        file: None,
    }
}

/// A name for a part of a value that ends with its statement
/// (`ops.deref`, `fn.accessor`).
fn unnamed_value(node: t::NodeId, file: u32) -> Unsupported {
    Unsupported {
        node,
        construct: "a name for a part of an unnamed value".into(),
        diagnostic: Some(SourceError {
            file,
            code: proverb_types::codes::NOT_A_PLACE.0,
            message: SourceMessage::Plain(
                "the value that this place is reached through has no name, so it ends with this statement",
            ),
            help: "Bind it with a `let` of its own, to name the value first.".into(),
        }),
        internal: false,
        file: None,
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

/// The parts of a place with a step on the way that are evaluated before the
/// step is made ([`Body::before_steps`]).
#[derive(Default)]
struct Ahead {
    /// what the place starts from
    from: Vec<(t::NodeId, c::Place)>,
    indices: Vec<(t::NodeId, c::Operand)>,
}

/// Whether the evaluation of `e`, a value, an argument or a place, may write
/// a local.
fn may_write(e: &t::Expr) -> bool {
    use t::ExprKind as K;
    match &e.kind {
        K::Lit(_) | K::ConstParam(_) | K::FnItem(_) | K::Local(_) | K::Static(_) => false,
        K::Use { place, .. } | K::Borrow { place, .. } => may_write(place),
        K::PlaceTuple { places, .. } => places.iter().any(may_write),
        K::Field { base, .. } => may_write(base),
        K::Index { base, index, .. } => may_write(base) || may_write(index),
        K::IndexRange {
            base, start, end, ..
        } => may_write(base) || [start, end].into_iter().flatten().any(|e| may_write(e)),
        _ => true,
    }
}

/// How a place is reached.
struct Reached<'e> {
    from: &'e t::Expr,
    /// whether a step, written or left out, is on the way
    stepped: bool,
    /// from left to right
    indices: Vec<&'e t::Expr>,
}

impl<'e> Reached<'e> {
    fn by(e: &'e t::Expr) -> R<Self> {
        use t::ExprKind as K;
        let (mut from, mut stepped, mut indices) = (e, false, vec![]);
        loop {
            from = match &from.kind {
                K::Field { base, .. } => base,
                K::Index { base, index, .. } => {
                    indices.push(&**index);
                    base
                }
                K::IndexRange {
                    base, start, end, ..
                } => {
                    indices.extend([end, start].into_iter().flatten().map(|e| &**e));
                    base
                }
                K::Deref(call) => {
                    stepped = true;
                    let K::Call { args, .. } = &call.kind else {
                        return bug(from.node, "a step that is not a call");
                    };
                    match args.first().map(|a| &a.kind) {
                        Some(K::Borrow { place, .. }) => place,
                        _ => return bug(from.node, "a step from nothing"),
                    }
                }
                _ => break,
            };
        }
        indices.reverse();
        Ok(Self {
            from,
            stepped,
            indices,
        })
    }
}

/// Whether `p` is a local or a field below one.
fn is_field_path(p: &c::Place) -> bool {
    match p {
        c::Place::Loc { .. } => true,
        c::Place::Field { p, .. } => is_field_path(p),
        _ => false,
    }
}

/// A permission in scope that an entry may take: a local, or the part at
/// `path` of a tuple that an entry of this function borrows
/// (`perm.tuple.parts`).
#[derive(Debug, Clone, PartialEq, Eq)]
struct Held {
    local: t::LocalId,
    path: Vec<u32>,
}

impl Held {
    /// Whether the two have a place in common.
    fn overlaps(&self, other: &Held) -> bool {
        self.local == other.local && self.path.iter().zip(&other.path).all(|(i, j)| i == j)
    }
}

impl From<t::LocalId> for Held {
    fn from(local: t::LocalId) -> Self {
        Held {
            local,
            path: vec![],
        }
    }
}

/// What a call's lookup for an entry leaves alone (`fn.contract.find.choice`),
/// each with how it is used. A shared use may share it.
#[derive(Default, Clone)]
struct Reserved {
    /// The permissions passed for other entries.
    entries: Vec<(Held, t::Mode)>,
    /// The roots of the places lent by a borrow or an ordinary argument.
    places: Vec<(String, t::Mode)>,
    /// Whether the call writes the local it passes, so that nothing is
    /// looked up.
    written: bool,
}

/// A value entry of `gives` at the end of a function
/// (`values.drop.before-gives`).
enum GivenValue {
    /// Moved out of its place before the drops.
    Written(c::Operand),
    /// Found before the drops, which may still borrow it.
    Kept(t::LocalId),
    /// Looked for after the drops, among what they gave too.
    Later,
}

impl GivenValue {
    /// The local that no drop at the end of the function ends.
    fn kept(&self, fx: &Body) -> Option<String> {
        match self {
            GivenValue::Kept(x) => Some(fx.local(*x)),
            _ => None,
        }
    }
}

/// The roots of the places a call's argument lends.
fn lent_roots(a: &c::Arg) -> Vec<String> {
    let ps = match a {
        c::Arg::Val { .. } => &[],
        c::Arg::Shr { p } | c::Arg::Mut { p } => std::slice::from_ref(p),
        c::Arg::Shrs { ps } | c::Arg::Muts { ps, .. } | c::Arg::Group { ps, .. } => &ps[..],
    };
    ps.iter().filter_map(root).map(str::to_string).collect()
}

impl<'a> Body<'a> {
    /// `t` interned in the program's store.
    fn id(&mut self, t: &c::TmTree) -> c::Tm {
        c::tree::id(self.st, t)
    }

    /// A proof left for the search to find.
    fn hole(&mut self) -> c::Tm {
        self.next_id += 1;
        c::terms::mk::hole(self.st, self.next_id - 1)
    }

    /// `let x: @prop := value`, interned.
    fn let_fact(&mut self, x: String, prop: &c::TmTree, value: &c::TmTree) {
        let (prop, value) = (self.id(prop), self.id(value));
        self.let_known(x, prop, value);
    }

    /// [`Self::let_fact`] of a proposition and its proof in the store.
    fn let_known(&mut self, x: String, prop: c::Tm, value: c::Tm) {
        let ty = c::LogicalTy::Ty { r#type: prop };
        self.push(Frame::LetE { x, ty, value });
    }

    /// The proposition a proof binding `h` is declared to prove, its places
    /// read at their current values: for a kept binding, its template
    /// (`logic.kept`).
    fn declared(&mut self, h: t::LocalId) -> R<Read> {
        let ty = self
            .inferred_proofs
            .get(&h)
            .copied()
            .unwrap_or_else(|| self.f_local_ty(h));
        let t::Ty::Proof(p) = self.tys.d.ty(ty) else {
            return unsupported(self.at, "a proof binding of this type");
        };
        self.read_stated(*p)
    }

    /// The proposition `p` of a proof's type: the one a name was bound
    /// with where it was written (`logic.capture`), else `p` read here.
    fn read_stated(&mut self, p: t::TermId) -> R<Read> {
        match self.stated.iter().find(|(q, _)| *q == p) {
            Some((_, prop)) => Ok(Read {
                term: prop.clone(),
                openings: vec![],
                needs: vec![],
            }),
            None => self.read_term(self.tys.d.term(p)),
        }
    }

    /// The same, for the statement that stands here.
    fn stated_prop(&mut self, p: t::TermId) -> R<c::TmTree> {
        let read = self.read_stated(p)?;
        Ok(self.settle(read).0)
    }

    /// Whether the kept binding `h` holds a value of the logic, not a proof.
    fn holds_value(&self, h: t::LocalId) -> bool {
        !matches!(self.tys.d.ty(self.f_local_ty(h)), t::Ty::Proof(_))
    }

    /// The logical type of the value the kept binding `h` holds.
    fn value_type(&mut self, h: t::LocalId) -> R<c::LogicalTy> {
        self.logical_let_ty(self.at, self.f_local_ty(h))
    }

    /// `x` is the value `e` of the logic from here on (`core.ctx`).
    fn define(&mut self, x: String, ty: c::LogicalTy, e: &t::Expr) -> R<()> {
        let value = self.logic_term(e)?;
        let value = self.id(&value);
        let defined = self.defined(value);
        self.let_values.retain(|(y, _)| *y != x);
        // a value that reads a run-time place now (`now x`, as
        // `snap!(x)` does) is no value of the local later, once
        // `x` changes: the local stays a name of its own
        if !self.st.info(defined.0).has_now() {
            self.let_values.push((x.clone(), defined));
        }
        self.push(Frame::LetE { x, ty, value });
        Ok(())
    }

    /// `h = e` for a kept binding `h`: a new value of the logic, or a new
    /// proof of its template at the current values, `e` or a hole the
    /// search fills (`logic.kept`). Each loop it is declared outside of
    /// carries it from here.
    fn kept_assign(&mut self, h: t::LocalId, value: &t::Expr) -> R<()> {
        if let t::ExprKind::Block(b) = &value.kind {
            return self.block_with(b, false, |this, tail| {
                if this.ended() {
                    return Ok(());
                }
                let Some(tail) = tail else {
                    return unsupported(value.node, "a logical block without a result");
                };
                this.kept_assign(h, tail)
            });
        }
        if self.holds_value(h) {
            let Some(value) = self.logical_read(value) else {
                return unsupported(value.node, "this run-time value as one of the logic");
            };
            let x = self.fresh_kept(h);
            let ty = self.value_type(h)?;
            self.define(x.clone(), ty, value)?;
            self.names[h.0 as usize] = x;
            self.changed(&Source::Value(h));
            self.kept_in_loops(h);
            return Ok(());
        }
        if let t::ExprKind::If {
            cond,
            then,
            els,
            name,
        } = &value.kind
        {
            return self.if_(cond, then, els.as_deref(), *name, Dest::Proof(h));
        }
        if let t::Ty::Proof(p) = self.tys.d.ty(self.f_local_ty(h))
            && matches!(self.tys.d.term(*p).kind, t::ExprKind::Hole)
        {
            self.inferred_proofs.entry(h).or_insert(value.ty);
        }
        let template = self.declared(h)?;
        let needs = template.needs();
        let (prop, _) = self.settle(template);
        let value = match value.kind {
            t::ExprKind::Hole => self.hole_at(value.node)?,
            _ if reads_goal(value) => self.logic_with_goal(value, Some(prop.clone()))?.0,
            _ => self.logic_term(value)?,
        };
        let x = self.fresh_kept(h);
        self.let_fact(x.clone(), &prop, &value);
        let basis = Basis {
            past: BTreeMap::new(),
            needs: Some(needs),
        };
        self.proved(h, x, basis);
        self.seg.flow.dirty.remove(&h);
        self.save_reads(h)?;
        self.kept_in_loops(h);
        Ok(())
    }

    /// The loops that the kept binding `h` is declared outside of assign it.
    fn kept_in_loops(&mut self, h: t::LocalId) {
        let declared = self.kept[&h].loops;
        for l in self.loops.iter_mut().skip(declared) {
            l.kept_written.insert(h);
        }
    }

    /// Record for each kept binding that this path writes `source`.
    fn changed(&mut self, source: &Source) {
        for h in self.kept.keys() {
            let dirty = self.seg.flow.dirty.entry(*h).or_default();
            dirty.insert(source.clone());
        }
    }

    /// From here on the kept binding `h` is the proof `x`, which rests on
    /// `basis`.
    fn proved(&mut self, h: t::LocalId, x: String, basis: Basis) {
        self.names[h.0 as usize] = x.clone();
        self.bases.insert(x, basis);
    }

    /// Where a join point or a loop's exit ahead finds the kept binding `h`
    /// stale, save the values here of the sources it takes the earlier
    /// values of, for its current proof.
    fn save_reads(&mut self, h: t::LocalId) -> R<()> {
        let x = self.local(h);
        let mut basis = self.bases.remove(&x).unwrap_or_default();
        let sources: BTreeSet<Source> = self
            .loops
            .iter()
            .map(|l| &l.stale)
            .chain(self.join_stale.values())
            .filter_map(|stale| stale.get(&h))
            .flatten()
            .filter(|source| !basis.past.contains_key(*source))
            .cloned()
            .collect();
        for source in sources {
            let place = match &source {
                Source::Place(place) => place,
                Source::Value(v) => {
                    let value = self.local(*v);
                    basis.past.insert(source, value);
                    continue;
                }
            };
            let s = self.fresh("saved");
            let ty = self.saved_type(place)?;
            let id = self.next_id;
            self.next_id += 1;
            let value = self.id(&c::TmTree::Now {
                id,
                x: place.clone(),
            });
            self.push(Frame::LetE {
                x: s.clone(),
                ty,
                value,
            });
            basis.past.insert(source, s);
        }
        self.bases.insert(x, basis);
        Ok(())
    }

    /// Which of `dirty`, the sources written since the proof of `h` was
    /// bound, its template reads.
    fn stale_reads(&mut self, h: t::LocalId, dirty: &BTreeSet<Source>) -> R<BTreeSet<Source>> {
        if dirty.is_empty() || self.holds_value(h) {
            return Ok(BTreeSet::new());
        }
        let template = self.declared(h)?;
        let places: BTreeSet<String> = template.holes().filter_map(|(_, place)| place).collect();
        let read = |source: &&Source| match source {
            Source::Place(place) => places.contains(place),
            Source::Value(v) => template.mentions(&self.names[v.0 as usize]),
        };
        Ok(dirty.iter().filter(read).cloned().collect())
    }

    /// The parameters of a join point, a loop or its exit for the kept
    /// binding `h`. For a value, that is one. For a proof, they are the
    /// values the sources `stale` had where it was bound, then a proof of
    /// each need of its template and one of the template, at them and at the
    /// current values of the others, whose proposition is given too. The
    /// name of the last is `h`'s from here on.
    fn kept_param(
        &mut self,
        h: t::LocalId,
        stale: Option<&BTreeSet<Source>>,
    ) -> R<(LogicalParams, Option<c::TmTree>)> {
        if self.holds_value(h) {
            let x = self.fresh_kept(h);
            let ty = self.value_type(h)?;
            self.names[h.0 as usize] = x.clone();
            return Ok((vec![(x, ty)], None));
        }
        let mut params = vec![];
        let mut past = BTreeMap::new();
        let mut now = vec![];
        for source in stale.into_iter().flatten() {
            let value = self.fresh("past");
            let ty = match source {
                Source::Place(place) => self.saved_type(place)?,
                Source::Value(v) => {
                    now.push((*v, self.local(*v)));
                    self.names[v.0 as usize] = value.clone();
                    self.value_type(*v)?
                }
            };
            params.push((value.clone(), ty));
            past.insert(source.clone(), value);
        }
        // the template at the earlier values: a value of the logic is read
        // by its name, and a place by its number
        let mut template = self.declared(h)?;
        for (v, x) in now {
            self.names[v.0 as usize] = x;
        }
        let earlier = |(id, place): (u32, Option<String>)| {
            let x = past.get(&Source::Place(place?))?.clone();
            Some((id, c::TmTree::Var { x }))
        };
        let values: Vec<(u32, c::TmTree)> = template.holes().filter_map(earlier).collect();
        template.fill(&values);
        let needs = Some(template.needs());
        let x = self.fresh_kept(h);
        for (y, prop) in template.entry(&x) {
            let r#type = self.id(prop);
            params.push((y, c::LogicalTy::Ty { r#type }));
        }
        self.proved(h, x, Basis { past, needs });
        Ok((params, Some(template.term)))
    }

    /// The arguments for those parameters, on the jump `edge` or else here:
    /// the values saved where the proof was bound, the proofs of its needs,
    /// then the proof. A source with no value saved is taken at its value
    /// there, which Core checks.
    fn kept_proof(
        &mut self,
        h: t::LocalId,
        edge: Option<&Edge>,
        stale: Option<&BTreeSet<Source>>,
    ) -> R<Vec<c::LArg>> {
        let current = |fx: &Self, h: t::LocalId| match edge {
            Some(edge) => edge.proofs[&h].clone(),
            None => fx.kept_here(h),
        };
        let (x, basis) = current(self, h);
        if self.holds_value(h) {
            let t = self.id(&c::TmTree::Var { x });
            return Ok(vec![c::LArg::Term { t }]);
        }
        let mut terms = vec![];
        for source in stale.into_iter().flatten() {
            terms.push(match (basis.past.get(source), source) {
                (Some(value), _) => c::TmTree::Var { x: value.clone() },
                (None, Source::Value(v)) => c::TmTree::Var {
                    x: current(self, *v).0,
                },
                (None, Source::Place(place)) => {
                    let id = self.next_id;
                    self.next_id += 1;
                    let x = place.clone();
                    c::TmTree::Now { id, x }
                }
            });
        }
        match &basis.needs {
            Some(needs) => terms.extend(needs.iter().map(|x| c::tree::var(x))),
            None => {
                for _ in self.declared(h)?.needs {
                    terms.push(c::TmTree::Hole { id: self.next_id });
                    self.next_id += 1;
                }
            }
        }
        terms.push(c::TmTree::Var { x });
        let args = terms.iter().map(|t| c::LArg::Term { t: self.id(t) });
        Ok(args.collect())
    }

    /// The current proof or value of the kept binding `h`, and what it rests
    /// on.
    fn kept_here(&self, h: t::LocalId) -> (String, Basis) {
        let x = self.local(h);
        let basis = self.bases.get(&x).cloned().unwrap_or_default();
        (x, basis)
    }

    /// Go on after a join point or a loop's exit with parameters for the
    /// kept proofs `kept`, each with what it proves from here on.
    fn after_kept(&mut self, kept: Vec<(t::LocalId, c::TmTree)>) -> R<()> {
        for (h, prop) in kept {
            self.quotients(&prop, &mut vec![]);
            self.save_reads(h)?;
        }
        Ok(())
    }

    /// The logical type of the local `place`'s value.
    fn saved_type(&mut self, place: &str) -> R<c::LogicalTy> {
        let Some(i) = self.names.iter().position(|x| x == place) else {
            return unsupported(self.at, "a historical proof about a temporary");
        };
        self.snapshot_binding(self.at, self.locals[i].ty)
    }

    /// The logical type of a name bound to the snapshot of a value of `ty`.
    fn snapshot_binding(&mut self, node: t::NodeId, ty: t::TyId) -> R<c::LogicalTy> {
        let snap = self.tys.snapshot_type(node, ty)?;
        let snap = self.id(&snap);
        Ok(search::entry(self.st, snap))
    }

    /// The current proofs of the kept bindings loop `i` carries, its
    /// carried terms first: the arguments of a jump to its head.
    fn loop_args(&mut self, i: usize) -> R<Vec<c::LArg>> {
        let mut args = vec![];
        for x in self.loops[i].carry.clone() {
            let t = self.id(&c::TmTree::Var { x });
            args.push(c::LArg::Term { t });
        }
        for h in self.loops[i].kept.clone() {
            args.extend(self.kept_proof(h, None, None)?);
        }
        Ok(args)
    }

    /// The binding `h` of a proof or a value of the logic is declared here:
    /// a kept one if it can be assigned again (`logic.kept`).
    fn keep(&mut self, h: t::LocalId) {
        if self.locals[h.0 as usize].mutable {
            self.kept.insert(h, self.declared_here(h));
        } else {
            self.kept.remove(&h);
        }
    }

    fn declared_here(&self, h: t::LocalId) -> Declared {
        Declared {
            name: self.local(h),
            loops: self.loops.len(),
        }
    }

    /// The proof that declares the binding `h` has just been bound, under
    /// `h`'s own name. If `h` can be assigned again, the proof goes with
    /// what its template needs from here on.
    fn declared_by_proof(&mut self, h: t::LocalId) -> R<()> {
        if !self.locals[h.0 as usize].mutable {
            return Ok(());
        }
        let mut basis = Basis::default();
        // without an annotation, the first assignment gives the template
        if let t::Ty::Proof(p) = self.tys.d.ty(self.f_local_ty(h))
            && !matches!(self.tys.d.term(*p).kind, t::ExprKind::Hole)
        {
            let template = self.declared(h)?;
            basis.needs = Some(template.needs());
            for need in template.needs {
                self.let_fact(need.name, &need.prop, &need.proof);
            }
        }
        self.proved(h, self.local(h), basis);
        Ok(())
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
    /// `value by (h, ..)` (`logic.transport`): `value`, moved, at the
    /// type checking gave the expression, each proof a term (a hole is
    /// found where Core pairs it with a differing argument). A proof whose
    /// written proposition is not an equality is P0267.
    fn transport(&mut self, e: &t::Expr, value: &t::Expr, proofs: &[t::Expr]) -> R<c::RVal> {
        for p in proofs {
            if let t::Ty::Proof(prop) = self.tys.d.ty(p.ty)
                && !matches!(
                    &self.tys.d.term(*prop).kind,
                    t::ExprKind::Hole
                        | t::ExprKind::LogicOp {
                            op: t::LogicOp::Eq | t::LogicOp::StrictEq,
                            ..
                        }
                )
            {
                return Err(Unsupported {
                    node: p.node,
                    construct: "a transport by a proof of no equality".into(),
                    internal: false,
                    file: None,
                    diagnostic: Some(SourceError {
                        file: self.tys.d.file,
                        code: crate::codes::NOT_AN_EQUALITY.0,
                        message: SourceMessage::Plain(
                            "`by` moves a value to a type with equal logical arguments, and this proof does not prove an equality",
                        ),
                        help: "give a proof of `a == b` for each argument that changes".into(),
                    }),
                });
            }
        }
        let ty = self.ty(e)?;
        let o = self.operand_before(value, false)?;
        let proofs = proofs
            .iter()
            .map(|p| self.logic_id(p))
            .collect::<R<Vec<_>>>()?;
        Ok(c::RVal::Transport { o, ty, proofs })
    }

    fn logic_id(&mut self, e: &t::Expr) -> R<c::Tm> {
        let t = self.logic_term(e)?;
        Ok(self.id(&t))
    }

    /// A logical part's term, as the body's types name it: a logical
    /// local the body defines stands for its value (see `let_values`).
    fn logic_part(&mut self, e: &t::Expr) -> R<c::Tm> {
        let t = self.logic_id(e)?;
        Ok(if self.let_values.is_empty() {
            t
        } else {
            self.defined(t)
        })
    }

    /// The body of `f`, whose Core signature is `sig`.
    fn new(
        st: &'a mut Store,
        tys: Types<'a>,
        f: &'a t::FnDecl,
        names: Vec<String>,
        contract: Vec<t::LocalId>,
        sig: &c::FnSig,
    ) -> R<Body<'a>> {
        let at = tys.d.node;
        let scope = sig.type_params.clone();
        let drop_def = sig.drop_def;
        let result_gives = result_gives(st, sig);
        // The signature already removed proof parameters and lowered each
        // runtime type. Start the body from those exact modes and types.
        let shared = sig
            .params
            .iter()
            .filter(|(_, (mode, _))| *mode == c::Mode::Shr)
            .map(|(x, _)| x.clone())
            .collect();
        let mut owned = BTreeMap::new();
        for (k, (x, (mode, ty))) in sig.params.iter().enumerate() {
            // A drop's `self` is owned: the drop ends what of it is left.
            if *mode == c::Mode::Val || (drop_def && k == 0) {
                owned.insert(x.clone(), ty.clone());
            }
        }
        let params = || sig.params.iter().map(|(x, _)| x.clone());
        let drop_self = if drop_def { params().next() } else { None };
        let flow = Flow {
            once: BTreeMap::new(),
            whole: params().collect(),
            scope: params().collect(),
            open: BTreeMap::new(),
            dirty: BTreeMap::new(),
            written: Writes::default(),
        };
        Ok(Body {
            split_result: tys.split_result(f),
            ret_ty: match &sig.ret {
                c::FnResult::Owned { ty } => Some(ty.clone()),
                _ => None,
            },
            placed: None,
            params: sig
                .params
                .iter()
                .map(|(x, (_, ty))| (x.clone(), ty.clone()))
                .collect(),
            all_locals: (0..f.locals.len()).map(|i| t::LocalId(i as u32)).collect(),
            call_results: Vec::new(),
            leading_results: f.logical_results.len(),
            logical_results: f.logical_results.clone(),
            only_logical: only_logical(tys.d, f),
            result_terms: Vec::new(),
            st,
            tys,
            let_values: Vec::new(),
            fresh_results: Vec::new(),
            fresh_call: None,
            given_with_results: BTreeSet::new(),
            passed_on: &f.passed_on,
            passed_to: (f.passed_on.iter())
                .flat_map(|p| p.from.iter().map(|&x| (x, p.local)))
                .collect(),
            naming: BTreeMap::new(),
            named_at: BTreeMap::new(),
            at,
            locals: Cow::Borrowed(&f.locals),
            given_by_drop: BTreeMap::new(),
            opaque: &f.opaque,
            opaque_linear: f
                .locals
                .iter()
                .zip(&names)
                .filter(|(l, _)| l.opaque_linear)
                .map(|(l, x)| {
                    (
                        x.clone(),
                        f.opaque
                            .binary_search_by_key(&l.node, |p| p.0)
                            .ok()
                            .map(|i| f.opaque[i].1.linear.clone())
                            .unwrap_or_else(|| vec![vec![]]),
                    )
                })
                .collect(),
            names,
            fresh: 0,
            seg: Seg::new(flow),
            loops: vec![],
            owned,
            scope,
            doomed: BTreeMap::new(),
            binder_tys: BTreeMap::new(),
            match_depths: Vec::new(),
            prims: BTreeMap::new(),
            pointers: BTreeMap::new(),
            strings: BTreeMap::new(),
            contract,
            stated: vec![],
            any_opens: BTreeMap::new(),
            any_holds: BTreeMap::new(),
            shared,
            drop_self,
            next_id: 0,
            last_write: 0,
            bounds: BTreeMap::new(),
            ranges: vec![],
            strategies: BTreeMap::new(),
            guarantees: BTreeSet::new(),
            aliases: BTreeMap::new(),
            alias_temps: BTreeSet::new(),
            operand_temps: BTreeMap::new(),
            elements: vec![],
            covering: vec![],
            gives: &f.gives,
            result_gives,
            result_temp: None,
            returning: BTreeMap::new(),
            giving: None,
            accessor: f.ret_mode != t::Mode::Val,
            mutable_results: match &sig.ret {
                c::FnResult::Places { components } => components.iter().filter(|c| c.0).count(),
                _ => 0,
            },
            places: f.ret_places.len(),
            yields: if f.ret_places.is_empty() {
                vec![f.ret_mode == t::Mode::Mut]
            } else {
                f.ret_places.iter().map(|m| *m == t::Mode::Mut).collect()
            },
            holds: vec![],
            ahead: Ahead::default(),
            alias_holds: vec![],
            found: vec![],
            held_from: BTreeMap::new(),
            in_head: false,
            wrapped: BTreeMap::new(),
            release_counts: BTreeMap::new(),
            hold_entries: BTreeMap::new(),
            exclusive: BTreeMap::new(),
            lent: vec![],
            exits: BTreeMap::new(),
            used_up: BTreeMap::new(),
            opaque_moves: BTreeSet::new(),
            opaque_parameters: BTreeSet::new(),
            opaque_fields: BTreeMap::new(),
            moved_reads: vec![],
            leaving: None,
            tuples: BTreeSet::new(),
            level: 0,
            scoped_facts: vec![],
            join_proofs: BTreeMap::new(),
            kept: BTreeMap::new(),
            bases: BTreeMap::new(),
            edges: BTreeMap::new(),
            join_stale: BTreeMap::new(),
            kept_args: BTreeMap::new(),
            inferred_proofs: BTreeMap::new(),
        })
    }

    /// Core's plain (`core.ctx`) in this function.
    fn plain(&self, t: &c::Ty) -> bool {
        self.tys.env.classes(&self.scope, |c| c.plain(t))
    }

    /// A struct declared `!Discard`, which only `destruct` takes apart.
    fn linear_struct(&self, ty: &t::TyId) -> bool {
        matches!(self.tys.d.ty(*ty), t::Ty::Adt {path, ..}
            if self.linear_struct_named(self.tys.d.path_of(*path)))
    }

    /// An explicitly `!Discard` struct or enum.
    fn linear_adt(&self, ty: &t::TyId) -> bool {
        matches!(self.tys.d.ty(*ty), t::Ty::Adt {path, ..}
            if { let name = self.tys.d.path_of(*path);
                 self.linear_struct_named(name)
                     || declared(&self.tys.env.adts.1, name).is_some_and(|e| e.linear) })
    }

    fn enum_adt(&self, ty: &t::TyId) -> bool {
        matches!(self.tys.d.ty(*ty), t::Ty::Adt { path, .. }
            if declared(&self.tys.env.adts.1, self.tys.d.path_of(*path)).is_some())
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
        self.tys.env.copy(&self.scope, t)
    }

    /// Lower a block up to its tail. A borrowed refutable pattern needs
    /// the scrutinee's variant fact throughout the remaining statements.
    /// A join cannot carry that fact. Keep the continuation inside the
    /// successful arm of the equivalent match (ops.match.let-else).
    fn statements<'b>(
        &mut self,
        b: &'b t::Block,
        result: bool,
    ) -> R<Option<std::borrow::Cow<'b, t::Expr>>> {
        for (i, stmt) in b.stmts.iter().enumerate() {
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
            // In a result block ending in `let x = e; x`, x itself is
            // the result place for e's joins. Keep the declaration, moves
            // and cleanup. Each edge still owes the entire postcondition.
            if result
                && self.result_gives.is_some()
                && i + 1 == b.stmts.len()
                && let t::Stmt::Let {
                    pat,
                    init: Some(init),
                    els: None,
                    ..
                } = stmt
                && arms(init)
                && let t::PatKind::Bind {
                    local,
                    mode: t::BindMode::ByValue,
                    sub: None,
                } = pat.kind
                && b.tail.as_deref().and_then(logic::named_local) == Some(local)
            {
                let previous = self.result_temp.replace(self.local(local));
                self.stmt(stmt)?;
                self.result_temp = previous;
            } else {
                self.stmt(stmt)?;
            }
        }
        Ok(b.tail.as_deref().map(std::borrow::Cow::Borrowed))
    }

    fn run(&mut self, b: &t::Block) -> R<Closed> {
        // a logical parameter that is `mut` is a kept binding
        // (`logic.kept`)
        for h in self.contract.clone() {
            self.keep(h);
        }
        let tail = self.statements(b, true)?;
        if self.split_result.is_some() && !self.ended() {
            if let Some(e) = &tail {
                self.expr_into(e, Dest::SplitReturn)?;
            }
            if !self.ended() {
                return unsupported(b.node, "a missing checked result");
            }
        }
        if self.accessor && self.seg.tail.is_none() {
            match &tail {
                Some(e) => self.expr_into(e, Dest::Yield)?,
                None => return unsupported(b.node, "an accessor whose body yields no place"),
            }
        }
        if self.leading_results > 0 && self.seg.tail.is_none() {
            match &tail {
                Some(e) => self.expr_into(e, Dest::Results)?,
                None => return unsupported(b.node, "a missing dependent result"),
            }
        }
        if self.seg.tail.is_none() {
            // a result with proof components the body leaves to their
            // place is built at the signature's type (`types.tuple.dependent`)
            let at_ret = match (&tail, &self.ret_ty) {
                (Some(e), Some(ty))
                    if self.tys.has_open_part(e.ty) && !t::is_evidence(&self.tys.d.tys, e.ty) =>
                {
                    Some(ty.clone())
                }
                _ => None,
            };
            let o = match &tail {
                Some(e) if at_ret.is_some() => {
                    let ty = at_ret.clone().expect("checked");
                    let x = self.temp(ty.clone());
                    let p = c::Place::Loc { x: x.clone() };
                    self.expr_into(e, Dest::Place(p.clone(), e.node))?;
                    self.seg.flow.scope.retain(|y| *y != x);
                    if self.copy(&ty) {
                        c::Operand::Copy { p }
                    } else {
                        self.seg.flow.whole.remove(&x);
                        c::Operand::Move { p }
                    }
                }
                Some(e) if self.result_gives.is_some() && arms(e) => self.result_operand(e)?,
                Some(e) => self.operand(e)?,
                None => c::Operand::Const { c: c::Const::Unit },
            };
            self.released(0)?;
            if self.seg.tail.is_none() {
                self.at = tail.as_ref().map_or(b.node, |e| e.node);
                let ty = match &tail {
                    Some(_) if at_ret.is_some() => at_ret,
                    Some(e) => Some(self.ty(e)?),
                    None => None,
                };
                self.ret(o, ty, None)?;
            }
        }
        let tail = self.seg.tail.take().expect("a body ends");
        let (mut body, origins) = close(mem::take(&mut self.seg.frames), tail);
        common::pass_kept(self.st, &mut body, &mut self.kept_args);
        common::mark(self.st, &mut body, &mut self.next_id);
        if self.next_id >= holes::LIMIT {
            return unsupported(
                b.node,
                "too many proof and current-value slots in one function",
            );
        }
        Ok((body, origins))
    }

    /// Return `o`, of type `ty`, after dropping every owned local in scope.
    /// Where there is something to drop, a result read from a place is
    /// moved to a temporary first, outside the scope the drops end, so that
    /// no drop ends what it reads.
    fn ret(&mut self, o: c::Operand, ty: Option<c::Ty>, output: Option<c::LArg>) -> R<()> {
        if self.split_result.is_some() != output.is_some() {
            return unsupported(self.at, "a missing checked result");
        }
        // the value is read out before the drops and before the places
        // aliases name are released
        let drops = !self.alias_holds.is_empty()
            || self.seg.flow.scope.iter().any(|x| {
                (self.seg.flow.whole.contains(x) || self.seg.flow.open.contains_key(x))
                    && self.owned.get(x).is_some_and(|t| !self.plain(t))
            });
        // or before what `#` passes is evaluated
        let written = self.giving.as_deref().unwrap_or_default();
        let emits = passed(written).iter().any(|e| e.may_emit());
        let o = match (o, ty.clone()) {
            (o, Some(ty)) if drops || emits => self.read_out(o, ty),
            (o, _) => o,
        };
        // the accessor calls aliases name are released first: what they
        // hold is free again for `gives` (`fn.contract.find.choice`)
        let returned = self.returned_types()?;
        self.release_holds(|_, _| true, &returned)?;
        // the values `gives` returns beside it: the ones written out are
        // read before the drops, which may still borrow the ones found
        // (`values.drop.before-gives`)
        let slots = self.value_gives(drops)?;
        // the proofs written are read before the drops
        let given = match self.giving.take() {
            Some(entries) => Some(self.return_entries(entries)?),
            None if output.is_some() => Some(self.return_entries(vec![])?),
            None => None,
        };
        let kept: Vec<String> = slots.iter().filter_map(|(_, g)| g.kept(self)).collect();
        let dropped = match self.drop_but(&kept) {
            Ok(dropped) => dropped,
            // an entry of `gives` that nothing met is why a value is left
            Err(e) => {
                for (ty, given) in slots {
                    if matches!(given, GivenValue::Later) {
                        self.given_value(t::Entry::Perm {
                            ty,
                            mode: t::Mode::Val,
                            explicit: None,
                        })?;
                    }
                }
                return Err(e);
            }
        };
        let o = self.with_value_gives(o, ty, slots)?;
        self.let_go(dropped)?;
        let mut gives = mem::take(&mut self.result_terms);
        gives.extend(match given {
            Some(gives) => gives,
            None => self.return_entries(vec![])?,
        });
        gives.extend(output);
        self.end_with(c::Stmt::Ret { o, gives }, vec![]);
        Ok(())
    }

    /// Read `o`, of type `ty`, out of the place it names, into a temporary
    /// that nothing drops.
    fn read_out(&mut self, o: c::Operand, ty: c::Ty) -> c::Operand {
        if !matches!(o, c::Operand::Copy { .. } | c::Operand::Move { .. }) {
            return o;
        }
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

    /// Yield the place `p` as the accessor's result, after dropping every
    /// owned local in scope (`core.check.accessor-def`).
    /// The accessor calls the places are reached through stay held: each
    /// hold passes to the caller with the places (`core.check.accessor.pass`).
    /// Every other alias in scope ends here, before the drops and `gives`,
    /// as at any exit from its block (`elab.hold`).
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
        let ps = self.end_other_aliases(ps)?;
        let entries = self.giving.take().unwrap_or_default();
        let gives = self.return_entries(entries)?;
        self.drop_all()?;
        self.end_with(c::Stmt::RetPlaces { ps, gives }, vec![]);
        Ok(())
    }

    /// `from`, and every local that one of them is held from.
    fn reached_through(&self, from: impl IntoIterator<Item = String>) -> BTreeSet<String> {
        let mut through = BTreeSet::new();
        let mut from: Vec<String> = from.into_iter().collect();
        while let Some(x) = from.pop() {
            let more = self.held_from.get(&x).cloned();
            if through.insert(x) {
                from.extend(more.into_iter().flatten());
            }
        }
        through
    }

    /// Release the aliases in scope that the yielded places `ps` are not
    /// reached through. The result is named while they last, so that it is
    /// a use of its places like any other (`values.alias.exclusive`): each
    /// of `ps` becomes a hold of its own first, which the result yields.
    fn end_other_aliases(&mut self, ps: Vec<c::Place>) -> R<Vec<c::Place>> {
        let through = self.reached_through(ps.iter().filter_map(root).map(str::to_string));
        // A returned hold still needs the borrowed payload. RetPlaces
        // checks that it can close the root once the caller releases
        // that hold (core.any.exit). Owned roots must close here.
        for (entry, place) in &self.any_opens {
            if let Some(x) = root(place)
                && through.contains(x)
                && !self.owned.contains_key(x)
            {
                self.seg.flow.whole.remove(entry);
            }
        }
        if self.alias_holds.iter().all(|(_, h)| through.contains(h)) {
            return Ok(ps);
        }
        let modes = self.yields.clone();
        let ps = ps
            .into_iter()
            .zip(modes)
            .map(|(p, exclusive)| {
                let (_, p) = self.hold_view(p, exclusive);
                self.fresh_bounds(p)
            })
            .collect();
        self.release_holds(|_, h| !through.contains(h), &[])?;
        Ok(ps)
    }

    /// Whether the place `e` names is reached through an accessor call.
    fn holds_accessor(&self, e: &t::Expr) -> bool {
        use t::ExprKind as K;
        match &e.kind {
            K::Call { callee, .. } => self
                .tys
                .env
                .accessors
                .contains(self.tys.path(callee.item).as_str()),
            K::Deref(_) => true,
            K::Field { base, .. } | K::Index { base, .. } | K::IndexRange { base, .. } => {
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
        let indices = self.call_indices(e.node, callee, args, needs)?;
        let f = self.target_at(e.node, callee, indices)?;
        let written = args;
        let (proofs, args): (Vec<&t::Expr>, Vec<&t::Expr>) = args
            .iter()
            .partition(|a| t::is_evidence(&self.tys.d.tys, a.ty));
        let mut largs = vec![];
        for a in proofs {
            largs.push(c::LArg::Term {
                t: self.logic_id(a)?,
            });
        }
        let written_entries = passed(needs);
        let mut args = self.args(&[args, written_entries].concat())?;
        // Omitted unit permissions (including leaves of shared groups)
        // materialize as temporaries. A named result keeps the call held
        // past the let statement, so its backing places must survive too.
        let start = self.seg.flow.scope.len();
        let entries = self.value_args(e.node, &mut args, needs)?;
        args.extend(entries);
        self.alias_temps
            .extend(self.seg.flow.scope[start..].iter().cloned());
        let entries = self.entries(e.node, needs, false)?;
        largs.extend(match self.tys.env.indexes(self.tys.d, callee) {
            true => self.index_bounds(e.node, entries),
            false => entries,
        });
        let gives = self.tys.gives_count(&self.tys.path(callee.item));
        let binds: Vec<String> = (0..gives.immediate).map(|_| self.fresh("given")).collect();
        let x = self.fresh(&HELD[1..]);
        if self.in_head
            && let Some(w) = &gives.wraps
            && let Some(wrapped) = self.wrapped_value(w, written, &args, &binds)?
        {
            self.wrapped.insert(x.clone(), wrapped);
        }
        if gives.release != 0 {
            self.release_counts.insert(x.clone(), gives.release);
        }
        if self
            .tys
            .env
            .tuple_accessors
            .contains(self.tys.path(callee.item).as_str())
        {
            self.tuples.insert(x.clone());
        }
        self.hold_entries
            .insert(x.clone(), mem::take(&mut self.lent));
        let kept = args.iter().filter_map(|a| match a {
            c::Arg::Mut { p } => root(p).map(String::from),
            _ => None,
        });
        self.exclusive.insert(x.clone(), kept.collect());
        self.held_from
            .insert(x.clone(), args.iter().flat_map(lent_roots).collect());
        self.push(Frame::HoldCall {
            x: x.clone(),
            f,
            args,
            largs,
            binds,
        });
        self.holds.push(x.clone());
        Ok(c::Place::Loc { x })
    }

    /// What the place wraps that a call of an accessor with the entry `w`
    /// yields: called with `written`, elaborated as `args`, its entries
    /// bound to `binds`.
    fn wrapped_value(
        &mut self,
        w: &Wraps,
        written: &[t::Expr],
        args: &[c::Arg],
        binds: &[String],
    ) -> R<Option<Wrapped>> {
        let evidence = |a: &t::Expr| t::is_evidence(&self.tys.d.tys, a.ty);
        let (Some(of), Some(given)) = (written.get(w.param), binds.get(w.entry)) else {
            return Ok(None);
        };
        if evidence(of) {
            return Ok(None);
        }
        let i = written[..w.param].iter().filter(|a| !evidence(a)).count();
        let ty = of.ty;
        let of = match args.get(i) {
            Some(c::Arg::Shr { p }) if matches!(p, c::Place::Loc { .. }) => {
                WrappedValue::Shared(p.clone())
            }
            Some(c::Arg::Shr { p } | c::Arg::Mut { p }) => {
                match self.value_before(of.node, ty, p) {
                    Some(before) => WrappedValue::Before(before),
                    None => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(Wrapped {
            given: given.clone(),
            field: w.field.clone(),
            ty,
            of,
        }))
    }

    /// Name the value `p` has, of type `ty`, before a hold of it. Logic
    /// reads a local as a whole, which it may not while another part of it
    /// is held by `&mut`, so a field is read through a hold of its own. A
    /// part of an element is known by its model alone, which a hold does
    /// not give.
    fn value_before(&mut self, node: t::NodeId, ty: t::TyId, p: &c::Place) -> Option<String> {
        if matches!(p, c::Place::Loc { .. }) || !is_field_path(p) {
            let at = self.place_snapshot(p)?;
            return self.name_before(node, ty, &at);
        }
        let x = self.hold_place(p.clone(), false);
        let at = self.place_snapshot(&c::Place::Loc { x: x.clone() });
        let before = at.and_then(|at| self.name_before(node, ty, &at));
        self.release_hold(x);
        before
    }

    /// Name the snapshot `at`, of type `ty`, before a hold that may change
    /// its place. `None` for a type with no snapshot.
    fn name_before(&mut self, node: t::NodeId, ty: t::TyId, at: &c::TmTree) -> Option<String> {
        let ty = self.snapshot_binding(node, ty).ok()?;
        let before = self.fresh("before");
        let value = self.id(at);
        self.push(Frame::LetE {
            x: before.clone(),
            ty,
            value,
        });
        Some(before)
    }

    /// `p = v` where `p` is reached through an accessor call
    /// (`fn.accessor`): the value is written to the place the accessor
    /// yields, which is released after.
    fn assign_through_accessor(
        &mut self,
        e: &t::Expr,
        place: &t::Expr,
        value: &t::Expr,
        dest: Dest,
    ) -> R<()> {
        let ty = self.ty(place)?;
        // The new value first, as in every assignment (`elab.overwrite`):
        // `v[i] = v[j]` reads `v` before the accessor borrows it.
        let o = self.operand_before(value, true)?;
        if self.ended() {
            return Ok(());
        }
        let depth = self.holds.len();
        let p = self.place(place)?;
        if self.ended() {
            return Ok(());
        }
        if matches!(p, c::Place::Loc { .. }) && self.plain(&ty) {
            self.push(Frame::Clear { p: p.clone() });
            self.write_at(e.node, p, c::RVal::Use { o });
        } else {
            // An old value to drop, or a part, such as a field or an
            // element: clearing it would leave the place partial.
            self.replace_operand(e, place, p, o, Dest::Discard)?;
        }
        while self.holds.len() > depth {
            let h = self.holds.pop().expect("a hold above the depth");
            self.release_hold(h);
        }
        self.unit_into(dest);
        Ok(())
    }

    /// The value of the place `place`, reached through accessor calls,
    /// copied into a temporary while they are held, then each released,
    /// innermost first (`elab.accessor-extent`): the read is the smallest
    /// statement that uses the place.
    fn read_held(&mut self, e: &t::Expr, mode: t::UseMode, place: &t::Expr) -> R<c::Operand> {
        if mode == t::UseMode::Move {
            return Err(moved_from_yielded(e.node, self.tys.d.file));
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
        let read = c::RVal::Use {
            o: c::Operand::Copy { p },
        };
        Ok(self.read_then_release(ty, read, depth))
    }

    /// `read`, of the type `ty`, into a temporary, and then the release of
    /// the accessor calls held beyond the first `depth`, innermost first.
    fn read_then_release(&mut self, ty: c::Ty, read: c::RVal, depth: usize) -> c::Operand {
        let x = self.temp(ty);
        self.write(c::Place::Loc { x: x.clone() }, read);
        while self.holds.len() > depth {
            let h = self.holds.pop().expect("a hold above the depth");
            self.release_hold(h);
        }
        c::Operand::Copy {
            p: c::Place::Loc { x },
        }
    }

    /// A name that nothing else in the body has.
    fn fresh(&mut self, what: &str) -> String {
        self.fresh += 1;
        // the third name for `h1` is not the thirteenth for `h`
        let dot = if what.ends_with(|c: char| c.is_ascii_digit()) {
            "."
        } else {
            ""
        };
        format!("${what}{dot}{}", self.fresh)
    }

    /// A name for what the kept binding `h` is given next.
    fn fresh_kept(&mut self, h: t::LocalId) -> String {
        let name = self.locals[h.0 as usize].name.clone();
        self.fresh(&name)
    }

    /// End the path with `s`, which holds the chains `children`.
    fn end_with(&mut self, s: c::Stmt, children: Vec<Vec<Origin>>) {
        self.seg.tail = Some((
            s,
            vec![Origin {
                node: self.at,
                value: self.at,
                children,
            }],
        ));
    }

    fn release_hold(&mut self, x: String) {
        self.hold_entries.remove(&x);
        let count = self.release_counts.get(&x).copied().unwrap_or_default();
        let binds = (0..count).map(|_| self.fresh("given")).collect();
        self.push(Frame::Release { x, binds });
    }

    fn push(&mut self, mut f: Frame) {
        // A join point's and a loop exit's common facts are established at
        // its statement, so they belong to the block it is in.
        if let Frame::Join { params, .. }
        | Frame::Loop {
            exit_params: params,
            ..
        } = &mut f
        {
            self.keep_common(params);
        }
        if self.level > 0 {
            match &f {
                Frame::Assign {
                    r: c::RVal::Call { binds, .. },
                    ..
                }
                | Frame::HoldCall { binds, .. }
                | Frame::Release { binds, .. }
                | Frame::Enter { binds, .. } => {
                    let level = self.level;
                    self.scoped_facts
                        .extend(binds.iter().map(|x| (x.clone(), level)));
                }
                _ => {}
            }
        }
        self.seg.frames.push((self.at, f));
    }

    /// Leave a join point or a loop exit with parameters `params` a place for
    /// the facts every arrival knows (`elab.join.common`).
    fn keep_common(&mut self, params: &mut Vec<(String, c::LogicalTy)>) {
        let id = self.next_id;
        self.next_id += 1;
        let x = common::placeholder(self.st, id, params);
        if self.level > 0 {
            self.scoped_facts.push((x, self.level));
        }
    }

    fn ended(&self) -> bool {
        self.seg.tail.is_some()
    }

    fn ty(&mut self, e: &t::Expr) -> R<c::Ty> {
        if let Some((node, ty)) = &self.placed
            && *node == e.node
        {
            return Ok(ty.clone());
        }
        // a value whose type has an index the typer keeps no term for: a
        // local's type is the one it was declared at, from the call it was
        // bound from ([`Self::binder_tys`]), and a static's the one it is
        // written with; a struct literal's has its fields' indices
        if self.tys.has_open_index(e.ty) {
            if let Some(ty) = self.declared_ty(e) {
                return Ok(ty);
            }
            if let Some(ty) = self.struct_literal_ty(e)? {
                return Ok(ty);
            }
            if let Some(ty) = self.struct_field_ty(e)? {
                return Ok(ty);
            }
        }
        // so is a pointer whose type has proofs, which only a written type
        // states
        if self.proof_pointer(e.ty)
            && let Some(ty) = self.declared_ty(e)
        {
            return Ok(ty);
        }
        self.body_ty(e.node, e.ty)
    }

    /// The Core type of the struct field `e` names, moves or borrows, whose
    /// type has an index the typer keeps no term for: each such index is
    /// the one the struct declares the field's type with, at the struct's
    /// own indices (`share: Share<C, { k.state }, s>`). `None` where that
    /// index names another field.
    fn struct_field_ty(&mut self, e: &t::Expr) -> R<Option<c::Ty>> {
        let place = match &e.kind {
            t::ExprKind::Use { place, .. } | t::ExprKind::Borrow { place, .. } => place,
            _ => e,
        };
        let t::ExprKind::Field { base, field } = &place.kind else {
            return Ok(None);
        };
        let (t::Ty::Adt { args, indices, .. }, t::Ty::Adt { .. }) =
            (self.tys.d.ty(e.ty).clone(), self.tys.d.ty(base.ty))
        else {
            return Ok(None);
        };
        let of = self.ty(base)?;
        let c::Ty::Named { name, .. } = &of else {
            return Ok(None);
        };
        let Some(decl) = declared(&self.tys.env.adts.0, name) else {
            return Ok(None);
        };
        let written = decl.fields.iter().find(|(f, _)| f == field);
        let Some((_, c::Ty::Named { indices: at, .. })) = written else {
            return Ok(None);
        };
        let names_a_field: Vec<bool> = at
            .iter()
            .map(|t| t.any_var(self.st, &|x| decl.fields.iter().any(|(f, _)| f == x)))
            .collect();
        let declared = self.fields_of(&of)?;
        let Some((
            _,
            c::Ty::Named {
                name,
                indices: at,
                evidence,
                ..
            },
        )) = declared.into_iter().find(|(f, _)| f == field)
        else {
            return Ok(None);
        };
        if at.len() != indices.len() {
            return Ok(None);
        }
        let mut found = vec![];
        for ((id, t), other) in indices.iter().zip(at).zip(names_a_field) {
            if matches!(self.tys.d.term(*id).kind, t::ExprKind::Hole) {
                if other {
                    return Ok(None);
                }
                found.push(t);
                continue;
            }
            let known = self.tys.index_ids(self.st, e.node, &[*id])?[0];
            found.push(known.subst(self.st, &self.let_values));
        }
        let mut core_args = vec![];
        for a in &args {
            core_args.push(self.body_ty(e.node, *a)?);
        }
        Ok(Some(c::Ty::Named {
            name,
            args: core_args.into(),
            indices: found.into(),
            evidence,
        }))
    }

    /// The Core type of the struct literal `e` whose type has an index the
    /// typer keeps no term for: each such index is the one a field's
    /// value's type has where the struct declares that field's type with
    /// the index (`Raw { bytes, .. }` with `bytes: Bytes<a, n>`).
    fn struct_literal_ty(&mut self, e: &t::Expr) -> R<Option<c::Ty>> {
        let t::ExprKind::Struct { fields, base: None } = &e.kind else {
            return Ok(None);
        };
        let t::Ty::Adt {
            path,
            args,
            indices,
        } = self.tys.d.ty(e.ty).clone()
        else {
            return Ok(None);
        };
        let name = self.tys.path(path);
        let Some(decl) = declared(&self.tys.env.adts.0, &name).cloned() else {
            return Ok(None);
        };
        if decl.indices.len() != indices.len() {
            return Ok(None);
        }
        let mut core_args = vec![];
        for a in &args {
            core_args.push(self.body_ty(e.node, *a)?);
        }
        let mut found = vec![];
        for ((x, _), id) in decl.indices.iter().zip(&indices) {
            if !matches!(self.tys.d.term(*id).kind, t::ExprKind::Hole) {
                let tm = self.tys.index_ids(self.st, e.node, &[*id])?;
                found.push(tm[0]);
                continue;
            }
            let mut at = None;
            for (f, u) in &decl.fields {
                let c::Ty::Named { indices: is, .. } = u else {
                    continue;
                };
                let Some(k) = is
                    .iter()
                    .position(|t| c::tree::tree(self.st, *t) == c::TmTree::Var { x: x.clone() })
                else {
                    continue;
                };
                let Some((_, v)) = fields.iter().find(|(g, _)| g == f) else {
                    continue;
                };
                if let c::Ty::Named { indices: have, .. } = self.ty(v)?
                    && let Some(t) = have.get(k)
                {
                    at = Some(*t);
                    break;
                }
            }
            let Some(t) = at else {
                return Ok(None);
            };
            found.push(t);
        }
        let mut evidence = (self.tys).instance_evidence(self.st, e.node, e.ty, &core_args)?;
        self.define_evidence(&mut evidence.0);
        Ok(Some(c::Ty::Named {
            name,
            args: core_args.into(),
            indices: found.into(),
            evidence,
        }))
    }

    /// The Core type that the local or the static `e` uses, moves, copies
    /// or borrows was declared at.
    fn declared_ty(&self, e: &t::Expr) -> Option<c::Ty> {
        use t::ExprKind as K;
        match &e.kind {
            K::Use { place, .. } | K::Borrow { place, .. } => self.declared_ty(place),
            K::Local(x) => self.owned.get(&self.names[x.0 as usize]).cloned(),
            K::Static(p) => Some(self.tys.static_at(*p)?.ty.clone()),
            _ => None,
        }
    }

    /// The Core type of `id` in the body: a logical local the body
    /// defines stands for its value there (see `let_values`).
    fn body_ty(&mut self, node: t::NodeId, id: t::TyId) -> R<c::Ty> {
        // A type names a run-time local by its value, which stays put:
        // a tuple type may not name one that may change (P0268).
        let mut s = logic::Scope::new(&self.contract, &self.all_locals, &self.names);
        let ty = Types {
            runtime_scope: &self.scope,
            ..self.tys
        }
        .ty_in(self.st, node, id, Some(&mut s))?;
        let ty = self.name_values(node, ty)?;
        Ok(if self.let_values.is_empty() {
            ty
        } else {
            // a part of a tuple the body defines is that component
            let ty = map_ty_terms(self.st, ty, 0, &mut |st, t, _| {
                t.read_parts(st, &self.let_values)
            });
            ty.subst(self.st, &[], &self.let_values)
        })
    }

    /// `ty` with each run-time local of the body it names read by the
    /// logical value the local has here. Core has a logical variable for a
    /// parameter, but none for another local, whose value is the content of
    /// its place. A type may name only a local that never changes (P0268),
    /// so the value is bound once, where a type first names the local, and
    /// every later type on the path reads the same one.
    fn name_values(&mut self, node: t::NodeId, ty: c::Ty) -> R<c::Ty> {
        let (ty, named) = named_in(self.st, ty);
        let mut values = vec![];
        for x in named {
            if let Some(v) = self.value_of(node, &x)? {
                values.push((x, v));
            }
        }
        Ok(ty.subst(self.st, &[], &values))
    }

    /// The logical value the run-time local `x` has here, bound if no type
    /// named the local yet: `None` for a parameter, which Core reads by
    /// name, and for a logical local. Core rejects the binding of a local
    /// that holds no value (P0310).
    fn value_of(&mut self, node: t::NodeId, x: &str) -> R<Option<c::Tm>> {
        if let Some(v) = self.seg.values.get(x) {
            return Ok(Some(c::terms::mk::var(self.st, v)));
        }
        if self.params.contains_key(x) || !self.seg.flow.scope.iter().any(|y| y == x) {
            return Ok(None);
        }
        let Some(l) = self.names.iter().position(|n| n == x) else {
            return Ok(None);
        };
        let id = self.next_id;
        self.next_id += 1;
        let v = self.capture(id, x, self.locals[l].ty, node)?;
        let term = c::terms::mk::var(self.st, &v);
        self.seg.values.insert(x.to_string(), v);
        Ok(Some(term))
    }

    /// Whether the type `id` names a local that was declared without a
    /// value and has none here.
    fn names_unset(&mut self, node: t::NodeId, id: t::TyId) -> R<bool> {
        let flow = &self.seg.flow;
        if flow.once.keys().all(|x| flow.whole.contains(x)) {
            return Ok(false);
        }
        let mut s = logic::Scope::new(&self.contract, &self.all_locals, &self.names);
        let ty = Types {
            runtime_scope: &self.scope,
            ..self.tys
        }
        .ty_in(self.st, node, id, Some(&mut s))?;
        let (_, named) = named_in(self.st, ty);
        let flow = &self.seg.flow;
        Ok(named
            .iter()
            .any(|x| flow.once.contains_key(x) && !flow.whole.contains(x)))
    }

    /// Declare `x` of type `ty`, as `node` writes it, and give it the value
    /// of `e`. A block may give a local that `ty` names its value: `x` is
    /// then declared once the block's statements have run, where the type
    /// means something, and is a local of the scope around the block. Where
    /// the typer keeps no term for an index of `ty`, `x` has the type `e` was
    /// declared at.
    fn declare_with(
        &mut self,
        x: &str,
        (node, ty): (t::NodeId, t::TyId),
        e: &t::Expr,
        at: t::NodeId,
    ) -> R<()> {
        let open = self.tys.has_open_index(ty) || self.unwritten_pointer(ty);
        if !open && self.names_unset(node, ty)? {
            match &e.kind {
                t::ExprKind::Block(b) if b.tail.is_some() => {
                    self.block_with(b, false, |this, tail| {
                        let tail = tail.expect("a tail");
                        this.declare_with(x, (node, ty), tail, at)?;
                        this.seg.flow.scope.retain(|y| y != x);
                        Ok(())
                    })?;
                    if !self.ended() {
                        self.seg.flow.scope.push(x.to_string());
                    }
                    return Ok(());
                }
                _ if arms(e) => {
                    return unsupported(
                        e.node,
                        "a tuple whose type names a local that has no value before these branches",
                    );
                }
                _ => {}
            }
        }
        if self.ended() {
            return Ok(());
        }
        let ty = if open {
            self.ty(e)?
        } else {
            self.body_ty(node, ty)?
        };
        self.declare(x.to_string(), ty);
        self.expr_into(e, Dest::Place(c::Place::Loc { x: x.to_string() }, at))
    }

    /// `t`, with each logical local the body defines standing for its value
    /// (see `let_values`).
    fn defined(&mut self, t: c::Tm) -> c::Tm {
        t.read_parts(self.st, &self.let_values)
            .subst(self.st, &self.let_values)
    }

    /// Evidence names the logical locals the body defines by their values, as
    /// the types it is for do ([`Self::body_ty`]).
    fn define_evidence(&mut self, evidence: &mut [c::Ev]) {
        struct Defined<'a>(&'a mut Store, &'a [(String, c::Tm)]);
        impl c::ids::Ids for Defined<'_> {
            fn tm(&mut self, t: c::Tm) -> c::Tm {
                t.read_parts(self.0, self.1).subst(self.0, self.1)
            }
            fn shape(&mut self, s: c::Shape) -> c::Shape {
                s.subst(self.0, self.1)
            }
        }
        if !self.let_values.is_empty() {
            let mut defined = Defined(self.st, &self.let_values);
            evidence.iter_mut().for_each(|e| e.ids(&mut defined));
        }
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

    fn in_scope(&self, x: &str) -> bool {
        self.seg.flow.scope.iter().any(|y| y == x)
    }

    fn temp(&mut self, ty: c::Ty) -> String {
        let x = self.fresh("t");
        self.declare(x.clone(), ty);
        x
    }

    /// Record that this path writes the place `p`, or all of its local
    /// where a join cannot list the place by itself.
    fn wrote(&mut self, p: &c::Place) {
        let Some(x) = root(p).map(str::to_string) else {
            return;
        };
        self.changed(&Source::Place(x.clone()));
        // A place written while its local is whole is never one a sibling's
        // type mentions: Core refuses that write.
        let path = match self.seg.flow.whole.contains(&x) || self.apart(&x, p) {
            true => writes::apart(writes::fields(p)),
            false => vec![],
        };
        let time = self.write_time();
        self.seg.flow.written.write(x, path, time);
    }

    fn write_time(&mut self) -> writes::Time {
        self.last_write += 1;
        self.last_write
    }

    /// Whether no sibling's type mentions a field on the way from the local
    /// `x` to its part `p`, so that the part may change by itself
    /// (`core.syntax.places`).
    fn apart(&mut self, x: &str, p: &c::Place) -> bool {
        let Some(mut ty) = self.owned.get(x).or(self.params.get(x)).cloned() else {
            return false;
        };
        for f in writes::fields(p) {
            let Ok(mut fields) = self.fields_of(&ty) else {
                return false;
            };
            let name = c::kernel::field_name(&f);
            if fields.iter().any(|(_, u)| u.mentions(self.st, &name)) {
                return false;
            }
            let Some(i) = fields.iter().position(|(g, _)| *g == f) else {
                return false;
            };
            ty = fields.swap_remove(i).1;
        }
        true
    }

    fn write(&mut self, p: c::Place, r: c::RVal) {
        self.write_at(self.at, p, r);
    }

    fn write_at(&mut self, at: t::NodeId, p: c::Place, r: c::RVal) {
        let value = mem::replace(&mut self.at, at);
        if let c::Place::Loc { x } = &p {
            self.seg.flow.whole.insert(x.clone());
            self.seg.flow.open.remove(x);
        }
        self.wrote(&p);
        let mut changed = BTreeSet::new();
        if !self.opaque.is_empty()
            && let c::RVal::Call { args, .. } = &r
        {
            for arg in args {
                if matches!(arg, c::Arg::Mut { .. } | c::Arg::Muts { .. }) {
                    changed.extend(lent_roots(arg));
                }
            }
        }
        self.push(Frame::Assign { p, r, value });
        for x in changed {
            self.record_local(&x);
        }
        self.at = value;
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

    /// An alias's next use has its own bound obligations, in a new context.
    fn fresh_bounds(&mut self, mut p: c::Place) -> c::Place {
        if let Some(Covering { array, hi, .. }) = self.covering(&p) {
            return self.covering_range(array, hi).unwrap_or(p);
        }
        element_steps(&mut p, &mut |_, proof| {
            let id = self.next_id;
            self.next_id += 1;
            *proof = self.id(&c::TmTree::Hole { id });
        });
        p
    }

    /// Freeze each index before the place is read. The read and write
    /// use the same index values and explicit proofs, but distinct holes
    /// so the kernel checks the bounds in each context.
    fn compound_places(&mut self, mut read: c::Place) -> (c::Place, c::Place) {
        element_steps(&mut read, &mut |index, _| {
            if !matches!(index, c::Operand::Const { .. }) {
                let x = self.temp(self.index_ty());
                let slot = c::Place::Loc { x };
                let o = mem::replace(index, c::Operand::Copy { p: slot.clone() });
                self.write(slot, c::RVal::Use { o });
            }
        });
        let mut write = read.clone();
        element_steps(&mut write, &mut |_, proof| {
            let hole = c::tree::tree(self.st, *proof);
            if let Some(of) = hole.hole() {
                let id = self.next_id;
                self.next_id += 1;
                if let Some(&node) = self.strategies.get(&of) {
                    self.strategies.insert(id, node);
                }
                *proof = self.id(&hole.renumber(&[(of, id)]));
            }
        });
        (read, write)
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
                t: Arc::new(self.place_snapshot(p)?),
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
                    ty: Arc::new(goal),
                    value: Arc::new(c::TmTree::Hole { id }),
                    body: Arc::new(c::TmTree::Bound { i: 0 }),
                };
                Element { snapshot, len, i }
                    .read(self.tys.env.pointer_width, base, |g| Ok(hole(g)))
                    .ok()
            }
            c::Place::Stat { x } => self.tys.static_decl(x)?.value.clone(),
            c::Place::Range { .. } => {
                let Covering {
                    array,
                    hi,
                    snapshot,
                    len,
                } = self.covering(p)?;
                let at = self.place_snapshot(&array)?;
                let hi = self.integer_snapshot(&hi)?;
                let width = self.tys.env.pointer_width;
                Some(c::tree::whole_range(width, snapshot, len, at, hi))
            }
            _ => None,
        }
    }

    /// The array the range `p` covers, where it covers one.
    fn covering(&self, p: &c::Place) -> Option<Covering> {
        let c::Place::Range { p, hi, .. } = p else {
            return None;
        };
        self.covering
            .iter()
            .find(|c| c.array == **p && c.hi == **hi)
            .cloned()
    }

    /// Record that the range `p[lo..hi]` of `base` covers an array, if it
    /// does: `lo` is 0, and `hi` the array's length, which it is where the
    /// program leaves it out (`whole`).
    fn note_covering(
        &mut self,
        base: &t::Expr,
        p: &c::Place,
        [lo, hi]: [&c::Operand; 2],
        whole: bool,
    ) -> R<Option<Covering>> {
        use c::tree as tr;
        let width = self.tys.env.pointer_width;
        let t::Ty::Array { elem, len } = self.tys.d.ty(base.ty) else {
            return Ok(None);
        };
        let (elem, len) = (*elem, logic::len_tm(len));
        let (Some(lo), Some(end)) = (self.integer_snapshot(lo), self.integer_snapshot(hi)) else {
            return Ok(None);
        };
        let [lo, end] = [lo, end].map(|n| tr::int_model_of(width, false, n));
        let end = if whole { &len } else { &end };
        if !tr::covers(&lo, end, &len) {
            return Ok(None);
        }
        let covering = Covering {
            array: p.clone(),
            hi: hi.clone(),
            snapshot: self.tys.snapshot_type(base.node, elem)?,
            len,
        };
        if !self
            .covering
            .iter()
            .any(|c| c.array == covering.array && c.hi == covering.hi)
        {
            self.covering.push(covering.clone());
        }
        Ok(Some(covering))
    }

    /// The length of a range that covers an array as a fact of the rest of
    /// the block, as [`Self::range_length`] states another's.
    fn covering_length(&mut self, covering: &Covering) {
        use c::tree as tr;
        let Covering {
            array,
            hi,
            snapshot,
            len,
        } = covering;
        if !root(array).is_some_and(|x| self.readable(x)) {
            return;
        }
        let (Some(at), Some(hi)) = (self.place_snapshot(array), self.integer_snapshot(hi)) else {
            return;
        };
        let hi = tr::int_model_of(self.tys.env.pointer_width, false, hi);
        let list = tr::array_list(snapshot.clone(), len.clone(), at.clone());
        let length = tr::list_len(snapshot.clone(), list);
        let x = self.fresh("range");
        self.known(
            x,
            &tr::eq(tr::c("Nat", &[]), length, hi),
            &tr::array_length(snapshot.clone(), len.clone(), at),
        );
    }

    /// The range `array[0..hi]`, which covers `array`: in bounds, since
    /// `hi` is the array's length.
    fn covering_range(&mut self, array: c::Place, hi: c::Operand) -> Option<c::Place> {
        use c::tree as tr;
        let width = self.tys.env.pointer_width;
        let at = self.integer_snapshot(&hi)?;
        let n = tr::int_model_of(width, false, at);
        let proof = tr::apps(
            tr::c("And.intro", &[]),
            [
                tr::nat_le(tr::nat(0), n.clone()),
                tr::nat_le(n.clone(), n.clone()),
                tr::app(tr::c("Nat.zero_le", &[]), n.clone()),
                tr::app(tr::c("Nat.le.refl", &[]), n),
            ],
        );
        Some(c::Place::Range {
            p: Box::new(array),
            lo: Box::new(self.index_constant(0)),
            hi: Box::new(hi),
            proof: self.id(&proof),
        })
    }

    /// The constant index `n`.
    fn index_constant(&self, n: u64) -> c::Operand {
        c::Operand::Const {
            c: c::Const::Int {
                value: c::Integer::new(false, n.into()).expect("a length fits"),
                width: self.tys.env.pointer_width,
                signed: false,
                size: true,
            },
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

    fn end(&mut self, x: &str) -> R<()> {
        if self.close_any(x) {
            self.seg.flow.scope.retain(|y| y != x);
            return Ok(());
        }
        self.drop_local(x)?;
        self.seg.flow.scope.retain(|y| y != x);
        self.seg.flow.written.end(x);
        self.push(Frame::End { x: x.to_string() });
        Ok(())
    }

    fn unconsumed_linear(&self) -> Unsupported {
        Unsupported {
                node: self.at,
                construct: "an unconsumed linear value".into(),
                diagnostic: Some(SourceError {
                    file: self.tys.d.file,
                    code: crate::codes::UNCONSUMED_LINEAR.0,
                    message: SourceMessage::Plain("a linear value would be discarded here"),
                    help: "Move the value into a consuming call or explicitly take it apart before leaving this scope.".into(),
                }),
                internal: false,
                file: None,
            }
    }

    fn note_opaque_read(&mut self, node: t::NodeId, p: &c::Place) {
        let mut fields = vec![];
        let Some(x) = field_path(p, &mut fields) else {
            return;
        };
        let Some(mut open) = self.seg.flow.open.get(x) else {
            return;
        };
        for f in fields {
            match open.get(f) {
                Some(Part::Open(next)) => open = next,
                Some(Part::Moved) => {
                    self.moved_reads.push(node);
                    return;
                }
                None => return,
            }
        }
    }

    fn source_use(&self, node: t::NodeId) -> Option<&t::OpaqueUse> {
        self.opaque
            .binary_search_by_key(&node, |p| p.0)
            .ok()
            .map(|i| &self.opaque[i].1)
    }

    /// The type arguments that mention a hidden type, by their positions
    /// among those that `f` is instantiated at: the callee's as written, or
    /// first those of the implementation that the call selects.
    fn public_slots(
        &self,
        f: &c::Target,
        callee: &t::Callee,
        source: t::OpaqueUse,
    ) -> Vec<(usize, t::TyId)> {
        let member = self.tys.env.members.get(self.tys.d.path_of(callee.item));
        match (&f.callee, member) {
            (c::Callee::Fn { .. }, Some(m)) => {
                let own = callee.types.len() - m.trait_arity;
                let lead = f.types.len() - own;
                (source.implementation.into_iter())
                    .chain((source.arguments.into_iter()).filter_map(|(slot, ty)| {
                        Some((slot.checked_sub(m.trait_arity)? + lead, ty))
                    }))
                    .collect()
            }
            _ => source.arguments,
        }
    }

    /// A move discharges only the obligations below the moved field.
    fn linear_left(&self, x: &str, prefix: &[String]) -> bool {
        let Some(paths) = self.opaque_linear.get(x) else {
            return false;
        };
        paths
            .iter()
            .any(|path| path.starts_with(prefix) && Self::path_live(&self.seg.flow, x, path))
    }

    fn path_live(flow: &Flow, x: &str, path: &[String]) -> bool {
        if flow.whole.contains(x) {
            return true;
        }
        let Some(mut fields) = flow.open.get(x) else {
            return false;
        };
        for field in path {
            match fields.get(field) {
                Some(Part::Moved) => return false,
                Some(Part::Open(next)) => fields = next,
                None => return true,
            }
        }
        true
    }

    /// Agreement can forget a place that is only initialized on some
    /// paths. Forgetting an outstanding linear obligation would drop it.
    fn agree_linear(&self, scope: &[String], arrivals: &[Flow]) -> R<Flow> {
        let flow = agree(scope, arrivals);
        if self.opaque_linear.is_empty() {
            return Ok(flow);
        }
        for x in scope {
            if let Some(paths) = self.opaque_linear.get(x)
                && paths.iter().any(|path| {
                    !Self::path_live(&flow, x, path)
                        && arrivals.iter().any(|a| Self::path_live(a, x, path))
                })
            {
                return Err(self.unconsumed_linear());
            }
            // An open product must have the same remaining fields on
            // every path, even when its witness happens to be plain.
            if self.opaque_linear.contains_key(x)
                && !flow.open.contains_key(x)
                && arrivals
                    .iter()
                    .any(|a| a.open.get(x).is_some_and(|o| !all_there(o)))
            {
                return Err(Unsupported {
                    node: self.at,
                    construct: "inconsistent partial moves".into(),
                    diagnostic: Some(SourceError {
                        file: self.tys.d.file,
                        code: crate::codes::MOVED_ON_ONE_PATH.0,
                        message: SourceMessage::Plain("the paths reaching this point disagree about which values have been moved"),
                        help: "Move the same values on every path, or replace them before the paths meet.".into(),
                    }),
                    internal: false,
                    file: None,
                });
            }
        }
        Ok(flow)
    }

    /// Drop `x` if it is an owned local, whole, of a type that is not plain
    /// (`elab.table`: a place going out of scope).
    fn drop_local(&mut self, x: &str) -> R<()> {
        if self.linear_left(x, &[]) {
            return Err(self.unconsumed_linear());
        }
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
        if let Some(&(of, gives)) = self.given_by_drop.get(x) {
            let which = match ty {
                _ if self.linear(&ty) => Some("which is linear"),
                // no bound says what an associated type is
                c::Ty::Assoc { .. } => Some("which may be linear"),
                _ => None,
            };
            if let Some(which) = which {
                return Err(self.tys.lost_give(self.at, of, gives, which));
            }
        }
        let p = c::Place::Loc { x: x.to_string() };
        if self.drop_self.as_deref() == Some(x) {
            return self.drop_fields(p, &ty);
        }
        self.drop_value(p, &ty)
    }

    /// The end of a drop's whole `self` (`core.check.drop-def`): the drops
    /// of its fields, in declaration order, after opening it, or of the
    /// payload of an enum, and nothing when every one is plain.
    fn drop_fields(&mut self, p: c::Place, ty: &c::Ty) -> R<()> {
        if let c::Ty::Named { name, args, .. } = ty
            && declared(&self.tys.env.adts.1, name).is_some()
        {
            // a `case` moves the payload out, and with it all of `self`
            return if self.plain(ty) {
                Ok(())
            } else {
                self.consume_enum(p, name, args)
            };
        }
        let fields = self.fields_of(ty)?;
        if fields.iter().all(|(_, u)| self.plain(u)) {
            return Ok(());
        }
        self.push(Frame::Unpack { p: p.clone() });
        self.drop_open(p, ty, &Opened::new())
    }

    /// Whether the type is a struct or enum declared linear.
    fn linear(&self, ty: &c::Ty) -> bool {
        let c::Ty::Named { name, .. } = ty else {
            return false;
        };
        let enums = &self.tys.env.adts.1;
        self.linear_struct_named(name) || enums.iter().any(|e| e.name == *name && e.linear)
    }

    /// `drop<T>(move p)` (`core.ctx.drop`): the drop of a type parameter's
    /// class, or of a type's `Drop` implementation.
    fn drop_call(&mut self, p: c::Place, ty: &c::Ty) -> R<()> {
        if let Some(drop) = self.drop_of(ty)? {
            return self.drop_with(p, &drop, ty);
        }
        let u = self.temp(c::Ty::unit());
        let call = c::RVal::Call {
            f: c::Target {
                callee: c::Callee::Fn { g: DROP.into() },
                types: [ty.clone()].into(),
                indices: List::new(),
                evidence: List::new(),
            },
            args: vec![c::Arg::Val {
                o: c::Operand::Move { p },
            }],
            largs: vec![],
            binds: vec![],
            apart: vec![],
        };
        self.push(Frame::Assign {
            value: self.at,
            p: c::Place::Loc { x: u.clone() },
            r: call,
        });
        self.end(&u)
    }

    /// The drop of the whole value in `p` where its type is not `Discard`: a
    /// call of its `drop`, which takes the value and finds what it borrows in
    /// scope here (`values.drop.call`).
    fn drop_with(&mut self, p: c::Place, drop: &t::DropOf, ty: &c::Ty) -> R<()> {
        let node = self.at;
        let by = self
            .tys
            .evidence(self.st, node, &drop.by, std::slice::from_ref(ty), &[])?;
        let member = c::Name::new("drop");
        let f = match by {
            c::Ev::Impl {
                name,
                types,
                indices,
                reqs,
            } => {
                let members = self.tys.env.impl_members.get(&name);
                let Some(g) = members.and_then(|ms| ms.get(member.as_str())).cloned() else {
                    return bug(node, "an implementation of `Drop` without a `drop`");
                };
                c::Target {
                    callee: c::Callee::Fn { g: g.into() },
                    types,
                    indices,
                    evidence: reqs,
                }
            }
            by => {
                let r#trait = match &drop.by {
                    t::ImplRef::Bound(r, _) => self.tys.path(r.r#trait),
                    _ => return bug(node, "a `drop` given by no bound"),
                };
                c::Target {
                    callee: c::Callee::Member {
                        r#trait,
                        args: vec![ty.clone()].into(),
                        m: member,
                        indices: vec![].into(),
                    },
                    types: vec![].into(),
                    indices: vec![].into(),
                    evidence: vec![by].into(),
                }
            }
        };
        let needs =
            [(drop.needs, t::Mode::Shr), (drop.needs_mut, t::Mode::Mut)].map(|(ty, mode)| {
                t::Entry::Perm {
                    ty,
                    mode,
                    explicit: None,
                }
            });
        let lent = mem::take(&mut self.lent);
        let found = self.value_args(node, &mut vec![], &needs);
        self.lent = lent;
        let mut args = vec![c::Arg::Val {
            o: c::Operand::Move { p },
        }];
        args.extend(found.map_err(|e| self.tys.unmet_drop(e, drop.ty))?);
        let gives = match self.tys.unit_entry(drop.gives) {
            true => c::Ty::unit(),
            false => self.entry_type(node, drop.gives)?,
        };
        let u = self.temp(c::Ty::tuple(vec![c::Ty::unit(), gives.clone()]));
        let at = c::Place::Loc { x: u.clone() };
        self.write(
            at.clone(),
            c::RVal::Call {
                f,
                args,
                largs: vec![],
                binds: vec![],
                apart: vec![],
            },
        );
        if !self.tys.unit_entry(drop.gives) {
            let part = c::Place::Field {
                p: Box::new(at),
                f: "1".into(),
            };
            let o = self.take_part(node, part, &gives)?;
            let x = match self.emptied_place(&gives) {
                Some(place) => place,
                None => self.given_local(drop, gives),
            };
            self.write(c::Place::Loc { x }, c::RVal::Use { o });
        }
        self.end(&u)
    }

    /// A local for what `drop` gave, of type `ty`. It is in scope from here
    /// on, as what a call written here gives would be
    /// (`values.drop.order`).
    fn given_local(&mut self, drop: &t::DropOf, ty: c::Ty) -> String {
        let x = self.fresh("given");
        // a loop's body is read more than once, each time from its locals
        self.locals.to_mut().truncate(self.names.len());
        self.locals.to_mut().push(t::LocalDecl {
            name: "_".into(),
            ty: drop.gives,
            opaque_linear: false,
            mutable: true,
            node: self.at,
        });
        self.names.push(x.clone());
        self.given_by_drop.insert(x.clone(), (drop.ty, drop.gives));
        self.declare(x.clone(), ty);
        x
    }

    /// The `drop` that a value of type `ty` ends by where it asks for
    /// something or gives something (`TypedDecl.drops`).
    fn drop_of(&mut self, ty: &c::Ty) -> R<Option<t::DropOf>> {
        let drops = &self.tys.d.drops;
        if drops.is_empty() {
            return Ok(None);
        }
        let ty = self.normal_type(ty);
        for drop in drops {
            // one indexed by a name that is not in scope here is another type
            if self.entry_type(self.at, drop.ty).is_ok_and(|t| t == ty) {
                return Ok(Some(drop.clone()));
            }
        }
        Ok(None)
    }

    /// The `Drop` implementation's function of a struct or enum type.
    fn drop_impl(&self, ty: &c::Ty) -> Option<&str> {
        let c::Ty::Named { name, .. } = ty else {
            return None;
        };
        let env = self.tys.env;
        let s = declared(&env.adts.0, name).map(|d| &d.drop);
        let e = declared(&env.adts.1, name).map(|d| &d.drop);
        s.or(e)?.as_deref()
    }

    /// Whether the type has a `drop` that does not hold of it here, so that
    /// it is linear (`TypedDecl.undropped`).
    fn undropped(&mut self, ty: &c::Ty) -> bool {
        if self.tys.d.undropped.is_empty() || self.drop_impl(ty).is_none() {
            return false;
        }
        let ty = self.normal_type(ty);
        let types = &self.tys.d.undropped;
        (types.iter()).any(|&u| self.entry_type(self.at, u).is_ok_and(|t| t == ty))
    }

    /// Whether the type has a `drop` of its own that holds of it: that takes
    /// the whole value (`values.open.owned`).
    fn own_drop(&mut self, ty: &c::Ty) -> bool {
        self.drop_impl(ty).is_some() && !self.derives_drop(ty) && !self.undropped(ty)
    }

    /// Whether the `Drop` of the type was derived: it does what dropping the
    /// parts would, so that a value may be taken apart
    /// (`values.drop.derive`).
    fn derives_drop(&self, ty: &c::Ty) -> bool {
        let c::Ty::Named { name, .. } = ty else {
            return false;
        };
        let env = self.tys.env;
        declared(&env.adts.0, name).is_some_and(|d| d.derived_drop)
            || declared(&env.adts.1, name).is_some_and(|d| d.derived_drop)
    }

    /// Drop every owned local in scope before a return but for the ones in
    /// `kept`, and return what the drops gave.
    fn drop_but(&mut self, kept: &[String]) -> R<Vec<String>> {
        let first = self.ends_from(0);
        for x in first.iter().filter(|x| !kept.contains(x)) {
            if !self.close_any(x) {
                self.drop_local(x)?;
            }
        }
        let mut given = self.ends_from(0);
        given.retain(|x| !first.contains(x));
        Ok(given)
    }

    /// Drop every owned local in scope before a return.
    fn drop_all(&mut self) -> R<()> {
        let given = self.drop_but(&[])?;
        self.let_go(given)
    }

    /// Drop `xs`, and what their drops give.
    fn let_go(&mut self, mut xs: Vec<String>) -> R<()> {
        while !xs.is_empty() {
            let before: BTreeSet<String> = self.seg.flow.scope.iter().cloned().collect();
            for x in &xs {
                self.drop_local(x)?;
            }
            xs = self.ends_from(0);
            xs.retain(|x| !before.contains(x));
        }
        Ok(())
    }

    /// Close the trait value place the scope entry `x` keeps open, if it
    /// is one: `pack` it with its payload whole (`core.any.close`); with the
    /// payload moved out, the place is moved-out (`core.any.exit`).
    fn close_any(&mut self, x: &str) -> bool {
        let Some(p) = self.any_opens.get(x).cloned() else {
            return false;
        };
        if self.seg.flow.whole.remove(x) {
            // a place opened with access to write it has new content
            // after `pack`
            if let Some(r) = root(&p)
                && !self.shared.contains(r)
            {
                self.wrote(&p);
            }
            self.push(Frame::Pack { p });
        }
        if let Some(held) = self.any_holds.get(x) {
            self.release_hold(held.clone());
        }
        true
    }

    /// The locals declared after the first `depth` in the order they end
    /// (`values.drop.order`): latest first, but for the permissions, which
    /// a `drop` may borrow until the others are gone.
    fn ends_from(&self, depth: usize) -> Vec<String> {
        let phantom = |ty| self.tys.env.classes(&self.scope, |c| c.phantom(ty));
        let (last, mut order): (Vec<String>, Vec<String>) = (self.seg.flow.scope[depth..].iter())
            .rev()
            .cloned()
            .partition(|x| {
                !self.any_opens.contains_key(x)
                    && (self.owned.get(x))
                        .is_none_or(|ty| self.drop_impl(ty).is_none() && phantom(ty))
            });
        order.extend(last);
        order
    }

    /// The drop of the whole value in `p` (`elab.table`): nothing for a
    /// plain type; `drop<T>` for a type parameter; the drops of the fields,
    /// after opening the place, for a struct or tuple.
    fn drop_value(&mut self, p: c::Place, ty: &c::Ty) -> R<()> {
        if self.plain(ty) {
            return Ok(());
        }
        // one that is linear for a field ends by the ends of its fields
        let undropped = self.undropped(ty);
        if self.drop_impl(ty).is_some() && !undropped {
            return self.drop_call(p, ty);
        }
        // A whole explicitly linear struct or enum needs a source consumption.
        // Automatically unpacking its fields cannot discharge the outer
        // obligation, even if all the fields are plain.
        if self.linear(ty) || undropped && !self.derives_drop(ty) {
            return Err(self.unconsumed_linear());
        }
        // A caller cannot unpack a sealed aggregate to drop its fields.
        // Pass the intact value to the ordinary checked drop operation.
        if let c::Ty::Named { name, .. } = ty
            && let Some(owner) = self
                .tys
                .env
                .adts
                .0
                .iter()
                .find(|d| &d.name == name)
                .and_then(|d| d.sealed.as_deref())
            && (owner.is_empty()
                || (self.tys.d.module != owner
                    && !self
                        .tys
                        .d
                        .module
                        .strip_prefix(owner)
                        .is_some_and(|rest| rest.starts_with("::"))))
        {
            return self.drop_call(p, ty);
        }
        match ty {
            // The checker validates Discard on the projection under
            // the current bounds. The backend drops the selected type.
            c::Ty::Param { .. } | c::Ty::Assoc { .. } | c::Ty::Any { .. } => self.drop_call(p, ty),
            // Drop an intact array in index order. Core checks Discard on
            // the element type, including any bounds from an opening.
            c::Ty::Array { .. } => self.drop_call(p, ty),
            c::Ty::Tuple { .. } => {
                self.push(Frame::Unpack { p: p.clone() });
                self.drop_open(p, ty, &Opened::new())
            }
            c::Ty::Named { name, args, .. } if declared(&self.tys.env.adts.1, name).is_some() => {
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
                self.consume_enum(p, name, args)
            }
            c::Ty::Named { .. } => {
                self.push(Frame::Unpack { p: p.clone() });
                self.drop_open(p, ty, &Opened::new())
            }
            _ => unsupported(self.at, "dropping a value of this type"),
        }
    }

    /// The fields of a struct or tuple type, with their types.
    fn fields_of(&mut self, ty: &c::Ty) -> R<Vec<(String, c::Ty)>> {
        match ty {
            c::Ty::Tuple { elems, .. } => Ok(elems
                .iter()
                .enumerate()
                .map(|(i, u)| (i.to_string(), u.clone()))
                .collect()),
            c::Ty::Named {
                name,
                args,
                indices,
                ..
            } => {
                let Some(d) = declared(&self.tys.env.adts.0, name) else {
                    return unsupported(self.at, "dropping a value of this type");
                };
                let sigma: Vec<(c::Name, c::Ty)> = d
                    .type_params
                    .iter()
                    .map(|q| q.name)
                    .zip(args.iter().cloned())
                    .collect();
                let at: Vec<(String, c::Tm)> = d
                    .indices
                    .iter()
                    .map(|(x, _)| x.clone())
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

    /// Whether nothing moves out of the value in `p`: its type has a `drop`
    /// of its own, which takes the whole value (`values.open.owned`). Only
    /// that `drop` takes its `self` apart.
    fn kept_whole(&mut self, p: &c::Place, ty: &c::Ty) -> bool {
        !self.is_drop_self(p) && self.own_drop(ty)
    }

    /// Whether a value around the place `p` is [`Self::kept_whole`].
    fn in_kept_whole(&mut self, p: &c::Place) -> bool {
        let mut inner = p;
        while let c::Place::Field { p, .. }
        | c::Place::Elem { p, .. }
        | c::Place::Payload { p, .. } = inner
        {
            inner = p;
            if (self.place_core_ty(inner)).is_some_and(|ty| self.kept_whole(inner, &ty)) {
                return true;
            }
        }
        false
    }

    fn payload_moved(&self, node: t::NodeId) -> Unsupported {
        Unsupported {
            node,
            construct: "a payload moved out of an enum with a `Drop`".into(),
            diagnostic: Some(SourceError {
                file: self.tys.d.file,
                code: crate::codes::USED_OPEN.0,
                message: SourceMessage::Plain(
                    "the payload of a value whose type implements `Drop` is moved out here",
                ),
                help: "Its `drop` takes the whole value. Borrow the payload instead.".into(),
            }),
            internal: false,
            file: None,
        }
    }

    /// Close the open place `p`, which ends here, if its type implements
    /// `Drop` (`values.open.owned`): its `drop` takes the whole value, and
    /// dropping the fields one by one would leave it out. A pattern that
    /// moved nothing out leaves the value whole; a missing field is an
    /// error. Whether `p` was closed.
    fn close_to_end(&mut self, p: &c::Place, ty: &c::Ty, open: &Opened) -> R<bool> {
        if !self.own_drop(ty) {
            return Ok(false);
        }
        if all_there(open) {
            self.close(p, open);
            return Ok(true);
        }
        Err(Unsupported {
            node: self.at,
            construct: "a value with a `Drop` implementation that is not whole".into(),
            diagnostic: Some(SourceError {
                file: self.tys.d.file,
                code: crate::codes::USED_OPEN.0,
                message: SourceMessage::Plain(
                    "a value whose type implements `Drop` ends here with a field moved out",
                ),
                help: "Its `drop` takes the whole value. Put the field back first, or borrow or copy the field where it is moved out.".into(),
            }),
            internal: false,
            file: None,
        })
    }

    /// Pack the open place `p`, none of whose fields is moved out, after the
    /// fields that are open themselves.
    fn close(&mut self, p: &c::Place, open: &Opened) {
        for (f, part) in open {
            if let Part::Open(inner) = part {
                let fp = c::Place::Field {
                    p: Box::new(p.clone()),
                    f: f.clone(),
                };
                self.close(&fp, inner);
            }
        }
        self.push(Frame::Pack { p: p.clone() });
    }

    /// Whether `p` is the `self` of the `drop` being elaborated.
    fn is_drop_self(&self, p: &c::Place) -> bool {
        matches!(p, c::Place::Loc { x } if self.drop_self.as_ref() == Some(x))
    }

    /// The drops of the fields of the open place `p` that are still
    /// initialized (`values.open.owned`), in declaration order. The `self`
    /// of a `drop` need not be whole at the end (`values.drop.fields-out`).
    fn drop_open(&mut self, p: c::Place, ty: &c::Ty, open: &Opened) -> R<()> {
        if !self.is_drop_self(&p) && self.close_to_end(&p, ty, open)? {
            return self.drop_call(p, ty);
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
        // A drop's `self` ends open one level deep (`core.check.drop-def`),
        // so a field that was taken apart is given up as a whole.
        if matches!(&p, c::Place::Field { p, .. } if self.is_drop_self(p)) {
            self.push(Frame::Clear { p });
        }
        Ok(())
    }

    /// The value in `p`, moved to a temporary.
    fn taken(&mut self, p: c::Place, ty: c::Ty) -> String {
        let t = self.temp(ty);
        let o = c::Operand::Move { p };
        self.write(c::Place::Loc { x: t.clone() }, c::RVal::Use { o });
        t
    }

    /// The parts of an open place's old value that are still in it and have
    /// something to drop, each moved into a temporary of its own, in field
    /// order; parts with nothing to drop end here (`mach.assign`: the new
    /// value is written before any of the old value's drops run, and the
    /// temporaries end after it).
    fn take_open(
        &mut self,
        p: c::Place,
        ty: &c::Ty,
        open: &Opened,
        out: &mut Vec<String>,
    ) -> R<()> {
        if self.close_to_end(&p, ty, open)? {
            out.push(self.taken(p, ty.clone()));
            return Ok(());
        }
        for (f, u) in self.fields_of(ty)? {
            let fp = c::Place::Field {
                p: Box::new(p.clone()),
                f: f.clone(),
            };
            match open.get(&f) {
                None if self.plain(&u) => self.drop_value(fp, &u)?,
                None => out.push(self.taken(fp, u)),
                Some(Part::Moved) => {}
                Some(Part::Open(inner)) => self.take_open(fp, &u, inner, out)?,
            }
        }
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
        let mut o = self.operand(value)?;
        if self.ended() {
            return Ok(());
        }
        // The right side runs first, so it may be what moved the value.
        if !self.seg.flow.whole.contains(&x) && !self.seg.flow.open.contains_key(&x) {
            return unsupported(e.node, "an assignment to a field of a moved value");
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
        if self.linear_left(&x, &fs) {
            return Err(self.unconsumed_linear());
        }
        // A join can give a field its own name, independently of the
        // aggregate that contains it. Retain its source type too.
        if self
            .source_use(value.node)
            .is_some_and(|u| u.public.is_some())
        {
            self.opaque_fields
                .entry(x.clone())
                .or_default()
                .insert(fs.clone(), (value.node, value.ty));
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
        // `mach.assign`: the new value is installed, then the old one ends;
        // a field moved out has none, and a plain one is only cleared.
        let ty = self.ty(place)?;
        let mut olds = Vec::new();
        match old {
            None if self.plain(&ty) => {
                self.push(Frame::Clear { p: p.clone() });
                self.write_at(e.node, p, c::RVal::Use { o });
            }
            None => {
                let t = self.temp(ty);
                self.write_at(
                    e.node,
                    c::Place::Loc { x: t.clone() },
                    c::RVal::Replace { p, o },
                );
                olds.push(t);
            }
            Some(Part::Moved) => self.write_at(e.node, p, c::RVal::Use { o }),
            Some(Part::Open(fields)) => {
                self.take_open(p.clone(), &ty, &fields, &mut olds)?;
                self.push(Frame::Clear { p: p.clone() });
                self.write_at(e.node, p, c::RVal::Use { o });
            }
        }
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
        // Only the closed record has a snapshot.
        self.record_local(&x);
        for t in olds {
            self.drop_local(&t)?;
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
        if self
            .source_use(place.node)
            .is_some_and(|u| !u.linear.is_empty())
        {
            return Err(self.unconsumed_linear());
        }
        let old = self.temp(ty);
        // The place changes too: a join after this lists it.
        self.wrote(&p);
        let owner = root(&p)
            .filter(|_| !self.opaque.is_empty())
            .map(str::to_owned);
        self.write_at(
            e.node,
            c::Place::Loc { x: old.clone() },
            c::RVal::Replace { p, o },
        );
        if let Some(x) = owner {
            self.record_local(&x);
        }
        // A union has no runtime tag to branch on. Consume the replaced
        // slot by value, requiring a proof about the OLD snapshot. No
        // payload binding means no obligation for T, even for T: ?Discard.
        if let Some(empty) = self.empty_slot_variant(&self.owned[&old]) {
            self.seg.flow.whole.remove(&old);
            let proof = self.hole();
            let h = self.fresh("h");
            self.push(Frame::SelectVal {
                o: c::Operand::Move {
                    p: c::Place::Loc { x: old },
                },
                v: empty,
                proof,
                h,
                binds: vec![],
            });
        } else {
            self.drop_local(&old)?;
        }
        self.unit_into(dest);
        Ok(())
    }

    /// Record a move out of `p` (`values.open.move`). A move of a field
    /// opens the owned local it is in, and each enclosing field, with
    /// `unpack` where it is whole. Anything else the move breaks, Core
    /// rejects; the flow then only stops tracking the local.
    fn moved(&mut self, node: t::NodeId, p: &c::Place) -> R<()> {
        if matches!(p, c::Place::AnyPayload { .. }) {
            return self.any_payload_moved(node, p);
        }
        let mut fs = Vec::new();
        let Some(x) = field_path(p, &mut fs).map(str::to_string) else {
            let mut whole = p;
            while let c::Place::Field { p, .. } | c::Place::Elem { p, .. } = whole {
                whole = p;
            }
            return match whole {
                c::Place::Stat { .. } => Err(Unsupported {
                    node,
                    file: None,
                    construct: "moving out of a static".into(),
                    internal: false,
                    diagnostic: Some(SourceError {
                        file: self.tys.d.file,
                        code: crate::codes::MOVED_FROM_SHARED.0,
                        message: SourceMessage::Plain("a value cannot be moved out of a static"),
                        help: "Every function that names the static reads it. Take it by `&`, or copy what is `Copy`.".into(),
                    }),
                }),
                c::Place::Payload { .. } if self.in_kept_whole(p) => {
                    Err(self.payload_moved(node))
                }
                // read in place until the arm commits
                c::Place::Payload { .. } => Err(Unsupported {
                    node,
                    file: None,
                    construct: "a payload moved out by a guard".into(),
                    internal: false,
                    diagnostic: Some(SourceError {
                        file: self.tys.d.file,
                        code: crate::codes::MOVED_FROM_SHARED.0,
                        message: SourceMessage::Plain(
                            "a guard moves a value out of the matched place, which it holds by `&`",
                        ),
                        help: "A later arm may still match the whole value. Borrow it in the guard, or move it in the arm's body.".into(),
                    }),
                }),
                _ => unsupported(node, "moving out of this place"),
            };
        };
        let Some((last, inner)) = fs.split_last() else {
            self.seg.flow.whole.remove(&x);
            self.seg.flow.open.remove(&x);
            if self.exits.values().any(|e| e.place == x) {
                self.used_up.insert(x, node);
            }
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
        open.insert(last.to_string(), Part::Moved);
        for p in unpacks {
            self.push(Frame::Unpack { p });
        }
        Ok(())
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

    /// Take the enum apart and end its remaining payloads. A linear enum
    /// requires a successful by-value pattern before we may do this.
    fn consume_enum(&mut self, p: c::Place, name: &str, args: &[c::Ty]) -> R<()> {
        let e = declared(&self.tys.env.adts.1, name).cloned();
        let e = e.expect("the enum is declared");
        let sigma: Vec<(c::Name, c::Ty)> = e
            .type_params
            .iter()
            .map(|q| q.name)
            .zip(args.iter().cloned())
            .collect();
        self.consume_variants(p, &e, &sigma)
    }

    /// A guarded arm on an owned linear enum wins (`values.match.move`):
    /// its guard read the payload in place, and failing would have left
    /// the value whole for the next arm. Now the value moves: a `case` by
    /// value at the variant the tree tested, every other variant refuted
    /// by that test, and the arm's names bound by value from the tested
    /// variant's payload. A Copy name was already copied out, but still
    /// moves the value, as it does in a match without a guard; the rest
    /// of the payload drops when the arm ends.
    fn commit_arm(
        &mut self,
        node: t::NodeId,
        p: c::Place,
        name: &str,
        args: &[c::Ty],
        binds: &[(t::LocalId, c::Place, Binding)],
        declare: bool,
    ) -> R<()> {
        let mut read = vec![];
        for (x, q, how) in binds {
            if *how == Binding::Read {
                let provisional = self.aliases.remove(x).is_some();
                read.push((*x, q.clone(), provisional));
            }
        }
        if read.is_empty() {
            // the arm binds nothing: the value it tested is taken apart
            // and dropped
            self.moved(node, &p)?;
            return self.consume_enum(p, name, args);
        }
        self.commit_at(node, p, name, args, read, declare)
    }

    /// [`Self::commit_arm`] at the owned enum `p`: the variant the names'
    /// places pass through is moved out, and a name inside an enum in that
    /// payload commits that enum in turn. A provisional name is bound from
    /// the payload; the others were copied already.
    fn commit_at(
        &mut self,
        node: t::NodeId,
        p: c::Place,
        name: &str,
        args: &[c::Ty],
        binds: Vec<CommitBind>,
        declare: bool,
    ) -> R<()> {
        let tested = binds.iter().find_map(|(_, q, _)| tested_variant(q, &p));
        let Some(v) = tested else {
            return unsupported(node, "a guarded arm that binds the whole value");
        };
        let e = declared(&self.tys.env.adts.1, name).cloned();
        let e = e.expect("the enum is declared");
        let sigma: Vec<(c::Name, c::Ty)> = e
            .type_params
            .iter()
            .map(|q| q.name)
            .zip(args.iter().cloned())
            .collect();
        let h = self.fresh("h");
        let mut arms = vec![];
        let mut payload = vec![];
        for (w, tys) in &e.variants {
            let xs: Vec<(String, c::Ty)> = tys
                .iter()
                .map(|t| (self.fresh("x"), t.subst_types(&sigma)))
                .collect();
            let names = xs.iter().map(|(x, _)| x.clone()).collect();
            if *w == v {
                payload = xs;
                arms.push((w.clone(), names, None));
                continue;
            }
            let id = self.next_id;
            self.next_id += 1;
            let t = self.id(&c::TmTree::Hole { id });
            let closed = (
                c::Stmt::Absurd { t },
                vec![Origin {
                    node,
                    value: node,
                    children: vec![],
                }],
            );
            arms.push((w.clone(), names, Some(closed)));
        }
        self.moved(node, &p)?;
        self.push(Frame::Commit {
            o: c::Operand::Move { p: p.clone() },
            h,
            v: v.clone(),
            arms,
        });
        for (x, t) in &payload {
            self.owned.insert(x.to_string(), t.clone());
            self.seg.flow.scope.push(x.to_string());
            self.seg.flow.whole.insert(x.to_string());
        }
        // names inside an enum component of the payload commit it next
        let mut nested: Vec<(usize, Vec<CommitBind>)> = vec![];
        for (x, q, provisional) in binds {
            let Some(from) = rebased(&q, &p, &v, &payload) else {
                return unsupported(node, "a guarded binding outside the tested payload");
            };
            if let Some(i) = payload.iter().position(|(y, _)| {
                tested_variant(&from, &c::Place::Loc { x: y.to_string() }).is_some()
            }) {
                match nested.iter_mut().find(|(j, _)| *j == i) {
                    Some((_, group)) => group.push((x, from, provisional)),
                    None => nested.push((i, vec![(x, from, provisional)])),
                }
                continue;
            }
            if !provisional {
                continue;
            }
            let local = self.local(x);
            let ty = self.binder_ty(node, x)?;
            self.moved(node, &from)?;
            if declare {
                self.declare(local.clone(), ty);
            }
            self.write(
                c::Place::Loc { x: local },
                c::RVal::Use {
                    o: c::Operand::Move { p: from },
                },
            );
        }
        for (i, group) in nested {
            let (y, ty) = payload[i].clone();
            // a Copy enum's names were all copied; it is not moved
            if self.copy(&ty) {
                continue;
            }
            let c::Ty::Named { name, args, .. } = ty else {
                return unsupported(
                    node,
                    "a guarded binding inside a payload that is not an enum",
                );
            };
            self.commit_at(
                node,
                c::Place::Loc { x: y.to_string() },
                &name,
                &args,
                group,
                declare,
            )?;
        }
        Ok(())
    }

    /// The consumption of an enum value in `p` (`elab.table`, RFC 0034): a `case`
    /// that moves it in every arm, each arm binding the variant's whole
    /// runtime payload and dropping it as its locals end, then a join where
    /// the rest of the block goes on.
    fn consume_variants(
        &mut self,
        p: c::Place,
        e: &c::EnumDecl,
        sigma: &[(c::Name, c::Ty)],
    ) -> R<()> {
        let j = self.fresh("j");
        let h = self.fresh("h");
        let base = self.seg.flow.clone();
        let depth = base.scope.len();
        let mut arms = Vec::new();
        let mut children = Vec::new();
        let mut arrivals = Vec::new();
        for (v, tys) in &e.variants {
            let xs: Vec<(String, c::Ty)> = tys
                .iter()
                .map(|t| (self.fresh("x"), t.subst_types(sigma)))
                .collect();
            let (s, a) = self.arm(depth, Exit::Jump(j.clone()), |fx| {
                for (x, t) in &xs {
                    fx.owned.insert(x.clone(), t.clone());
                    fx.seg.flow.scope.push(x.clone());
                    fx.seg.flow.whole.insert(x.clone());
                }
                Ok(())
            })?;
            let s = s.close();
            // Every arm has a binder list, so every arm moves the value
            // (RFC 0034), `V()` included.
            let binds = xs.into_iter().map(|(x, _)| x).collect();
            arms.push((v.clone(), (Some(binds), s.0)));
            children.push(s.1);
            arrivals.extend(a);
        }
        let case = c::Stmt::Case {
            o: c::Operand::Move { p },
            h,
            arms,
        };
        if arrivals.is_empty() {
            self.end_with(case, children);
            return Ok(());
        }
        let rest = (
            case,
            vec![Origin {
                node: self.at,
                value: self.at,
                children,
            }],
        );
        self.join(j, &base.scope, &arrivals, rest)
    }

    /// End every local declared after the first `depth`, and what their
    /// drops give.
    fn end_to(&mut self, depth: usize) -> R<()> {
        while self.seg.flow.scope.len() > depth {
            self.end_block(depth)?;
        }
        Ok(())
    }

    /// End every local declared after the first `depth`. What their drops
    /// give belongs to the enclosing scope (`values.drop.order`).
    fn end_block(&mut self, depth: usize) -> R<()> {
        self.end_block_but(depth, &[])
    }

    /// [`Self::end_block`], but for the locals in `kept`.
    fn end_block_but(&mut self, depth: usize, kept: &[String]) -> R<()> {
        for x in self.ends_from(depth) {
            if !kept.contains(&x) {
                self.end(&x)?;
            }
        }
        Ok(())
    }

    /// The locals declared after the first `depth` that hold what a drop
    /// gave.
    fn given_after(&self, depth: usize) -> Vec<String> {
        (self.seg.flow.scope.iter().skip(depth))
            .filter(|&x| self.given_by_drop.contains_key(x))
            .cloned()
            .collect()
    }

    /// End the temporaries declared after the first `depth`.
    fn end_temps(&mut self, depth: usize) -> R<()> {
        let xs: Vec<String> = self.seg.flow.scope[depth..]
            .iter()
            .filter(|&x| {
                is_temp(x)
                    && !self.any_opens.contains_key(x)
                    && !self.alias_temps.contains(x)
                    && !self.given_by_drop.contains_key(x)
            })
            .cloned()
            .collect();
        if xs.is_empty() {
            return Ok(());
        }
        // a name bound by this statement may hold a part of such a value
        let holds = self.alias_holds.iter().map(|(_, h)| h).chain(&self.holds);
        let named = self.reached_through(holds.cloned());
        if xs.iter().any(|x| named.contains(x)) {
            return Err(unnamed_value(self.at, self.tys.d.file));
        }
        for x in xs.iter().rev() {
            self.end(x)?;
        }
        Ok(())
    }

    /// Run `f` on a path of its own that starts from the current flow and
    /// whose code ends by `exit` where it does not end itself. Gives the
    /// path's statement and the flow it arrives with.
    fn arm(
        &mut self,
        depth: usize,
        exit: Exit,
        f: impl FnOnce(&mut Self) -> R<()>,
    ) -> R<(Arm, Option<Flow>)> {
        let (arrives, child) = self.on_path(self.seg.flow.clone(), |fx| {
            f(fx)?;
            fx.leave_arm(depth, exit)
        })?;
        Ok((child.arm(), arrives))
    }

    /// End the current path by `exit`, where it has not ended itself, as an
    /// arm that began with `depth` locals. Gives the flow it arrives with.
    fn leave_arm(&mut self, depth: usize, exit: Exit) -> R<Option<Flow>> {
        if self.ended() {
            return Ok(None);
        }
        if let Exit::Jump(j) = &exit {
            self.drop_doomed(j)?;
        }
        self.end_to(depth)?;
        if let Exit::Jump(j) = &exit
            && self.return_result(j)?
        {
            return Ok(None);
        }
        let flow = self.seg.flow.clone();
        let s = match exit {
            Exit::Jump(j) => self.jump(j),
            Exit::Continue(i) => c::Stmt::Continue {
                l: self.loops[i].l.clone(),
                args: self.loop_args(i)?,
            },
        };
        self.end_with(s, vec![]);
        Ok(Some(flow))
    }

    /// Run `f` on a path of its own that starts from `flow`, and give the
    /// path. The facts it establishes and the kept bindings it declares are
    /// its own, and a kept binding it assigns is past its end the proof it
    /// was before (`logic.kept`).
    fn on_path<T>(&mut self, flow: Flow, f: impl FnOnce(&mut Self) -> R<T>) -> R<(T, Seg)> {
        let path = Seg {
            values: self.seg.values.clone(),
            given: self.seg.given.clone(),
            ..Seg::new(flow)
        };
        let parent = mem::replace(&mut self.seg, path);
        let parameters = self.opaque_parameters.clone();
        let kept = self.kept.clone();
        let proofs = self.kept_now();
        let facts = self.scoped_facts.len();
        let r = f(self);
        // the path may be built again, which declares its own again
        for (h, declared) in &self.kept {
            if !kept.contains_key(h) {
                self.names[h.0 as usize] = declared.name.clone();
            }
        }
        for (h, x) in proofs {
            self.names[h.0 as usize] = x;
        }
        self.kept = kept;
        self.opaque_parameters = parameters;
        self.scoped_facts.truncate(facts);
        let path = mem::replace(&mut self.seg, parent);
        Ok((r?, path))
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
        self.drop_whole(&xs)
    }

    fn drop_whole(&mut self, xs: &[String]) -> R<()> {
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
    /// the flows that arrive there. Run it again with the locals it finds
    /// doomed at `j` dropped on the paths that have them whole, and with
    /// the values saved that the kept bindings it finds stale there are
    /// about.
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
        let stale = self.stale_at(j)?;
        if doomed.is_empty() && stale.is_empty() {
            return Ok((out, arrivals));
        }
        self.fresh = fresh;
        self.edges.remove(j);
        for (l, (c, b)) in self.loops.iter_mut().zip(marks) {
            l.conts.truncate(c);
            l.breaks.truncate(b);
        }
        self.join_stale.insert(j.to_string(), stale.clone());
        // a path that proves none of them again has the proof from here,
        // whose saved values are in scope only up to the join point
        let bases = self.bases.clone();
        for h in stale.keys() {
            self.save_reads(*h)?;
        }
        // An enclosing replay resets `fresh` and can reuse this name for
        // a different join. Only this replay may apply these drops.
        self.doomed.insert(j.to_string(), doomed);
        let r = paths(self);
        self.doomed.remove(j);
        self.bases = bases;
        r
    }

    /// What a join point after here lists of the locals `xs`: each part that
    /// the paths to it, which have `written`, wrote since here, with a name
    /// for its value, which for the whole of a local `head` may give. A local
    /// that is not whole here is listed as all of it: a part keeps the rest as
    /// it is.
    fn listed<'x>(
        &mut self,
        xs: impl Iterator<Item = &'x String>,
        written: &Writes,
        head: impl Fn(&str) -> Option<String>,
    ) -> Vec<c::Listed> {
        let mut out = vec![];
        for x in xs {
            let mut paths = written.since(&self.seg.flow.written, x);
            if !paths.is_empty() && !self.seg.flow.whole.contains(x) {
                paths = vec![vec![]];
            }
            for fields in paths {
                let named = if fields.is_empty() { head(x) } else { None };
                out.push(c::Listed {
                    place: x.clone(),
                    fields,
                    var: named.unwrap_or_else(|| self.fresh("v")),
                    value: None,
                });
            }
        }
        out
    }

    /// The flow after a join of `arrivals` over the locals `base`: those
    /// whole at every arrival, and those open the same way at each
    /// (`values.open.join`); with what they wrote on the way from here of the
    /// whole ones, each place with a fresh name for its value.
    fn merge(&mut self, base: &[String], arrivals: &[Flow]) -> R<(Flow, Vec<c::Listed>)> {
        let flow = self.agree_linear(base, arrivals)?;
        // A hold an alias names is a place too: one written on some path
        // takes the join's value like a local (`core.check.join`).
        let holds = self
            .alias_holds
            .iter()
            .map(|(_, h)| h)
            .chain(&self.holds)
            .filter(|h| !base.contains(h));
        let places: Vec<String> = base
            .iter()
            .chain(holds)
            .filter(|x| flow.whole.contains(*x))
            .cloned()
            .collect();
        let listed = self.listed(places.iter(), &flow.written, |_| None);
        Ok((flow, listed))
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

    /// `using H as P { body }` (`ops.using`): each place of the head held,
    /// then each scope entered, left to right, what is inside bound to `P`, the
    /// body's value put in `dest`, and on every way out of the block the
    /// scopes exited and their holds released, right to left
    /// (`ops.using.order`).
    fn using(
        &mut self,
        periods: &[t::UsingPeriod],
        heads: &[t::UsingHead],
        pat: Option<&t::Pat>,
        body: &t::Block,
        dest: Dest,
    ) -> R<()> {
        let depth = self.seg.flow.scope.len();
        let outer = self.contract.len();
        let level = self.level + 1;
        // every place is held before the first scope is entered
        let mut places = Vec::with_capacity(heads.len());
        for head in heads {
            places.push(self.hold_scope(head, level)?);
            if self.ended() {
                return Ok(());
            }
        }
        let ends = periods.iter().map(|period| self.begin_period(period));
        let ends: std::sync::Arc<[PeriodEnd]> = ends.collect::<R<Vec<_>>>()?.into();
        let mut entered = Vec::with_capacity(heads.len());
        for (head, held) in heads.iter().zip(places) {
            let mut held = held.into_iter();
            entered.push(self.enter_head(head, &mut held, &ends)?);
        }
        let leaving = self.leaving.replace(body.node);
        let result = (|| {
            if let Some(pat) = pat {
                // what is inside: the one scope's, or a tuple of each one's
                let place = if let [one] = entered.as_slice() {
                    self.inside(&heads[0], one)?
                } else {
                    self.inside_all(heads, &entered, pat.node, pat.ty)?
                };
                self.bind_pattern(pat, place, true, pat.ty, None, None)?;
            }
            self.block(body, dest)
        })();
        self.leaving = leaving;
        // the scopes are exited, innermost first, after the body's value
        // is read
        let exited = self.release_aliases(level);
        self.alias_holds.retain(|(l, _)| *l < level);
        for (head, entered) in heads.iter().zip(&entered) {
            self.forget_scope(head, entered);
        }
        self.contract.truncate(outer);
        result?;
        exited?;
        if !self.ended() {
            // What the drops at the end gave goes on after the block, unless
            // its type names a key of the block (`values.drop.order`).
            let mut keys = vec![];
            for head in heads {
                head.keys(&mut keys);
            }
            let mut given = self.given_after(depth);
            given.retain(|x| {
                let (_, gives) = self.given_by_drop[x];
                !has_index(
                    self.tys.d,
                    gives,
                    &|k| matches!(k, t::ExprKind::Local(l) if keys.contains(l)),
                )
            });
            self.end_block_but(depth, &given)?;
        }
        Ok(())
    }

    /// Enter the scope of `head`, or each of a tuple's in turn, through the
    /// holds of their places (`gen.scope.tuple`).
    fn enter_head(
        &mut self,
        head: &t::UsingHead,
        held: &mut impl Iterator<Item = String>,
        periods: &std::sync::Arc<[PeriodEnd]>,
    ) -> R<Entered> {
        if head.parts.is_empty() {
            let x = held.next().expect("each scope's place is held");
            return Ok(Entered::One(self.enter(head, x, periods)?));
        }
        // scopes entered during one period have its key, and no tuple of keys
        let key = match head.period {
            Some(_) => None,
            None => Some(self.tuple_key(head)?),
        };
        let mut parts = Vec::with_capacity(head.parts.len());
        for part in &head.parts {
            parts.push(self.enter_head(part, &mut *held, periods)?);
        }
        if let Some((x, ty, value)) = key {
            self.push(Frame::LetE { x, ty, value });
            self.contract.push(head.key);
        }
        Ok(Entered::Tuple(parts))
    }

    /// The key of a tuple of scopes: that of its scopes' keys, by which
    /// the types in the block name them. Returns its name, type and value.
    fn tuple_key(&mut self, head: &t::UsingHead) -> R<(String, c::LogicalTy, c::Tm)> {
        let node = head.place.node;
        let mut values = Vec::with_capacity(head.parts.len());
        for part in &head.parts {
            values.push(if part.parts.is_empty() {
                let x = self.local(part.key);
                self.id(&c::TmTree::Var { x })
            } else {
                self.tuple_key(part)?.2
            });
        }
        let ty = self.locals[head.key.0 as usize].ty;
        let ty = self.logical_let_ty(node, ty)?;
        let c::LogicalTy::Snap { s } = ty else {
            return unsupported(node, "the key of this tuple of scopes");
        };
        let value = proverb_core::chapter13::terms::mk::record(self.st, s, &values);
        let x = self.local(head.key);
        self.let_values.retain(|(y, _)| *y != x);
        self.let_values.push((x.clone(), value));
        Ok((x, ty, value))
    }

    /// The place of what is inside an entered scope.
    fn inside(&mut self, head: &t::UsingHead, entered: &Entered) -> R<c::Place> {
        match entered {
            // nothing is given beside it
            Entered::One(v) if head.period.is_some() => Ok(c::Place::Loc { x: v.clone() }),
            Entered::One(v) => Ok(c::Place::Field {
                p: Box::new(c::Place::Loc { x: v.clone() }),
                f: "0".into(),
            }),
            Entered::Tuple(parts) => {
                self.inside_all(&head.parts, parts, head.place.node, head.inside)
            }
        }
    }

    /// What is inside each of several scopes, as one tuple of type `ty`.
    fn inside_all(
        &mut self,
        heads: &[t::UsingHead],
        entered: &[Entered],
        node: t::NodeId,
        ty: t::TyId,
    ) -> R<c::Place> {
        let mut elems = Vec::with_capacity(entered.len());
        for (head, one) in heads.iter().zip(entered) {
            let ty = self.body_ty(head.place.node, head.inside)?;
            let p = self.inside(head, one)?;
            elems.push(if self.copy(&ty) {
                c::Operand::Copy { p }
            } else {
                self.moved(head.place.node, &p)?;
                c::Operand::Move { p }
            });
        }
        let ty = self.body_ty(node, ty)?;
        let x = self.temp(ty);
        self.write(
            c::Place::Loc { x: x.clone() },
            c::RVal::Tuple {
                elems,
                ty: None,
                logical: vec![],
            },
        );
        Ok(c::Place::Loc { x })
    }

    /// What is held inside the scopes of `head` is gone past its block.
    fn forget_scope(&mut self, head: &t::UsingHead, entered: &Entered) {
        match entered {
            Entered::One(_) => {
                let place = self.local(head.pin);
                self.exits.retain(|_, e| e.place != place);
            }
            Entered::Tuple(parts) => {
                for (part, entered) in head.parts.iter().zip(parts) {
                    self.forget_scope(part, entered);
                }
            }
        }
    }

    /// Hold the place of one scope of a `using` head, `&` or `&mut` by its
    /// trait (`ops.using.exclusive`), or that of each scope of a tuple. The
    /// holds, which are returned, are listed at block depth `level`, to be
    /// released on each way out.
    fn hold_scope(&mut self, head: &t::UsingHead, level: usize) -> R<Vec<String>> {
        let at = mem::replace(&mut self.at, head.place.node);
        let held = self.holds.len();
        let outer = mem::replace(&mut self.in_head, true);
        let p = self.place(&head.place);
        self.in_head = outer;
        let p = p?;
        // the accessor calls the place is reached through are held as
        // long as the scope is, and let go after it
        let reached: Vec<String> = self.holds.drain(held..).collect();
        for x in reached {
            if self.tuples.contains(&x) {
                self.seg.flow.open.insert(x.clone(), Opened::new());
            } else {
                self.seg.flow.whole.insert(x.clone());
            }
            self.alias_holds.push((level, x));
        }
        let mut holds = vec![];
        self.hold_parts(head, p, level, &mut holds);
        self.at = at;
        Ok(holds)
    }

    fn hold_parts(
        &mut self,
        head: &t::UsingHead,
        p: c::Place,
        level: usize,
        holds: &mut Vec<String>,
    ) {
        if head.parts.is_empty() {
            let x = self.hold_place(p, head.exclusive);
            self.alias_holds.push((level, x.clone()));
            holds.push(x);
            return;
        }
        for (i, part) in head.parts.iter().enumerate() {
            let p = c::Place::Field {
                p: Box::new(p.clone()),
                f: i.to_string(),
            };
            self.hold_parts(part, p, level, holds);
        }
    }

    /// The function `m` of the trait that `at` meets, at the trait's own
    /// `indices`: the one the selected implementation names in Core, or the
    /// trait's member where only a bound says the type has it.
    fn scope_member(&mut self, at: &Met, m: &str, indices: Vec<c::Tm>) -> c::Target {
        let env = self.tys.env;
        let own = at
            .selected
            .as_ref()
            .and_then(|own| Some((own, env.impl_members.get(&own.path)?.get(m)?)));
        match (own, &at.evidence) {
            (Some((own, f)), c::Ev::Impl { reqs, .. }) => c::Target {
                callee: c::Callee::Fn {
                    g: if env.restated.contains(f) {
                        restate::name(f).into()
                    } else {
                        f.to_string().into()
                    },
                },
                types: own.types.clone().into(),
                indices: own.indices.iter().copied().chain(indices).collect(),
                evidence: reqs.clone(),
            },
            _ => c::Target {
                callee: c::Callee::Member {
                    r#trait: at.r#trait.clone().into(),
                    args: [at.of.clone()].into(),
                    m: m.into(),
                    indices: List::new(),
                },
                types: List::new(),
                indices: indices.into(),
                evidence: [at.evidence.clone()].into(),
            },
        }
    }

    /// What `met` says of the type `ty`, lowered as `of`, and the trait at
    /// the path `r#trait`.
    fn met(
        &mut self,
        node: t::NodeId,
        r#trait: &str,
        met: &t::ImplRef,
        ty: t::TyId,
        of: c::Ty,
    ) -> R<Met> {
        let selected = self.selected(node, Some(met), &[ty], &[])?;
        let mut evidence =
            (self.tys).evidence(self.st, node, met, std::slice::from_ref(&of), &[])?;
        self.define_evidence(std::slice::from_mut(&mut evidence));
        Ok(Met {
            r#trait: r#trait.to_owned(),
            of,
            selected,
            evidence,
        })
    }

    /// Begin a period of a `using` block (`ops.using.period.one`): the key
    /// is a logical local of the body from here on, and what is held until
    /// the end goes into a place of the block's own.
    fn begin_period(&mut self, period: &t::UsingPeriod) -> R<PeriodEnd> {
        let Some(period_trait) = &self.tys.env.period_trait else {
            return unsupported(period.node, "a `using` block with no `Period` trait");
        };
        let at = mem::replace(&mut self.at, period.node);
        let of = self.body_ty(period.node, period.ty)?;
        let met = self.met(period.node, period_trait, &period.period, period.ty, of)?;
        let begin = self.scope_member(&met, "begin", vec![]);
        let key = self.local(period.key);
        self.contract.push(period.key);
        let held = self.body_ty(period.node, period.held)?;
        // its one result is logical, and what it gives stands beside `()`
        let v = self.temp(c::Ty::tuple(vec![c::Ty::unit(), held.clone()]));
        self.write(
            c::Place::Loc { x: v.clone() },
            c::RVal::Call {
                f: begin,
                args: vec![],
                largs: vec![],
                binds: vec![key.clone()],
                apart: vec![],
            },
        );
        let place = self.local(period.pin);
        self.pin(period.node, &v, place.clone(), &held)?;
        let key = self.id(&c::TmTree::Var { x: key });
        let target = self.scope_member(&met, "end", vec![key]);
        self.at = at;
        Ok(PeriodEnd {
            target,
            place,
            held,
            node: period.node,
        })
    }

    /// Move the permission that is the second part of the local `v` into
    /// the block's own place for it (`ops.using.deed`).
    fn pin(&mut self, node: t::NodeId, v: &str, place: String, held: &c::Ty) -> R<()> {
        let given = c::Place::Field {
            p: Box::new(c::Place::Loc { x: v.to_owned() }),
            f: "1".into(),
        };
        let o = self.take_part(node, given, held)?;
        self.declare(place.clone(), held.clone());
        self.write(c::Place::Loc { x: place }, c::RVal::Use { o });
        Ok(())
    }

    /// Enter one scope of a `using` head through the hold `x` of its place
    /// (`core.check.enter`): `enter` yields what is inside and the
    /// permission held there as one tuple, and the permission goes into a
    /// place of the block's own (`ops.using.deed`). A scope entered during
    /// one of `periods` borrows that period's permission, and yields only
    /// what is inside. The scope is exited on
    /// each way out, before the hold is released. Returns the local bound
    /// to what `enter` yields.
    fn enter(
        &mut self,
        head: &t::UsingHead,
        x: String,
        periods: &std::sync::Arc<[PeriodEnd]>,
    ) -> R<String> {
        let scope_trait = self.scope_trait(head)?;
        let node = head.place.node;
        let at = mem::replace(&mut self.at, node);
        let scope = self.scope_ty(&head.place)?;
        // the key is a logical local of the body from here on
        let key = self.local(head.key);
        if head.period.is_none() {
            self.contract.push(head.key);
        }
        let met = self.met(node, scope_trait, &head.scope, head.place.ty, scope)?;
        let key_id = self.id(&c::TmTree::Var { x: key.clone() });
        let given = head.period.map(|_| key_id).into_iter().collect();
        let enter = self.scope_member(&met, "enter", given);
        let exit = self.scope_member(&met, "exit", vec![key_id]);
        let env = self.tys.env;
        let v = self.fresh("entered");
        // what entering states of what is inside (`Scope::entered`): a
        // fact of the body, after the held permission
        let gives = self.tys.gives_count(&format!("{scope_trait}::enter"));
        // a restated `enter` states the trait's proposition, as the trait
        // does, and any other its own
        let own = matches!(&enter.callee, c::Callee::Fn { g } if env.gives.contains_key(&**g));
        let before_facts = usize::from(head.period.is_none());
        let facts: Vec<_> = (before_facts..gives.immediate)
            .map(|_| self.fresh("entered"))
            .collect();
        let before = self.scope_before(head, &x)?;
        let period = head.period.map(|i| &periods[i as usize]);
        self.push(Frame::Enter {
            v: v.clone(),
            f: enter,
            x: x.clone(),
            args: (period.iter())
                .map(|period| c::Arg::Shr {
                    p: c::Place::Loc {
                        x: period.place.clone(),
                    },
                })
                .collect(),
            binds: (period.is_none().then(|| key.clone()).into_iter())
                .chain(facts.iter().cloned())
                .collect(),
        });
        let wraps = match &before {
            Some(before) => self.wraps_in_head(head, &x, before),
            None => None,
        };
        self.open_entered(head, own, &before, &v, &facts, wraps)?;
        let inside = self.body_ty(node, head.inside)?;
        self.seg.flow.scope.push(v.clone());
        let (place, held) = match period {
            Some(period) => {
                self.owned.insert(v.clone(), inside);
                self.seg.flow.whole.insert(v.clone());
                (period.place.clone(), period.held.clone())
            }
            None => {
                let held = self.body_ty(node, head.held)?;
                self.owned
                    .insert(v.clone(), c::Ty::tuple(vec![inside, held.clone()]));
                self.tuples.insert(v.clone());
                self.seg.flow.open.insert(v.clone(), Opened::new());
                self.push(Frame::Unpack {
                    p: c::Place::Loc { x: v.clone() },
                });
                let place = self.local(head.pin);
                self.pin(node, &v, place.clone(), &held)?;
                (place, held)
            }
        };
        self.exits.insert(
            x,
            ScopeExit {
                exclusive: head.exclusive,
                target: exit,
                place,
                held,
                during: head.period.is_some(),
                periods: periods.clone(),
            },
        );
        self.at = at;
        Ok(v)
    }

    /// The model a scope has as it is entered, through the hold `x`. An
    /// exclusive scope may change while it is, so it is read beforehand.
    fn scope_before(&mut self, head: &t::UsingHead, x: &str) -> R<Option<c::TmTree>> {
        let place = c::Place::Loc { x: x.to_owned() };
        let Some(at) = self.place_snapshot(&place) else {
            return Ok(None);
        };
        let node = head.place.node;
        let ty = self.scope_id(&head.place);
        let at = if head.exclusive {
            let Some(before) = self.name_before(node, ty, &at) else {
                return Ok(None);
            };
            c::TmTree::Var { x: before }
        } else {
            at
        };
        // a scope whose model does not lower states nothing to open
        Ok(self.tys.model_by_fields(node, ty, at).ok())
    }

    /// What the scope of `head`, its model `before`, wraps, where the head
    /// is an accessor call that says so. `x` is the hold it is entered
    /// through.
    fn wraps_in_head(
        &mut self,
        head: &t::UsingHead,
        x: &str,
        before: &c::TmTree,
    ) -> Option<ScopeWraps> {
        let node = head.place.node;
        let [call] = self.held_from.get(x)?.as_slice() else {
            return None;
        };
        let w = self.wrapped.get(call)?.clone();
        // a field of what the call yields is another scope
        if !matches!(head.place.kind, t::ExprKind::Call { .. }) {
            return None;
        }
        let scope = self.scope_id(&head.place);
        let shape = self.tys.snapshot_shape(node, scope).ok()?;
        let fields = self.tys.env.fields_of(&shape)?;
        let (c::TmTree::Const { name, levels }, mut args) = applied(before)? else {
            return None;
        };
        // the constructor's fields come after its type parameters
        let i = args.len().checked_sub(fields.len())?
            + fields.iter().position(|(f, _)| *f == w.field)?;
        let of = match &w.of {
            WrappedValue::Before(x) => c::tree::var(x),
            WrappedValue::Shared(p) => self.place_snapshot(p)?,
        };
        // a value whose model does not lower leaves the fact as it is
        if !self.tys.has_whole_model(node, w.ty) {
            return None;
        }
        let ty = self.tys.model_type(node, w.ty).ok()?;
        let of = self.tys.model_of(node, w.ty, of).ok()?;
        let field = mem::replace(&mut args[i], c::tree::var(WRAPPED));
        Some(ScopeWraps {
            given: c::tree::var(&w.given),
            ty,
            field,
            of,
            scope: c::tree::apps(c::TmTree::Const { name, levels }, args),
        })
    }

    /// The facts of entering a scope, as its implementation writes them:
    /// where its `enter` states the trait's predicate written out, a user of
    /// the scope sees that proposition too (`gen.trait.contract.restate`).
    /// With `own`, the block calls the implementation's `enter` as it is
    /// written, whose facts are written out already.
    fn open_entered(
        &mut self,
        head: &t::UsingHead,
        own: bool,
        before: &Option<c::TmTree>,
        v: &str,
        facts: &[String],
        wraps: Option<ScopeWraps>,
    ) -> R<()> {
        use restate::Input;
        let env = self.tys.env;
        let node = head.place.node;
        let (
            Some(before),
            t::ImplRef::Impl {
                path, args, impls, ..
            },
        ) = (before, &head.scope)
        else {
            return Ok(());
        };
        // its own `enter` already states the proposition as it wrote it
        if own && wraps.is_none() {
            return Ok(());
        }
        let scope = self.scope_id(&head.place);
        if !own && !self.tys.has_whole_model(node, scope) {
            return Ok(());
        }
        let scope_trait = self.scope_trait(head)?;
        let (Some(members), Some(contracts)) = (
            env.impl_members.get(self.tys.d.path_of(*path)),
            env.contract_calls.get(scope_trait),
        ) else {
            return Ok(());
        };
        let (Some(enter), Some(calls)) = (members.get("enter"), contracts.get("enter")) else {
            return Ok(());
        };
        let open = self.tys.gives_count(enter).open;
        let logical = calls.len().saturating_sub(facts.len());
        for (i, (fact, call)) in facts.iter().zip(&calls[logical..]).enumerate() {
            let Some((declared, inputs)) = call else {
                continue;
            };
            let Some(member) = declared
                .strip_prefix(scope_trait)
                .and_then(|m| m.strip_prefix("::"))
            else {
                continue;
            };
            if open & (1 << i) == 0 || inputs.iter().any(|x| matches!(x, Input::Snapshot(_))) {
                continue;
            }
            let Some(pred) = members.get(member) else {
                continue;
            };
            let Some(def) = self.tys.definition(pred).filter(|d| !d.recursive) else {
                continue;
            };
            let callee = t::Callee {
                outputs: vec![],
                item: *path,
                types: args.clone(),
                logical: vec![],
                impls: impls.clone(),
                agree: vec![],
            };
            let mut spine = self.tys.generic_args(node, pred, &callee, None)?;
            // a member takes its implementation's indices before its own
            let implementation = self.tys.d.path_of(*path);
            let indices = (self.tys).impl_index_terms(node, implementation, &[head.place.ty])?;
            spine.extend(indices.into_iter().map(|(_, i)| i));
            for input in inputs {
                spine.push(match input {
                    Input::LogicalResult(0) => c::TmTree::Var {
                        x: self.local(head.key),
                    },
                    Input::Param(0) => before.clone(),
                    // the key it is entered for, its last logical parameter
                    Input::Logical(0) if head.period.is_some() => c::TmTree::Var {
                        x: self.local(head.key),
                    },
                    Input::Part(0) | Input::Result => {
                        // `v` names what entering yielded, though its
                        // permission is pinned from here on
                        let at = c::TmTree::Var { x: v.to_owned() };
                        let at = match head.period {
                            Some(_) => at,
                            None => c::TmTree::Field {
                                t: Arc::new(at),
                                f: "0".into(),
                            },
                        };
                        self.tys.model_by_fields(node, head.inside, at)?
                    }
                    _ => return unsupported(node, "what entering this scope states"),
                });
            }
            if spine.len() != def.parameters.len() {
                continue;
            }
            let name = c::tree::c(pred, &[]);
            let body = opening::one_layer(env, &name, &def.value, spine.clone());
            let given = c::TmTree::Var { x: fact.clone() };
            // the implementation's own `enter` states it written out
            let value = if def.opaque && !own {
                let equation = proverb_core::proof_kernel::unfold::equation_name(pred);
                let site = opening::Opening {
                    call: c::tree::apps(name.clone(), spine.iter().cloned()),
                    body: body.clone(),
                    ty: Some(c::TmTree::Sort { u: 0.into() }),
                    level: 1.into(),
                    proof: c::tree::apps(c::tree::c(&equation, &[]), spine.clone()),
                };
                site.open(&given)
            } else {
                given
            };
            // said of the value the scope wraps, where the head's accessor
            // names it: one fact of what is inside (`life.lend`)
            let (body, value) = match &wraps {
                Some(w) => {
                    let spine = spine.iter().map(|t| if t == before { &w.scope } else { t });
                    let open = opening::one_layer(env, &name, &def.value, spine.cloned().collect());
                    let marker = c::tree::var(WRAPPED);
                    match (
                        trees::abstract_term(&open, &marker, 0),
                        trees::abstract_term(&open, &marker, 1),
                    ) {
                        (Some(at), Some(motive)) => (
                            holes::instantiate(&at, &w.of),
                            trees::forward(&w.ty, &w.field, &w.of, &w.given, motive, value),
                        ),
                        _ => (body, value),
                    }
                }
                None => (body, value),
            };
            let x = self.fresh("entered");
            self.let_fact(x.clone(), &body, &value);
            self.scoped_facts.push((x, self.level));
        }
        Ok(())
    }

    /// The trait `head` is entered as, `Scope` or `ScopeMut`, or `During`
    /// or `DuringMut` where it is entered during a period.
    fn scope_trait(&self, head: &t::UsingHead) -> R<&'a str> {
        let env = self.tys.env;
        let item = match (head.period, head.exclusive) {
            (None, false) => &env.scope_trait,
            (None, true) => &env.scope_trait_mut,
            (Some(_), false) => &env.during_trait,
            (Some(_), true) => &env.during_trait_mut,
        };
        match item {
            Some(path) => Ok(path),
            None => unsupported(self.at, "a `using` block with no scope trait"),
        }
    }

    /// The type of the scope the place `e` names: `&S` and `&mut S` name
    /// an `S` (`ops.using`).
    fn scope_ty(&mut self, e: &t::Expr) -> R<c::Ty> {
        let ty = self.scope_id(e);
        self.tys.ty(self.st, e.node, ty)
    }

    fn scope_id(&self, e: &t::Expr) -> t::TyId {
        let mut ty = e.ty;
        while let t::Ty::Adt { path, args, .. } = self.tys.d.ty(ty)
            && args.len() == 1
            && matches!(
                self.tys.path(*path).as_str(),
                "std::lifetime::Ref" | "std::lifetime::RefMut"
            )
        {
            ty = args[0];
        }
        ty
    }

    /// Call the `exit` of the scope entered through the hold `x`, which
    /// takes the permission the block holds (`ops.using.deed`), or, for a
    /// scope entered during a period, the proofs `over` that its period
    /// has ended. The drops of the block's locals come first and find
    /// that permission; where its place is empty, a local's permission
    /// is taken before them (`values.drop.order`).
    fn exit_scope(
        &mut self,
        x: &str,
        exit: ScopeExit,
        returned: &[c::Ty],
        over: &[String],
        taken: Option<c::Operand>,
    ) -> R<()> {
        let place = c::Place::Loc { x: x.into() };
        let mut args = vec![if exit.exclusive {
            c::Arg::Mut { p: place }
        } else {
            c::Arg::Shr { p: place }
        }];
        if exit.during {
            let mut largs = vec![];
            for x in over {
                let t = self.id(&c::TmTree::Var { x: x.clone() });
                largs.push(c::LArg::Term { t });
            }
            self.call_for_unit(exit.target, args, largs, vec![]);
            return Ok(());
        }
        let from = match self.held_at_exit(&exit) {
            _ if taken.is_some() => taken,
            Some(from) if from != exit.place => Some(self.take_held(from, &exit)?),
            _ => None,
        };
        let dropped = self.drop_inside(&exit.place, returned);
        if from.is_none() && self.held_at_exit(&exit).is_none() {
            return Err(self.no_held(&exit.place));
        }
        dropped?;
        let held = match (from, self.held_at_exit(&exit)) {
            (Some(held), _) => held,
            (None, Some(from)) => self.take_held(from, &exit)?,
            (None, None) => return Err(self.no_held(&exit.place)),
        };
        args.push(c::Arg::Val { o: held });
        self.call_for_unit(exit.target, args, vec![], vec![]);
        Ok(())
    }

    /// End a period, which takes the permission held for it. Returns the
    /// names of the proofs that it is over.
    fn end_period(&mut self, end: &PeriodEnd, taken: Option<c::Operand>) -> R<Vec<String>> {
        let Some(period_trait) = &self.tys.env.period_trait else {
            return unsupported(end.node, "a `using` block with no `Period` trait");
        };
        let held = match (taken, self.held_at_exit_for(&end.place, &end.held)) {
            (Some(held), _) => held,
            (None, Some(from)) => self.take_part(self.at, c::Place::Loc { x: from }, &end.held)?,
            (None, None) => return Err(self.no_held(&end.place)),
        };
        let gives = self.tys.gives_count(&format!("{period_trait}::end"));
        let over: Vec<String> = (0..gives.immediate).map(|_| self.fresh("over")).collect();
        self.call_for_unit(
            end.target.clone(),
            vec![c::Arg::Val { o: held }],
            vec![],
            over.clone(),
        );
        Ok(over)
    }

    /// Call `f`, whose value is `()`.
    fn call_for_unit(
        &mut self,
        f: c::Target,
        args: Vec<c::Arg>,
        largs: Vec<c::LArg>,
        binds: Vec<String>,
    ) {
        let result = self.temp(c::Ty::unit());
        self.write(
            c::Place::Loc { x: result },
            c::RVal::Call {
                f,
                args,
                largs,
                binds,
                apart: vec![],
            },
        );
    }

    fn take_held(&mut self, from: String, exit: &ScopeExit) -> R<c::Operand> {
        self.take_part(self.at, c::Place::Loc { x: from }, &exit.held)
    }

    /// Drop the locals declared after `place` whose drop does something, but
    /// for those of one of the types `returned`.
    fn drop_inside(&mut self, place: &str, returned: &[c::Ty]) -> R<()> {
        let Some(at) = self.seg.flow.scope.iter().position(|y| y == place) else {
            return Ok(());
        };
        for y in self.ends_from(at + 1) {
            let Some(ty) = self.owned.get(&y).cloned() else {
                continue;
            };
            if !self.plain(&ty)
                && !self.exits.values().any(|e| e.place == y)
                && !returned.iter().any(|r| self.holds_type(&y, r))
            {
                self.drop_local(&y)?;
            }
        }
        Ok(())
    }

    /// The types of the values that the function's `gives` returns.
    fn returned_types(&mut self) -> R<Vec<c::Ty>> {
        let given: Vec<t::TyId> = (self.gives.iter().map(|g| g.ty))
            .filter(|&ty| self.tys.value_entry(ty))
            .collect();
        given
            .into_iter()
            .map(|ty| self.body_ty(self.at, ty))
            .collect()
    }

    /// The local whose permission an exit takes: the block's own place, or
    /// where a call used up what was there, the latest local of the block
    /// that holds one of its type. Never one from outside the block, and
    /// never the place of another scope. `None` where there is none.
    fn held_at_exit(&mut self, exit: &ScopeExit) -> Option<String> {
        self.held_at_exit_for(&exit.place, &exit.held)
    }

    /// The local holding the permission of type `held` for the place
    /// `place`, as [`held_at_exit`](Self::held_at_exit) but by place and
    /// type, for a period's end.
    fn held_at_exit_for(&mut self, place: &str, held: &c::Ty) -> Option<String> {
        if self.seg.flow.whole.contains(place) {
            return Some(place.to_owned());
        }
        let scope = &self.seg.flow.scope;
        let inside = scope.iter().position(|y| y == place);
        let locals: Vec<String> = inside.map_or(vec![], |i| scope[i + 1..].to_vec());
        locals.into_iter().rev().find(|y| {
            self.seg.flow.whole.contains(y)
                && !self.exits.values().any(|e| e.place == *y)
                && self.holds_type(y, held)
        })
    }

    /// Whether the owned local `x` is of the type `ty`.
    fn holds_type(&mut self, x: &str, ty: &c::Ty) -> bool {
        let Some(own) = self.owned.get(x).cloned() else {
            return false;
        };
        own == *ty || self.normal_type(&own) == self.normal_type(ty)
    }

    /// The empty place of the innermost scope entered here whose permission
    /// has the type `ty`: what a call gives without a name goes there
    /// (`ops.using.deed`).
    fn emptied_place(&mut self, ty: &c::Ty) -> Option<String> {
        let places: Vec<(String, c::Ty)> = self
            .alias_holds
            .iter()
            .rev()
            .filter_map(|(_, h)| self.exits.get(h))
            .map(|e| (e.place.clone(), e.held.clone()))
            .collect();
        places.into_iter().find_map(|(place, held)| {
            let empty =
                self.seg.flow.scope.contains(&place) && !self.seg.flow.whole.contains(&place);
            let ty = self.normal_type(ty);
            (empty && self.normal_type(&held) == ty).then_some(place)
        })
    }

    fn no_held(&self, place: &str) -> Unsupported {
        Unsupported {
            node: self.leaving.unwrap_or(self.at),
            construct: "an exit with no permission".into(),
            internal: false,
            file: None,
            diagnostic: Some(SourceError {
                file: self.tys.d.file,
                code: crate::codes::NO_PERMISSION_AT_EXIT.0,
                message: SourceMessage::NoHeldAtExit(self.used_up.get(place).copied()),
                help:
                    "Give the permission back before the block is left here, or do not use it up."
                        .into(),
            }),
        }
    }

    /// Release, innermost first, every accessor call an alias names that
    /// was bound at block depth `level` or deeper, at an exit from those
    /// blocks. The holds stay listed: each block forgets its own at its end.
    fn leave_scope(&mut self, level: usize) -> R<()> {
        self.release_aliases(level)
    }

    fn release_aliases(&mut self, level: usize) -> R<()> {
        self.release_holds(|l, _| l >= level, &[])
    }

    /// Release, innermost first, the holds aliases name that `ends` picks
    /// by their block depth and name. What is still in a scope's block is
    /// dropped before the scope is exited, but for a value of one of the
    /// types `returned`, which the function may give.
    fn release_holds(&mut self, ends: impl Fn(usize, &str) -> bool, returned: &[c::Ty]) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        let xs: Vec<String> = self
            .alias_holds
            .iter()
            .filter(|(l, h)| ends(*l, h))
            .map(|(_, h)| h.clone())
            .collect();
        // the periods ended here, by the place of what each one held, and
        // the proofs that they are over
        let mut ended: BTreeMap<String, Vec<String>> = BTreeMap::new();
        // permissions taken from a named local before the drops, by place
        let mut taken: BTreeMap<String, c::Operand> = BTreeMap::new();
        for x in xs.iter().rev() {
            if let Some(exit) = self.exits.get(x).cloned() {
                // What the block declares is dropped before its periods end.
                // Only where a place is empty is a local's permission taken,
                // and before the drops (`values.drop.order`).
                if exit.periods.iter().any(|p| !ended.contains_key(&p.place)) {
                    let mut ends: Vec<(String, c::Ty)> = (exit.periods.iter())
                        .map(|p| (p.place.clone(), p.held.clone()))
                        .collect();
                    // the head's other scopes, which end after the periods
                    ends.extend(
                        // newest first, the order in which they end
                        (xs.iter().rev().filter_map(|y| self.exits.get(y)))
                            .filter(|e| {
                                !e.during && std::sync::Arc::ptr_eq(&e.periods, &exit.periods)
                            })
                            .map(|e| (e.place.clone(), e.held.clone())),
                    );
                    for (place, held) in ends {
                        if let Some(from) = self.held_at_exit_for(&place, &held)
                            && from != place
                        {
                            let held = self.take_part(self.at, c::Place::Loc { x: from }, &held)?;
                            taken.insert(place, held);
                        }
                    }
                    self.drop_inside(&exit.place, returned)?;
                }
                for period in exit.periods.iter() {
                    if !ended.contains_key(&period.place) {
                        let held = taken.remove(&period.place);
                        let over = self.end_period(period, held)?;
                        ended.insert(period.place.clone(), over);
                    }
                }
                let over = ended.get(&exit.place).cloned().unwrap_or_default();
                let held = taken.remove(&exit.place);
                self.exit_scope(x, exit, returned, &over, held)?;
            }
            self.seg.flow.whole.remove(x);
            self.seg.flow.open.remove(x);
            self.release_hold(x.clone());
        }
        Ok(())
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
        };
        match s {
            // A diverging initializer produces no binding, even when
            // the annotation names a proof. Its runtime exits still run.
            t::Stmt::Let {
                init: Some(e),
                els: None,
                ..
            } if self.tys.d.ty(e.ty) == &t::Ty::Never => {
                self.expr_into(e, Dest::Discard)?;
            }
            // the call's logical results first, then its checked part
            t::Stmt::Let {
                pat,
                init: Some(e),
                els: None,
                name: None,
            } if self.tys.call_results(e) > 0 && matches!(pat.kind, t::PatKind::Tuple(_)) => {
                self.bind_results(pat, e)?;
            }
            // the whole result as one dependent tuple
            t::Stmt::Let {
                pat:
                    t::Pat {
                        kind:
                            t::PatKind::Bind {
                                local,
                                mode: t::BindMode::ByValue,
                                sub: None,
                            },
                        node,
                        ..
                    },
                init: Some(e),
                els: None,
                name: None,
            } if self.tys.call_results(e) > 0 => {
                self.bind_whole_results(*local, *node, e)?;
            }
            t::Stmt::Let {
                pat,
                init: Some(e),
                els: None,
                name: None,
            } if matches!(e.kind, t::ExprKind::Call { .. })
                && let Some(layout) = self.tys.split_tuple(pat.ty) =>
            {
                self.bind_split(layout, pat, e)?;
            }
            t::Stmt::Let {
                pat:
                    t::Pat {
                        kind:
                            t::PatKind::Bind {
                                local,
                                mode: t::BindMode::ByValue,
                                sub: None,
                            },
                        ty,
                        ..
                    },
                init: Some(e),
                els: None,
                name: None,
            } if e.role != t::Role::Proof
                && matches!(e.kind, t::ExprKind::Call { .. })
                && t::is_evidence(&self.tys.d.tys, *ty) =>
            {
                self.bind_output(*local, e)?;
            }
            // A proof projected from a runtime record is already stored
            // at its dependent type. Bind the place as in a record pattern
            // so Core checks the borrow and retains the precise proposition.
            t::Stmt::Let {
                pat:
                    t::Pat {
                        kind:
                            t::PatKind::Bind {
                                local,
                                mode: t::BindMode::ByValue,
                                sub: None,
                            },
                        ty: written,
                        ..
                    },
                init: Some(e),
                els: None,
                name: None,
            } if e.role == t::Role::Runtime
                && matches!(self.tys.d.ty(e.ty), t::Ty::Proof(_))
                && let t::Ty::Proof(prop) = self.tys.d.ty(*written)
                && let place = match &e.kind {
                    t::ExprKind::Use { place, .. } => place.as_ref(),
                    _ => e,
                }
                && matches!(
                    place.kind,
                    t::ExprKind::Field { .. } | t::ExprKind::FreshField { .. }
                ) =>
            {
                let x = self.local(*local);
                // the value the proof is read straight off, which ends once
                // the proof is bound (`values.place.fresh.rest`)
                let (held, p) = match &place.kind {
                    t::ExprKind::FreshField { value, path, .. } => {
                        let Some((held, p)) = self.fresh_place(place.node, value, path)? else {
                            return Ok(());
                        };
                        (Some(held), p)
                    }
                    _ => (None, self.place(place)?),
                };
                if matches!(self.tys.d.term(*prop).kind, t::ExprKind::Hole) {
                    self.push(Frame::Bind { x: x.clone(), p });
                } else {
                    // Check the projected proof itself against the written
                    // type, even if a different proof is already in scope.
                    let field = self.fresh("field");
                    self.push(Frame::Bind {
                        x: field.clone(),
                        p,
                    });
                    let expected = self.stated_prop(*prop)?;
                    self.let_fact(x.clone(), &expected, &c::TmTree::Var { x: field.clone() });
                    self.end_fact(&field);
                    self.declared_by_proof(*local)?;
                    self.keep(*local);
                }
                if let Some(held) = held {
                    self.end(&held)?;
                }
                if self.level > 0 {
                    self.scoped_facts.push((x, self.level));
                }
                self.contract.push(*local);
            }
            t::Stmt::Let {
                pat:
                    t::Pat {
                        kind:
                            t::PatKind::Bind {
                                local, sub: None, ..
                            },
                        ty: written,
                        ..
                    },
                init: Some(e),
                els: None,
                name: None,
            } if e.role == t::Role::Proof
                || (matches!(
                    e.kind,
                    t::ExprKind::Block(_) | t::ExprKind::If { .. } | t::ExprKind::Match { .. }
                ) && matches!(self.tys.d.ty(*written), t::Ty::Proof(_))) =>
            {
                let x = self.local(*local);
                // a proof an `if` gives, perhaps as a block's result, is
                // the one each branch gives (`logic.kept`)
                if ends_in_if(e) {
                    self.kept.insert(*local, self.declared_here(*local));
                    self.kept_assign(*local, e)?;
                    self.scoped_facts.push((self.local(*local), self.level));
                    if !self.locals[local.0 as usize].mutable {
                        self.kept.remove(local);
                    }
                } else {
                    // a `let mut` states its template for its uses
                    let restated = self.locals[local.0 as usize].mutable || *written != e.ty;
                    if restated || !self.name_held_proof(&x, e)? {
                        self.fact(x, e, Some(*written))?;
                    }
                    self.declared_by_proof(*local)?;
                    self.keep(*local);
                }
                // a logical local of the body from here on
                self.contract.push(*local);
            }
            // `let P::Arm @ (h, ..) = e;` (`logic.prop.match.let`)
            t::Stmt::Let {
                pat,
                init: Some(e),
                els: None,
                name: None,
            } if matches!(pat.kind, t::PatKind::Proof { .. }) => self.parts_apart(pat, e)?,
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
            } if self.logical_read(e).is_some() => {
                let ty = self.logical_let_ty(*node, *ty)?;
                let value = self.logical_read(e).unwrap_or(e);
                self.define(self.local(*local), ty, value)?;
                self.contract.push(*local);
                self.keep(*local);
            }
            t::Stmt::Expr(e) if e.role == t::Role::Proof && !self.is_kept_assign(e) => {
                let x = self.fresh("fact");
                self.fact(x, e, None)?;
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
                // a call's result with proof parts, bound with no stated
                // type: the local has the type the call's arguments give it
                if let Some(e) = init
                    && self.tys.has_open_part(pat.ty)
                    && self.dependent_call(e)
                    && let t::ExprKind::Call { callee, .. } = &e.kind
                {
                    let r = self.rval(e)?;
                    if !self.ended() {
                        let ty = self.dependent_result(e.node, callee, &r)?;
                        self.declare(x.clone(), ty);
                        self.write_at(pat.node, c::Place::Loc { x }, r);
                        self.end_temps(depth)?;
                    }
                    return Ok(());
                }
                if let Some(e) = init {
                    self.declare_with(&x, (pat.node, pat.ty), e, pat.node)?;
                } else {
                    let ty = self.body_ty(pat.node, pat.ty)?;
                    self.declare(x.clone(), ty);
                    if !self.locals[local.0 as usize].mutable {
                        self.seg.flow.once.insert(x, false);
                    }
                }
            }
            t::Stmt::Expr(e) => self.expr_into(e, Dest::Discard)?,
        }
        if !self.ended() {
            self.end_temps(depth)?;
        }
        Ok(())
    }

    fn block(&mut self, b: &t::Block, dest: Dest) -> R<()> {
        // A result arm proves the function's gives at its jump, before
        // the continuation. Its facts must still be available there.
        let result = matches!(&dest, Dest::Place(c::Place::Loc { x }, _)
            if self.result_temp.as_ref() == Some(x));
        self.block_with(b, result, |this, tail| {
            match tail {
                Some(e) => this.expr_into(e, dest)?,
                None => this.unit_into(dest),
            }
            Ok(())
        })
    }

    /// A block returning a proof can execute ordinary statements. Its
    /// tail is checked before the block's local facts and aliases end.
    fn block_with(
        &mut self,
        b: &t::Block,
        result: bool,
        finish: impl FnOnce(&mut Self, Option<&t::Expr>) -> R<()>,
    ) -> R<()> {
        let first_fact = self.scoped_facts.len();
        let depth = self.seg.flow.scope.len();
        self.level += 1;
        let level = self.level;
        let mut tail_first = first_fact;
        let r = (|| {
            let tail = self.statements(b, result)?;
            tail_first = self.scoped_facts.len();
            let held = self.holds.len();
            finish(self, tail.as_deref())?;
            self.released(held)
        })();
        self.level -= 1;
        r?;
        // Close the block's facts before releasing its aliases. Facts
        // about the values left by the caller become available at this
        // boundary and belong to the enclosing continuation (fn.accessor.yield).
        // So do the facts its tail established: they go where its value
        // goes (`elab.join.common`).
        let tail: Vec<_> = self
            .scoped_facts
            .split_off(tail_first.max(first_fact))
            .into_iter()
            .map(|(x, _)| (x, self.level))
            .collect();
        self.end_facts(first_fact, result);
        if self.level > 0 {
            self.scoped_facts.extend(tail);
        }
        let declared = self.seg.flow.scope.len();
        self.leave_scope(level)?;
        self.alias_holds.retain(|(l, _)| *l < level);
        if !self.ended() {
            // what the drops at an exit just gave goes on, as in `end_block`
            let given = self.given_after(declared);
            self.end_block_but(depth, &given)?;
        }
        Ok(())
    }

    /// End proof-search visibility without introducing a control-flow
    /// join. In particular, an enclosing exclusive borrow or held place
    /// can be written inside this block. These True proofs are erased and
    /// never change the kernel context in which it checks a proposed term.
    fn end_facts(&mut self, first: usize, result: bool) {
        if result || self.ended() {
            self.scoped_facts.truncate(first);
            return;
        }
        while self.scoped_facts.len() > first {
            let (x, _) = self.scoped_facts.pop().unwrap();
            self.end_fact(&x);
        }
    }

    fn end_fact(&mut self, x: &str) {
        let end = format!("{}{x}", search::END_FACT);
        self.let_fact(
            end,
            &c::tree::c("True", &[]),
            &c::tree::c("True.intro", &[]),
        );
    }

    /// A `break` leaves the blocks inside the loop: the facts they
    /// established are not known on the exit (`elab.join.common`).
    fn end_facts_from(&mut self, level: usize) {
        if self.ended() {
            return;
        }
        let ended: Vec<String> = self
            .scoped_facts
            .iter()
            .rev()
            .filter(|(_, l)| *l >= level)
            .map(|(x, _)| x.clone())
            .collect();
        for x in ended {
            self.end_fact(&x);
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
        use t::ExprKind as K;
        let outer = mem::replace(&mut self.at, e.node);
        let leaving = self.leaving;
        if let K::Return(_) | K::Break { .. } | K::Continue { .. } = e.kind {
            self.leaving = Some(e.node);
        }
        // Record the origin of the snapshot at its definition, before
        // subsequent calls and control flow introduce other logical names.
        let hidden = match &dest {
            Dest::Place(p @ c::Place::Loc { .. }, _)
                if self.source_use(e.node).is_some_and(|u| u.public.is_some()) =>
            {
                Some(p.clone())
            }
            _ => None,
        };
        let r = self
            .declare_passed_on(e.node)
            .and_then(|()| self.expr_at(e, dest));
        if r.is_ok()
            && !self.ended()
            && let Some(p) = hidden
        {
            self.record_opaque(e.node, e.ty, &p);
        }
        self.take_named(e.node);
        self.leaving = leaving;
        self.at = outer;
        r
    }

    /// A write to a subplace, a control-flow merge and a loop header can
    /// all change the snapshot without evaluating a new source expression.
    fn record_local(&mut self, x: &str) {
        if !self.opaque.is_empty()
            && self.seg.flow.whole.contains(x)
            && let Some(i) = self.names.iter().position(|name| name == x)
        {
            let local = &self.locals[i];
            let root = c::Place::Loc { x: x.to_owned() };
            self.record_opaque(local.node, local.ty, &root);
            if let Some(fields) = self.opaque_fields.get(x).cloned() {
                for (path, (node, ty)) in fields {
                    let place = path
                        .into_iter()
                        .fold(root.clone(), |p, f| c::Place::Field { p: Box::new(p), f });
                    self.record_opaque(node, ty, &place);
                }
            }
        }
    }

    fn record_listed(&mut self, listed: &[c::Listed]) {
        if !self.opaque.is_empty() {
            for x in listed.iter().map(|l| &l.place).collect::<BTreeSet<_>>() {
                self.record_local(x);
            }
        }
    }

    /// Keep the source abstraction on each newly bound witness, including
    /// parts extracted by a pattern from a compound return value.
    fn record_opaque(&mut self, node: t::NodeId, ty: t::TyId, place: &c::Place) {
        let Some((public, parameters)) = self.source_use(node).and_then(|u| u.public.clone())
        else {
            return;
        };
        // A witness can mention logical locals (in particular a lifetime
        // introduced by using). Its telescope starts at the first snapshot
        // on this path, when the witness is in scope.
        for (name, concrete) in &parameters {
            if self.opaque_parameters.contains(name) {
                continue;
            }
            let Ok(args) = self.tys.type_arg_terms(node, *concrete) else {
                return;
            };
            self.opaque_parameters.insert(name.clone());
            let binders = logic::type_var_binders(self.tys.env.pointer_width, name);
            for ((x, ty), value) in binders.into_iter().zip(args) {
                self.let_fact(x, &ty, &value);
            }
        }
        self.record_snapshot(node, ty, public, place);
        if let Ok(shape) = self.tys.snapshot_shape(node, public) {
            let mut parts = vec![];
            self.opaque_parts(node, ty, public, &mut parts);
            self.record_components(node, &shape, &parts, place);
        }
    }

    // Pair source arguments by position before looking through fields.
    // A field may itself be a compound argument, e.g. M<(S, bool)>.
    fn opaque_parts(
        &self,
        node: t::NodeId,
        ty: t::TyId,
        public: t::TyId,
        parts: &mut Vec<(c::ShapeTree, t::TyId, t::TyId)>,
    ) {
        if ty == public || parts.iter().any(|(_, _, p)| *p == public) {
            return;
        }
        if let Ok(s) = self.tys.snapshot_shape(node, public) {
            parts.push((s, ty, public));
        }
        match (self.tys.d.ty(ty), self.tys.d.ty(public)) {
            (t::Ty::Tuple(ts), t::Ty::Tuple(ps))
            | (t::Ty::Adt { args: ts, .. }, t::Ty::Adt { args: ps, .. }) => {
                for (&t, &p) in ts.iter().zip(ps) {
                    self.opaque_parts(node, t, p, parts);
                }
            }
            (t::Ty::Array { elem: t, .. }, t::Ty::Array { elem: p, .. }) => {
                self.opaque_parts(node, *t, *p, parts)
            }
            _ => {}
        }
    }

    // Contracts can project a component without binding it to a local.
    // Follow the public shape, never selecting fields by representation.
    fn record_components(
        &mut self,
        node: t::NodeId,
        shape: &c::ShapeTree,
        parts: &[(c::ShapeTree, t::TyId, t::TyId)],
        place: &c::Place,
    ) {
        let Some(fields) = self.tys.env.fields_of(shape) else {
            return;
        };
        for (f, field) in fields {
            if !field.any_var(&|x| x.starts_with("$some")) {
                continue;
            }
            let p = c::Place::Field {
                p: Box::new(place.clone()),
                f,
            };
            if let Some((_, ty, public)) = parts.iter().find(|(s, _, _)| *s == field) {
                self.record_snapshot(node, *ty, *public, &p);
            }
            self.record_components(node, &field, parts, &p);
        }
    }

    fn record_snapshot(&mut self, node: t::NodeId, ty: t::TyId, public: t::TyId, place: &c::Place) {
        let concrete_ty = ty;
        if let Ok(
            [
                domain,
                range,
                reader,
                layout,
                exact,
                snap_ty,
                model_ty,
                arg_ty,
            ],
        ) = self.tys.type_arg_terms(node, public)
            && let Some(t) = self.place_snapshot(place)
            && let Ok(snap) = self.tys.snapshot_type(node, ty)
            && let Ok(model) = self.tys.model_type(node, ty)
            && let Ok(image) = self.tys.model_of(node, ty, t.clone())
        {
            let value = self.id(&t);
            let snapshot = self.id(&snap);
            let x = self.fresh("opaque");
            self.push(Frame::LetE {
                x: x.clone(),
                ty: search::entry(self.st, snapshot),
                value,
            });
            let image = self.id(&image);
            let model = self.id(&model);
            self.push(Frame::LetE {
                x: format!("{x}.model"),
                ty: search::entry(self.st, model),
                value: image,
            });
            let domain = self.id(&domain);
            let range = self.id(&range);
            let reader = self.id(&reader);
            let ty = c::terms::mk::pi(self.st, domain, range);
            self.let_known(format!("{x}.public"), ty, reader);
            if !matches!(self.tys.d.ty(public), t::Ty::Param(_)) {
                let binders = logic::type_var_binders(self.tys.env.pointer_width, &x);
                for ((name, ty), arg) in binders
                    .into_iter()
                    .skip(3)
                    .zip([layout, exact, snap_ty, model_ty, arg_ty])
                {
                    self.let_fact(name, &ty, &arg);
                }
            }
            if let t::Ty::Array { elem, .. } = self.tys.d.ty(public)
                && let t::Ty::Array { elem: actual, .. } = self.tys.d.ty(concrete_ty)
                && let Ok([domain, range, reader, ..]) = self.tys.type_arg_terms(node, *elem)
                && let Ok(snap) = self.tys.snapshot_type(node, *actual)
                && let Ok(model) = self.tys.model_type(node, *actual)
                && let Ok(body) = self.tys.model_of(node, *actual, c::TmTree::Bound { i: 0 })
            {
                let direct = c::TmTree::Lam {
                    domain: Arc::new(snap.clone()),
                    body: Arc::new(body),
                };
                let ty = c::TmTree::Pi {
                    domain: Arc::new(snap),
                    body: Arc::new(model),
                };
                self.let_fact(format!("{x}.direct"), &ty, &direct);
                let domain = self.id(&domain);
                let range = self.id(&range);
                let reader = self.id(&reader);
                let ty = c::terms::mk::pi(self.st, domain, range);
                self.let_known(format!("{x}.element"), ty, reader);
            }
        }
    }

    /// What the form at `form` hands on.
    fn passed_by(&self, form: t::NodeId) -> impl Iterator<Item = &'a t::PassedOn> + use<'a> {
        let first = self.passed_on.partition_point(|p| p.form < form);
        self.passed_on[first..]
            .iter()
            .take_while(move |p| p.form == form)
    }

    fn is_proof_local(&self, x: t::LocalId) -> bool {
        let ty = self.locals[x.0 as usize].ty;
        matches!(self.tys.d.ty(ty), t::Ty::Proof(_))
    }

    /// Name the proof `x` where it stands, for the end of the form with
    /// branches that this path takes it to.
    fn give_proof(&mut self, x: t::LocalId) {
        if let Some(&to) = self.passed_to.get(&x) {
            self.seg.given.insert(to, self.local(x));
        }
    }

    /// The proofs that a `let` names of the form at `form` are facts after it.
    fn take_named(&mut self, form: t::NodeId) {
        self.naming.remove(&form);
        if self.ended() {
            return;
        }
        for p in self.passed_by(form) {
            if self.is_proof_local(p.local) {
                if self.level > 0 {
                    self.scoped_facts.push((self.local(p.local), self.level));
                }
                self.contract.push(p.local);
                self.give_proof(p.local);
            }
        }
    }

    /// The join point `j` ends the form at hand, whose value goes to `dest`:
    /// it takes the proofs that a `let` names of the form.
    fn join_named(&mut self, j: &str, dest: &Dest) {
        if let Some(proofs) = self.naming.remove(&self.at) {
            let value = match dest {
                Dest::Place(c::Place::Loc { x }, _) => Some(x.clone()),
                _ => None,
            };
            self.named_at.insert(j.to_string(), (proofs, value));
        }
    }

    /// Declare, where the form at `form` stands, the locals of what it hands
    /// on: the last call of each path writes them (`fn.contract.tail`). A
    /// proof is named at the form's end instead.
    fn declare_passed_on(&mut self, form: t::NodeId) -> R<()> {
        for p in self.passed_by(form) {
            if self.is_proof_local(p.local) {
                self.naming.entry(form).or_default().push(p.local);
                continue;
            }
            let ty = self.locals[p.local.0 as usize].ty;
            let ty = self.body_ty(form, ty)?;
            self.declare(self.local(p.local), ty);
        }
        Ok(())
    }

    fn expr_at(&mut self, e: &t::Expr, dest: Dest) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        use t::ExprKind as K;
        if let Dest::Proof(h) = dest
            && !matches!(e.kind, K::Return(_) | K::Break { .. } | K::Continue { .. })
        {
            return self.kept_assign(h, e);
        }
        // `h = e` for a kept binding `h` (`logic.kept`)
        if let K::Assign { place, value } = &e.kind
            && let K::Local(h) = place.kind
            && self.kept.contains_key(&h)
        {
            self.kept_assign(h, value)?;
            self.unit_into(dest);
            return Ok(());
        }
        // a proof whose value is dropped, such as `prove(P)` ending a block
        // in statement position: checked where it stands (`logic.prove`),
        // and, like the value, gone after it (`elab.join.common`)
        if e.role == t::Role::Proof && matches!(dest, Dest::Discard) {
            let x = self.fresh("fact");
            self.fact_value(x.clone(), e, None)?;
            if !self.ended() {
                self.end_fact(&x);
            }
            return Ok(());
        }
        // a checked result: a proof alone is any proof expression
        if matches!(dest, Dest::SplitReturn)
            && let Some(layout) = self.split_result
            && (matches!(e.kind, K::Tuple(_))
                || matches!(e.kind, K::Call { .. })
                || (layout.tuple.is_none()
                    && (e.role == t::Role::Proof || t::is_evidence(&self.tys.d.tys, e.ty))))
        {
            return self.return_split(layout, e);
        }
        if e.role != t::Role::Runtime {
            return unsupported(e.node, "a logical expression");
        }
        // `v # (p)` returning `v`: the entries go to the return
        if let K::Giving { value, entries } = &e.kind {
            self.giving = Some(entries.clone());
            return self.expr_into(value, dest);
        }
        // a call whose first results are logical, written to a place: the
        // tuple of them and its run-time result (`types.tuple.dependent`)
        if let Dest::Place(p, at) = &dest
            && self.tys.call_results(e) > 0
        {
            if let Some((value, _)) = self.whole_results(e.node, e)? {
                self.write_at(*at, p.clone(), value);
            }
            return Ok(());
        }
        let branches = matches!(
            e.kind,
            K::Block(_) | K::If { .. } | K::IfLet { .. } | K::Match { .. } | K::Return(_)
        );
        if matches!(dest, Dest::Results) && !branches {
            // what does not return, `unreachable(_)`, ends the path
            if self.tys.d.ty(e.ty) == &t::Ty::Never {
                return self.expr_into(e, Dest::Discard);
            }
            return self.return_results(e);
        }
        // the place an accessor yields, where it is not chosen by a branch
        if matches!(dest, Dest::Yield) && !branches {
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
                let ps = self.places(parts, false)?;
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
            K::Using {
                periods,
                heads,
                pat,
                body,
            } => self.using(periods, heads, pat.as_ref(), body, dest),
            K::Block(b) => self.block(b, dest),
            K::If {
                cond,
                then,
                els,
                name,
            } => self.if_(cond, then, els.as_deref(), *name, dest),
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
            // a try block: a loop its body leaves once, at its end or at a
            // `?` that fails (`ops.try.block`, `ops.try.control`)
            K::TryBlock { label, body } => {
                let label = Some(label.clone());
                self.loop_carrying(&label, dest, &[], Passes::Once, |fx, i| {
                    let into = fx.loops[i].dest.clone();
                    fx.block(body, into)?;
                    if fx.ended() {
                        return Ok(());
                    }
                    // the block's value as written, inside its `from_output`
                    let end = match body.tail.as_ref().map(|e| &e.kind) {
                        Some(K::Call { args, .. }) => args.first().map(|a| a.node),
                        _ => None,
                    };
                    let end = end.unwrap_or(body.node);
                    let outer = mem::replace(&mut fx.at, end);
                    let left = fx.exit_loop(i, &[], body.node);
                    fx.at = outer;
                    left
                })
            }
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
                    // A bare break yields unit. A loop used as a tail
                    // expression still has a destination to initialize.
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
            K::Return(Some(v)) if self.split_result.is_some() => {
                self.expr_into(v, Dest::SplitReturn)
            }
            K::Return(Some(v)) if self.leading_results > 0 => self.expr_into(v, Dest::Results),
            K::Return(Some(v)) if self.accessor => self.expr_into(v, Dest::Yield),
            K::Return(v) => {
                let o = match v {
                    // a form with arms proves the `gives` in each arm, as
                    // the body's tail does
                    Some(v) if self.result_gives.is_some() && arms(v) => self.result_operand(v)?,
                    Some(v) => self.operand(v)?,
                    None => c::Operand::Const { c: c::Const::Unit },
                };
                if !self.ended() {
                    let ty = match v {
                        Some(v) => Some(self.ty(v)?),
                        None => None,
                    };
                    self.ret(o, ty, None)?;
                }
                Ok(())
            }
            // `abort` is std's function, an ordinary call (`ops.abort`)
            K::Abort => unsupported(e.node, "`abort` without std's function"),
            // A call of the language item "unreachable" is Core's
            // `absurd p`: its proof of `False` ends the path
            // (`core.check.absurd`, `logic.unreachable`).
            K::Call { callee, args, .. }
                if self
                    .tys
                    .env
                    .unreachable_fns
                    .contains(self.tys.path(callee.item).as_str()) =>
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
            K::CompoundAssign {
                place,
                op,
                rhs,
                proof,
            } => {
                let ty = self.ty(place)?;
                let inputs = [ty.clone(), self.ty(rhs)?];
                let Some(prim) = prim_sig(self.st, *op, &inputs, &ty) else {
                    return unsupported(e.node, "this compound operation on these operands");
                };
                // `ops.deref`: the right side, then the place
                let rhs = self.operand_before(rhs, true)?;
                if self.ended() {
                    return Ok(());
                }
                let depth = self.holds.len();
                let p = self.place(place)?;
                if self.ended() {
                    return Ok(());
                }
                if let c::Place::Loc { x } = &p
                    && self.seg.flow.once.contains_key(x)
                {
                    return Err(immutable_assignment(place.node, self.tys.d.file));
                }
                let (read, p) = self.compound_places(p);
                let old = c::Place::Loc {
                    x: self.temp(ty.clone()),
                };
                self.write(
                    old.clone(),
                    c::RVal::Use {
                        o: c::Operand::Copy { p: read },
                    },
                );
                let args = vec![c::Operand::Copy { p: old }, rhs];
                let call = self.primitive(prim, args, proof.as_ref())?;
                let result = c::Place::Loc { x: self.temp(ty) };
                self.write_at(e.node, result.clone(), call);
                self.replace_operand(e, place, p, c::Operand::Copy { p: result }, Dest::Discard)?;
                while self.holds.len() > depth {
                    let h = self.holds.pop().expect("a hold above the depth");
                    self.release_hold(h);
                }
                self.unit_into(dest);
                Ok(())
            }
            K::Assign { place, value } if self.holds_accessor(place) => {
                self.assign_through_accessor(e, place, value, dest)
            }
            // `core.check.replace`: the value, then the indices of the place
            K::Assign { place, value } if !Reached::by(place)?.indices.is_empty() => {
                let later = Reached::by(place)?.indices.iter().any(|i| i.may_emit());
                let o = self.operand_before(value, later)?;
                if self.ended() {
                    return Ok(());
                }
                let p = self.place(place)?;
                if self.ended() {
                    return Ok(());
                }
                self.replace_operand(e, place, p, o, dest)
            }
            K::Assign { place, value } => {
                let p = self.place(place)?;
                let initialized = match &p {
                    c::Place::Loc { x } => {
                        if let Some(written) = self.seg.flow.once.get_mut(x) {
                            if *written {
                                return Err(immutable_assignment(place.node, self.tys.d.file));
                            }
                            *written = true;
                        }
                        self.seg.flow.whole.contains(x) || self.seg.flow.open.contains_key(x)
                    }
                    _ => return self.assign_field(e, place, p, value, dest),
                };
                if !initialized {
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
                    if let c::Place::Loc { x } = &p
                        && (self.linear_left(x, &[])
                            || (!self.owned.contains_key(x)
                                && self
                                    .source_use(place.node)
                                    .is_some_and(|u| !u.linear.is_empty())))
                    {
                        return Err(self.unconsumed_linear());
                    }
                    // A value that moved the old one out (`x = f(x)`)
                    // leaves nothing to end (`elab.overwrite`). Otherwise
                    // the new value is installed, then the old one ends
                    // (`mach.assign`); a plain one is only cleared.
                    let ty = self.ty(place)?;
                    let whole =
                        matches!(&p, c::Place::Loc { x } if self.seg.flow.whole.contains(x));
                    if whole && !self.plain(&ty) {
                        return self.replace_operand(e, place, p, o, dest);
                    }
                    if whole {
                        self.push(Frame::Clear { p: p.clone() });
                    }
                    // Of a value some fields were moved out of, those still
                    // in it end after the write.
                    let mut olds = Vec::new();
                    if let c::Place::Loc { x } = &p
                        && let Some(fields) = self.seg.flow.open.remove(x)
                    {
                        self.take_open(p.clone(), &ty, &fields, &mut olds)?;
                        self.push(Frame::Clear { p: p.clone() });
                    }
                    self.write_at(e.node, p, c::RVal::Use { o });
                    for old in olds {
                        self.drop_local(&old)?;
                    }
                }
                self.unit_into(dest);
                Ok(())
            }
            // a variant whose payload has proof components the body
            // leaves to their place: built at the type of the place it is
            // written to, each such part at its payload type there
            K::Variant { variant, fields }
                if fields.iter().any(|v| self.tys.has_proof(v.ty))
                    && let Dest::Place(p @ c::Place::Loc { .. }, at) = &dest
                    && let Some(ty @ c::Ty::Named { .. }) =
                        root(p).and_then(|x| self.owned.get(x)).cloned() =>
            {
                let (p, at) = (p.clone(), *at);
                let us = self.payload_tys(&ty, variant, fields.len())?;
                let mut ops = vec![];
                for (v, u) in fields.iter().zip(us) {
                    ops.push(if self.tys.has_proof(v.ty) {
                        let x = self.temp(u.clone());
                        let q = c::Place::Loc { x: x.clone() };
                        self.expr_into(v, Dest::Place(q.clone(), v.node))?;
                        if self.ended() {
                            return Ok(());
                        }
                        if self.copy(&u) {
                            c::Operand::Copy { p: q }
                        } else {
                            self.seg.flow.whole.remove(&x);
                            c::Operand::Move { p: q }
                        }
                    } else {
                        self.operand(v)?
                    });
                }
                if !self.ended() {
                    self.write_at(
                        at,
                        p,
                        c::RVal::Variant {
                            ty,
                            v: variant.clone(),
                            fields: ops,
                            logical: vec![],
                        },
                    );
                }
                Ok(())
            }
            // a tuple with proof or logical components, built at the type
            // of the place it is written to: each component is checked with
            // the earlier ones in place of their names
            // (`types.tuple.dependent`)
            K::Tuple(es)
                if let Dest::Place(p @ c::Place::Loc { .. }, at) = &dest
                    && let Some(ty @ c::Ty::Tuple { .. }) =
                        root(p).and_then(|x| self.owned.get(x)).cloned()
                    && (es.iter().any(|v| t::is_evidence(&self.tys.d.tys, v.ty))
                        || matches!(&ty, c::Ty::Tuple { elems, .. }
                            if elems.iter().any(|u| matches!(u, c::Ty::Logical { .. })))) =>
            {
                let (p, at) = (p.clone(), *at);
                let r = self.dependent_tuple(e.node, es, ty.clone())?;
                if !self.ended() {
                    self.write_at(at, p, r);
                }
                Ok(())
            }
            _ => {
                // a value whose proof parts are left to where it stands is
                // built at the type of the place it is written to
                let placed = match &dest {
                    Dest::Place(p @ c::Place::Loc { .. }, _) if self.tys.has_proof(e.ty) => {
                        root(p).and_then(|x| self.owned.get(x)).cloned()
                    }
                    _ => None,
                };
                let outer = mem::replace(&mut self.placed, placed.map(|ty| (e.node, ty)));
                let r = self.rval(e);
                self.placed = outer;
                let r = r?;
                if self.ended() {
                    return Ok(());
                }
                // Preserve the call and its arguments. Its result is
                // never, even when the surrounding expression expects
                // another type. No control path reaches the destination.
                if self.tys.d.ty(e.ty) == &t::Ty::Never {
                    let x = self.temp(c::Ty::Never);
                    let p = c::Place::Loc { x };
                    self.write(p.clone(), r);
                    self.eliminate_never(p);
                    return Ok(());
                }
                match dest {
                    Dest::SplitReturn => {
                        return unsupported(e.node, "a computed checked result");
                    }
                    // a value is returned in parts ([`Self::return_results`])
                    Dest::Results => {
                        return unsupported(
                            e.node,
                            "a dependent result returned without its parts",
                        );
                    }
                    Dest::Proof(_) => return unsupported(e.node, "a runtime value as evidence"),
                    Dest::Yield => return unsupported(e.node, "a value where a place is yielded"),
                    Dest::Place(p, at) => self.write_at(at, p, r),
                    Dest::Discard => {
                        let effect = !matches!(
                            r,
                            c::RVal::Use {
                                o: c::Operand::Const { .. }
                            }
                        );
                        if effect {
                            let ty = self.ty(e)?;
                            let x = self.temp(ty);
                            self.write(c::Place::Loc { x }, r);
                        }
                    }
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
        self.leave_scope(self.loops[i].level + 1)?;
        self.end_to(self.loops[i].depth)?;
        self.loops[i].conts.push(self.seg.flow.clone());
        let l = self.loops[i].l.clone();
        let args = self.loop_args(i)?;
        self.end_with(c::Stmt::Continue { l, args }, vec![]);
        Ok(())
    }

    /// The exit of loop `i` where its condition is false: the `else` block
    /// gives the loop's value (`ops.loop.gives`).
    fn false_exit(&mut self, i: usize, els: Option<&t::Block>, entries: &[t::Entry]) -> R<()> {
        // the block's scope ends with the loop's, after its tail's entries
        // are made where they can name the block's proofs
        if let Some(b) = els {
            let dest = self.loops[i].dest.clone();
            self.loops[i].in_else = true;
            let tail = self.statements(b, false)?;
            match &tail {
                Some(e) => self.expr_into(e, dest)?,
                None => self.unit_into(dest),
            }
            self.loops[i].in_else = false;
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
        // the kept values first: the loop's `gives` may speak of them
        let kept = self.loops[i].kept.clone().into_iter();
        let (values, proofs): (Vec<_>, Vec<_>) = kept.partition(|h| self.holds_value(*h));
        let mut args = vec![];
        for h in values {
            args.extend(self.kept_proof(h, None, None)?);
        }
        for (k, p) in gives.into_iter().enumerate() {
            let give = self.read(|tys, s| tys.term(tys.d.term(p), s))?;
            for x in give.needs() {
                let t = self.id(&c::TmTree::Var { x });
                args.push(c::LArg::Term { t });
            }
            let (r#type, _) = self.settle(give);
            let t = match entries.get(k) {
                Some(t::Entry::Given(p)) => self.logic_term(p)?,
                Some(t::Entry::Perm { .. } | t::Entry::Passed(_)) => {
                    return unsupported(at, "a permission passed to a loop's exit");
                }
                Some(t::Entry::Hole) | None => {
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
        for h in proofs {
            let dirty = self.seg.flow.dirty.get(&h).cloned().unwrap_or_default();
            let stale = self.stale_reads(h, &dirty)?;
            if !stale.is_empty() {
                let found = self.loops[i].stale_found.entry(h).or_default();
                found.extend(stale);
            }
            let stale = self.loops[i].stale.get(&h).cloned();
            args.extend(self.kept_proof(h, None, stale.as_ref())?);
        }
        let l = self.loops[i].l.clone();
        let inside = self.loops[i].level + 1;
        let result = self.join_proofs.get(&l).cloned();
        if result.is_some() || self.returning.contains_key(&l) {
            // The function's `gives` speak of its places as they are once
            // the holds inside the block are released, and are proved from
            // the facts of the blocks being left.
            self.leave_scope(inside)?;
            args.extend(self.result_facts(result.unwrap_or_default()));
            if self.return_result(&l)? {
                return Ok(());
            }
            self.end_facts_from(inside);
        } else {
            self.end_facts_from(inside);
            self.leave_scope(inside)?;
        }
        let depth = self.loops[i].depth;
        self.end_to(depth)?;
        let exit_drops = self.loops[i].exit_drops.clone();
        if !exit_drops.is_empty() {
            self.drop_whole(&exit_drops)?;
            self.end_to(depth)?;
        }
        self.loops[i].breaks.push(self.seg.flow.clone());
        self.end_with(c::Stmt::Break { l, args }, vec![]);
        Ok(())
    }

    fn loop_of(&self, node: t::NodeId, label: &Option<String>) -> R<usize> {
        let found = self.loops.iter().rposition(|cx| match label {
            None => !cx.try_block && !cx.in_else,
            Some(_) => cx.label == *label,
        });
        match found {
            Some(i) => Ok(i),
            None => unsupported(node, "a `break` or `continue` outside a loop"),
        }
    }

    /// Remember what a jump to `j` leaves with of the kept bindings. Which
    /// of them `j` takes is known once every path to it is built, so the
    /// jump's last argument is a hole they are written in place of
    /// ([`common::pass_kept`]).
    fn leave_kept(&mut self, j: &str, args: &mut Vec<c::LArg>) {
        if self.kept.is_empty() {
            return;
        }
        let id = self.next_id;
        self.next_id += 1;
        let t = self.id(&c::TmTree::Hole { id });
        args.push(c::LArg::Term { t });
        let proofs = self.kept.keys().map(|h| (*h, self.kept_here(*h)));
        let edge = Edge {
            id,
            proofs: proofs.collect(),
            dirty: self.seg.flow.dirty.clone(),
        };
        self.edges.entry(j.to_string()).or_default().push(edge);
    }

    /// The kept bindings some jump to `j` leaves with a new proof or value.
    fn proved_again(&self, j: &str) -> Vec<t::LocalId> {
        let edges = self.edges.get(j).map_or(&[][..], Vec::as_slice);
        let new = |h: t::LocalId| {
            let before = self.local(h);
            edges.iter().any(|e| e.proofs[&h].0 != before)
        };
        self.kept.keys().copied().filter(|h| new(*h)).collect()
    }

    /// Those of them that some path to `j` leaves stale. A proof that was
    /// stale before the paths is not taken as one about earlier values:
    /// a path has to prove it again, as some other does.
    fn stale_at(&mut self, j: &str) -> R<Stale> {
        let mut stale = Stale::new();
        for h in self.proved_again(j) {
            let before = self.local(h);
            let known = self.seg.flow.dirty.get(&h).cloned().unwrap_or_default();
            let mut dirty = BTreeSet::new();
            for edge in self.edges.get(j).into_iter().flatten() {
                let written = edge.dirty.get(&h).into_iter().flatten();
                let same = edge.proofs[&h].0 == before;
                dirty.extend(written.filter(|x| !(same && known.contains(*x))).cloned());
            }
            let reads = self.stale_reads(h, &dirty)?;
            if !reads.is_empty() {
                stale.insert(h, reads);
            }
        }
        Ok(stale)
    }

    /// The parameters of the join point `j` for the kept bindings that some
    /// path to it assigns (`elab.join`), each path passing the proof or
    /// value it has, are added to `params`. They are the proofs from there on of
    /// the bindings it gives, each with what it proves there.
    fn join_kept(
        &mut self,
        j: &str,
        params: &mut Vec<(String, c::LogicalTy)>,
    ) -> R<Vec<(t::LocalId, c::TmTree)>> {
        let proved = self.proved_again(j);
        let stale = self.join_stale.remove(j).unwrap_or_default();
        for edge in self.edges.remove(j).unwrap_or_default() {
            let mut args = vec![];
            for h in &proved {
                args.extend(self.kept_proof(*h, Some(&edge), stale.get(h))?);
            }
            self.kept_args.insert(edge.id, args);
        }
        let mut kept = vec![];
        for h in proved {
            let (own, prop) = self.kept_param(h, stale.get(&h))?;
            params.extend(own);
            kept.extend(prop.map(|prop| (h, prop)));
        }
        Ok(kept)
    }

    /// Go on after the join point `j` that the flows `arrivals` of the
    /// paths `rest` reach, over the locals `scope`.
    fn join(&mut self, j: String, scope: &[String], arrivals: &[Flow], rest: Closed) -> R<()> {
        let params = self.join_proofs.remove(&j).unwrap_or_default();
        self.join_with(j, scope, arrivals, params, rest)
    }

    /// The same, its parameters `params` before those for the kept bindings.
    fn join_with(
        &mut self,
        j: String,
        scope: &[String],
        arrivals: &[Flow],
        mut params: Vec<(String, c::LogicalTy)>,
        rest: Closed,
    ) -> R<()> {
        let (flow, mut listed) = self.merge(scope, arrivals)?;
        if let Some((proofs, value)) = self.named_at.remove(&j) {
            for x in proofs {
                let id = self.next_id;
                self.next_id += 1;
                let r#type = self.id(&c::TmTree::Hole { id });
                params.push((self.local(x), c::LogicalTy::Ty { r#type }));
            }
            // what they prove of the form's value is told by its name
            for l in &mut listed {
                if l.fields.is_empty() && Some(&l.place) == value.as_ref() {
                    l.var = self.fresh(common::FORM_VALUE);
                }
            }
        }
        let kept = self.join_kept(&j, &mut params)?;
        let listed_places = if self.opaque.is_empty() {
            vec![]
        } else {
            listed.clone()
        };
        self.push(Frame::Join {
            j,
            listed,
            params,
            rest,
        });
        self.seg.flow = flow;
        self.record_listed(&listed_places);
        self.after_kept(kept)
    }

    /// The join point `j` as a path of its own: after the paths `rest`, the
    /// code `body` builds.
    fn join_path(
        &mut self,
        j: String,
        scope: &[String],
        arrivals: &[Flow],
        params: Vec<(String, c::LogicalTy)>,
        rest: Closed,
        body: impl FnOnce(&mut Self) -> R<()>,
    ) -> R<Closed> {
        self.path(|fx| {
            fx.join_with(j, scope, arrivals, params, rest)?;
            body(fx)
        })
    }

    fn if_(
        &mut self,
        cond: &t::Expr,
        then: &t::Block,
        els: Option<&t::Expr>,
        name: Option<t::LocalId>,
        dest: Dest,
    ) -> R<()> {
        if matches!(cond.kind, t::ExprKind::Matches { .. }) {
            return self.if_matches(cond, then, els, name, dest);
        }
        self.if_test(cond, then, els, name, dest)
    }

    /// Go on after a form with branches inside `live`, the one branch that
    /// finishes, where the facts of its tests still stand: it jumps to `j`,
    /// the end of the form, with the flow `arrival`.
    fn only_branch(&mut self, j: String, live: Arm, arrival: &Flow) -> R<()> {
        let alone = !self.join_proofs.contains_key(&j)
            && !self.named_at.contains_key(&j)
            && self.proved_again(&j).is_empty();
        // Nested guards introduce no branch locals. Keep them around
        // the continuation, so a surviving short-circuit path keeps
        // the facts for every operand it actually tested.
        if alone
            && matches!(&live.tail.0, c::Stmt::Jump { j: target, .. } if *target == j)
            && live
                .frames
                .iter()
                .all(|(_, frame)| matches!(frame, Frame::Guard { .. }))
        {
            self.edges.remove(&j);
            self.seg.frames.extend(live.frames);
            self.seg.flow = arrival.clone();
            return Ok(());
        }
        let scope = self.seg.flow.scope.clone();
        let arrival = std::slice::from_ref(arrival);
        self.join(j, &scope, arrival, live.close())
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
                let core_ty = self.body_ty(node, ty)?;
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
            let entry = self.tys.model_of(node, ty, now)?;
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
                step: step.clone(),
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
        let passes = carried.map_or(Passes::Plain, |c| Passes::Carrying(Box::new(c)));
        self.loop_carrying(f.label, into, f.gives, passes, |fx, i| {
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
                Some(self.tys.model_of(node, ty, at)?)
            }
            None => None,
        };
        let x = self.local(f.item);
        let item_ty = self.body_ty(f.next.node, f.next.ty)?;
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
            let after = self.tys.model_of(node, ty, now)?;
            let now = self.now(&p.it);
            let after_again = self.tys.model_of(node, ty, now)?;
            let now = self.now(&x);
            let item = self.tys.model_of(f.next.node, f.next.ty, now)?;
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
        self.loop_carrying(label, dest, gives, Passes::Plain, body)
    }

    fn loop_carrying(
        &mut self,
        label: &Option<String>,
        dest: Dest,
        gives: &[t::LoopGive],
        passes: Passes,
        body: impl Fn(&mut Self, usize) -> R<()>,
    ) -> R<()> {
        let once = matches!(passes, Passes::Once);
        let carried = match passes {
            Passes::Carrying(c) => Some(*c),
            Passes::Plain | Passes::Once => None,
        };
        let mut gives_terms = vec![];
        for g in gives {
            let t::Ty::Proof(p) = self.tys.d.ty(g.ty) else {
                return unsupported(self.at, "a loop that gives this");
            };
            gives_terms.push(*p);
        }
        let l = self.fresh("l");
        // a try block that is the function's result proves the `gives` at
        // each of its exits, as the arms of an `if` or a `match` do
        if once {
            self.result_join(&l, &dest);
        }
        let base = self.seg.flow.clone();
        let mut head = base.clone();
        let fresh = self.fresh;
        // the proofs of the kept bindings on entry: the body is run again
        // with a parameter for each kept binding it is found to assign
        let names = self.names.clone();
        let mut kept: Vec<t::LocalId> = vec![];
        let mut stale = Stale::new();
        let mut exit_drops = vec![];
        // the flows this loop's body adds to the loops around it, as its
        // `else` block may, are those of the last time it is run
        let around: Vec<(usize, usize)> = self
            .loops
            .iter()
            .map(|cx| (cx.conts.len(), cx.breaks.len()))
            .collect();
        let (stmt, mut cx, kept_params) = loop {
            for (cx, &(conts, breaks)) in self.loops.iter_mut().zip(&around) {
                cx.conts.truncate(conts);
                cx.breaks.truncate(breaks);
            }
            self.fresh = fresh;
            self.names = names.clone();
            self.loops.push(LoopCx {
                label: label.clone(),
                try_block: once,
                in_else: false,
                l: l.clone(),
                dest: dest.clone(),
                depth: base.scope.len(),
                level: self.level,
                conts: vec![],
                breaks: vec![],
                exit_drops: exit_drops.clone(),
                gives: gives_terms.clone(),
                carry: vec![],
                kept: kept.clone(),
                kept_written: BTreeSet::new(),
                stale: stale.clone(),
                stale_found: BTreeMap::new(),
            });
            let i = self.loops.len() - 1;
            // each kept binding at the head: a parameter proving its
            // template at the head's values
            let r = self.on_path(head.clone(), |fx| {
                let mut params = vec![];
                let mut proved = vec![];
                for h in &kept {
                    let (own, prop) = fx.kept_param(*h, None)?;
                    params.extend(own);
                    fx.seg.flow.dirty.remove(h);
                    proved.extend(prop.map(|prop| (*h, prop)));
                }
                if !fx.opaque.is_empty() {
                    for x in &head.scope {
                        fx.record_local(x);
                    }
                }
                fx.after_kept(proved)?;
                body(fx, i)?;
                Ok(params)
            });
            let cx = self.loops.pop().expect("the loop's context");
            let (params, child) = r?;
            let mut seen = vec![head.clone()];
            seen.extend(cx.conts.iter().cloned());
            let mut next = self.agree_linear(&base.scope, &seen)?;
            // what a pass writes is added below, once the passes are known
            next.written = base.written.clone();
            let more: Vec<t::LocalId> = cx
                .kept_written
                .iter()
                .filter(|h| !kept.contains(h))
                .copied()
                .collect();
            let mut newly_stale = false;
            for (h, xs) in &cx.stale_found {
                let known = stale.entry(*h).or_default();
                newly_stale |= !xs.is_subset(known);
                known.extend(xs.iter().cloned());
            }
            if next == head && more.is_empty() && !newly_stale {
                if exit_drops.is_empty() {
                    exit_drops = self.doomed_at(&base.scope, &cx.breaks);
                    if !exit_drops.is_empty() {
                        // Rebuild the exits now that their join's drops are known.
                        // The head still has to agree with every back edge.
                        continue;
                    }
                }
                let tail = child.tail.expect("a loop body ends");
                break (close(child.frames, tail), cx, params);
            }
            kept.extend(more);
            // a proof's template reads only what is declared before it
            kept.sort();
            head = next;
        };
        // the loop enters with each kept binding's proof before it; after
        // it, each is its exit's parameter
        self.names = names;
        let mut kept_inits = vec![];
        for h in &kept {
            kept_inits.extend(self.kept_proof(*h, None, None)?);
        }
        if cx.breaks.is_empty() {
            kept.clear();
        }
        let kept = kept.into_iter();
        let (values, proofs): (Vec<_>, Vec<_>) = kept.partition(|h| self.holds_value(*h));
        let mut exit_params = vec![];
        for h in values {
            exit_params.extend(self.kept_param(h, None)?.0);
        }
        // what the loop gives: its exit's parameters, which the code after
        // it knows, by the names a `let` binds or fresh ones
        // (`ops.loop.gives`)
        for (g, p) in gives.iter().zip(&gives_terms) {
            let give = self.read(|tys, s| tys.term(tys.d.term(*p), s))?;
            let x = match g.local {
                Some(h) => {
                    if !self.contract.contains(&h) {
                        self.contract.push(h);
                    }
                    self.local(h)
                }
                None => self.fresh("e"),
            };
            for (x, prop) in give.entry(&x) {
                let r#type = self.id(prop);
                exit_params.push((x, c::LogicalTy::Ty { r#type }));
            }
        }
        let mut proved = vec![];
        for h in proofs {
            let (own, prop) = self.kept_param(h, stale.get(&h))?;
            exit_params.extend(own);
            proved.extend(prop.map(|prop| (h, prop)));
        }
        // What the passes that come back to the head wrote, as each does the
        // carried iterator. A path that leaves the loop, for its end or for
        // that of a loop around it, may do so after such a pass.
        let mut back = Writes::default();
        for pass in &cx.conts {
            back.extend(&pass.written);
        }
        if let Some(cr) = &carried {
            let time = self.write_time();
            back.write(cr.local.clone(), vec![], time);
        }
        let leaving = self.loops.iter_mut().zip(&around);
        let leaving = leaving.flat_map(|(cx, &(conts, breaks))| {
            cx.conts[conts..].iter_mut().chain(&mut cx.breaks[breaks..])
        });
        for flow in leaving.chain(&mut cx.breaks) {
            flow.written.extend(&back);
        }
        // the carried iterator's value at the head has the name its
        // passes already use
        // As at a join, a named hold carries its updated snapshot into
        // the next pass. The hold is released by its enclosing block.
        let holds = self
            .alias_holds
            .iter()
            .map(|(_, h)| h)
            .chain(&self.holds)
            .filter(|h| !base.scope.contains(h));
        let changed: Vec<String> = base
            .scope
            .iter()
            .chain(holds)
            .filter(|x| head.whole.contains(*x))
            .cloned()
            .collect();
        let steps = |x: &str| carried.as_ref().filter(|cr| x == cr.local);
        let listed = self.listed(changed.iter(), &back, |x| Some(steps(x)?.head.clone()));
        let (flow, exit_listed) = self.merge(&base.scope, &cx.breaks)?;
        // No `break` leaves the loop, so its exit takes a proof of `False`
        // that nothing can give, and the code after it is that dead end.
        let never = cx.breaks.is_empty().then(|| self.fresh("never"));
        let result_params = self.join_proofs.remove(&l).unwrap_or_default();
        if !cx.breaks.is_empty() {
            exit_params.extend(result_params);
        }
        if let Some(z) = &never {
            let r#type = self.id(&c::tree::c("False", &[]));
            exit_params.push((z.clone(), c::LogicalTy::Ty { r#type }));
        }
        // the carried proof's proposition, at the head's value of its local
        // the origin, then `within(origin, it)` at the head's value of the
        // iterator
        let (mut params, mut inits) = match carried {
            Some(cr) => {
                if !listed.iter().any(|l| l.var == cr.head) {
                    return unsupported(cr.node, "a loop that does not step its iterator");
                }
                let m = self
                    .tys
                    .model_of(cr.node, cr.ty, c::TmTree::Var { x: cr.head })?;
                let origin = c::TmTree::Var {
                    x: cr.origin.clone(),
                };
                let stated = self
                    .tys
                    .call_result("", &c::tree::apps(cr.step, vec![origin.clone(), m.clone()]))
                    .and_then(|law| proof_the_law_takes(&law))
                    .unwrap_or_else(|| c::tree::apps(cr.within, vec![origin, m]));
                let within = self.id(&stated);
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
        let exit_places = if self.opaque.is_empty() {
            vec![]
        } else {
            exit_listed.clone()
        };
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
        self.record_listed(&exit_places);
        self.after_kept(proved)?;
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
        let depth = self.loops[i].depth;
        self.branches(cond, name, false, &mut |fx, value, _| {
            if !value {
                return fx.false_exit(i, els, else_entries);
            }
            fx.block(body, Dest::Discard)?;
            let again = fx.leave_arm(depth, Exit::Continue(i))?;
            fx.loops[i].conts.extend(again);
            Ok(())
        })
    }

    /// A value that needs no statement of its own, or a temporary that
    /// holds it.
    fn eliminate_never(&mut self, p: c::Place) {
        let h = self.fresh("case");
        self.end_with(
            c::Stmt::CasePlace {
                exclusive: false,
                p,
                h,
                arms: vec![],
            },
            vec![],
        );
    }

    fn operand(&mut self, e: &t::Expr) -> R<c::Operand> {
        self.operand_before(e, false)
    }

    /// A Core copy or move reads its place only when the enclosing
    /// instruction runs. Materialize it now if a later operand may emit
    /// statements first. Literals and values already in temporaries need
    /// no extra instruction.
    fn operand_before(&mut self, e: &t::Expr, later: bool) -> R<c::Operand> {
        use t::ExprKind as K;
        match &e.kind {
            // `v # (p)` returning `v`: the entries go to the return
            K::Giving { value, entries } => {
                self.giving = Some(entries.clone());
                self.operand_before(value, later)
            }
            K::Lit(lit) => Ok(c::Operand::Const {
                c: self.lit(e, lit)?,
            }),
            K::ConstParam(n) => Ok(c::Operand::Param { n: n.clone() }),
            // A read of never coerces by elimination, including a
            // function's tail operand. Core checks the place and empty
            // arm list. As for a diverging call, no one reads the unit.
            K::Use { place, .. } if self.tys.d.ty(place.ty) == &t::Ty::Never => {
                let p = self.place(place)?;
                self.eliminate_never(p);
                Ok(c::Operand::Const { c: c::Const::Unit })
            }
            K::Use { mode, place } if self.holds_accessor(place) => self.read_held(e, *mode, place),
            K::FreshField { mode, value, path } => self.fresh_field(e, *mode, value, path),
            K::Use { mode, place } if !later => {
                let p = self.place(place)?;
                if matches!(p, c::Place::Field { .. })
                    && root(&p).is_some_and(|x| self.seg.flow.whole.contains(x))
                {
                    self.record_opaque(e.node, e.ty, &p);
                }
                Ok(match mode {
                    t::UseMode::Copy => c::Operand::Copy { p },
                    t::UseMode::Move => {
                        // A dependent field type may read the whole owner.
                        // Capture it before moving the field unpacks that owner.
                        let ty = self.ty(e)?;
                        self.note_opaque_read(e.node, &p);
                        self.moved(e.node, &p)?;
                        // An opaque or associated type may hide Copy. Core sees
                        // the representation and forbids moving a Copy
                        // place, so read it once and consume the source.
                        if self.copy(&ty) {
                            let x = self.temp(ty);
                            let dst = c::Place::Loc { x };
                            self.write(
                                dst.clone(),
                                c::RVal::Use {
                                    o: c::Operand::Copy { p: p.clone() },
                                },
                            );
                            if let c::Place::Loc { x } = &p {
                                self.opaque_moves.insert(x.clone());
                            }
                            self.push(Frame::Clear { p });
                            c::Operand::Copy { p: dst }
                        } else {
                            c::Operand::Move { p }
                        }
                    }
                })
            }
            K::FnItem(callee) => {
                let f = self.target(e.node, callee)?;
                match f.callee {
                    c::Callee::Fn { g } => Ok(c::Operand::FnAddr {
                        g: match self.proof_pointer(e.ty) {
                            true => self.behind_pointer(e, g.to_string()),
                            false => g.to_string(),
                        },
                        types: f.types,
                        indices: f.indices,
                        evidence: f.evidence,
                    }),
                    c::Callee::Member { .. } => {
                        unsupported(e.node, "a trait member as a function value")
                    }
                }
            }
            // a call whose result has proof parts: its value, at the
            // callee's result type with the arguments for its parameters
            K::Call { .. } if self.dependent_call(e) => {
                let Some(p) = self.dependent_call_temp(e)? else {
                    return Ok(c::Operand::Const { c: c::Const::Unit });
                };
                Ok(
                    if self.copy(&self.owned[root(&p).expect("a local")].clone()) {
                        c::Operand::Copy { p }
                    } else {
                        self.seg.flow.whole.remove(root(&p).expect("a local"));
                        c::Operand::Move { p }
                    },
                )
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
                self.operand_temps.insert(x.clone(), e.ty);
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

    /// The field at `path` read straight off `value`, which no local holds
    /// (`values.place.fresh`): moved or copied out of the local `value` goes
    /// into, which then goes out of scope at once (`values.place.fresh.rest`).
    fn fresh_field(
        &mut self,
        e: &t::Expr,
        mode: t::UseMode,
        value: &t::Expr,
        path: &[String],
    ) -> R<c::Operand> {
        let outer = mem::replace(&mut self.at, e.node);
        let Some((held, p)) = self.fresh_place(e.node, value, path)? else {
            self.at = outer;
            return Ok(c::Operand::Const { c: c::Const::Unit });
        };
        let ty = self.ty(e)?;
        let consume = mode == t::UseMode::Move;
        if consume {
            self.moved(e.node, &p)?;
        }
        // Core reads the representation. The source move still consumes
        // exactly this field before the temporary's other parts end.
        let copy = !consume || self.copy(&ty);
        let o = if copy {
            c::Operand::Copy { p: p.clone() }
        } else {
            c::Operand::Move { p: p.clone() }
        };
        let x = self.temp(ty);
        let dst = c::Place::Loc { x: x.clone() };
        self.write(dst.clone(), c::RVal::Use { o });
        if copy && consume {
            self.push(Frame::Clear { p });
        }
        self.end(&held)?;
        self.at = outer;
        if copy {
            Ok(c::Operand::Copy { p: dst })
        } else {
            self.seg.flow.whole.remove(&x);
            Ok(c::Operand::Move { p: dst })
        }
    }

    /// The proof at `path` read straight off `value` as the fact `x`
    /// (`values.place.fresh`).
    fn fresh_proof(
        &mut self,
        x: String,
        node: t::NodeId,
        value: &t::Expr,
        path: &[String],
    ) -> R<()> {
        if let Some((held, p)) = self.fresh_place(node, value, path)? {
            self.push(Frame::Bind { x, p });
            self.end(&held)?;
        }
        Ok(())
    }

    /// `value` in a local of its own, which the caller ends once it has read
    /// the field at `path`, and the place of that field: none if `value`
    /// does not return.
    fn fresh_place(
        &mut self,
        node: t::NodeId,
        value: &t::Expr,
        path: &[String],
    ) -> R<Option<(String, c::Place)>> {
        let whole = self.ty(value)?;
        self.names_no_sibling(node, whole, path)?;
        let held = self.place(value)?;
        if self.ended() {
            return Ok(None);
        }
        let x = root(&held).expect("a value is in a local").to_string();
        let p = path.iter().fold(held, |p, f| c::Place::Field {
            p: Box::new(p),
            f: f.clone(),
        });
        Ok(Some((x, p)))
    }

    /// The field at `path` of a value of type `ty` has a type of its own
    /// (`values.place.fresh.known`): one whose type names a field beside it
    /// would be about a part of a value that has no name.
    fn names_no_sibling(&mut self, node: t::NodeId, mut ty: c::Ty, path: &[String]) -> R<()> {
        // a field beside the path, by a name no source can write
        let beside = |f: &str| format!("beside.{f}");
        let mut met: Vec<String> = vec![];
        for f in path {
            let (declared, args, indices) = match &ty {
                c::Ty::Tuple { elems, .. } => {
                    let of = |st: &mut Store, i| c::Ty::tuple_element(st, elems, i);
                    let fields = (0..elems.len())
                        .map(|i| (i.to_string(), of(self.st, i)))
                        .collect::<Vec<_>>();
                    (fields, vec![], vec![])
                }
                c::Ty::Named {
                    name,
                    args,
                    indices,
                    // only which names the type mentions matters here
                    evidence: _,
                } => {
                    let Some(d) = declared(&self.tys.env.adts.0, name) else {
                        return unsupported(node, "a field of a value of this type");
                    };
                    let args = d
                        .type_params
                        .iter()
                        .map(|q| q.name)
                        .zip(args.iter().cloned());
                    let names = d.indices.iter().map(|(x, _)| x.clone());
                    let at = names.zip(indices.iter().cloned());
                    (d.fields.clone(), args.collect(), at.collect())
                }
                _ => return unsupported(node, "a field of a value of this type"),
            };
            let mut at: Vec<(String, c::Tm)> = indices;
            let tuple = matches!(ty, c::Ty::Tuple { .. });
            for (g, _) in &declared {
                // `tuple_element` has the names a part's type is read with
                // outside its tuple, a declaration its own
                let name = if tuple {
                    c::kernel::field_name(g)
                } else {
                    g.clone()
                };
                at.push((name, self.id(&c::TmTree::Var { x: beside(g) })));
                met.push(g.clone());
            }
            let Some((_, u)) = declared.iter().find(|(g, _)| g == f) else {
                return bug(node, "a field its type does not declare");
            };
            ty = u.subst(self.st, &args, &at);
        }
        let Some(f) = met.iter().find(|f| ty.mentions(self.st, &beside(f))) else {
            return Ok(());
        };
        Err(Unsupported {
            node,
            construct: "a field whose type names a field beside it".into(),
            diagnostic: Some(SourceError {
                file: self.tys.d.file,
                code: proverb_types::codes::MISMATCH.0,
                message: SourceMessage::Plain(
                    "what this field says is about another field of a value that has no name",
                ),
                help: format!(
                    "It is about `{f}`. Bind the value with a `let` first, and read the field from that name."
                ),
            }),
            internal: false,
            file: None,
        })
    }

    /// The body's result `e`, its tail or what a `return` returns, a form
    /// with arms, into a temporary whose joins
    /// carry the `gives` (`Body::join_proofs`), so that each arm proves
    /// them with its own facts.
    fn result_operand(&mut self, e: &t::Expr) -> R<c::Operand> {
        let ty = self.ty(e)?;
        if ty == c::Ty::Never {
            return self.operand(e);
        }
        let copy = self.copy(&ty);
        let x = self.temp(ty);
        // a `return` of a form with arms inside another's arm: the outer
        // form's joins carry the `gives` at its own result
        let previous = self.result_temp.replace(x.clone());
        let p = c::Place::Loc { x: x.clone() };
        let r = self.expr_into(e, Dest::Place(p.clone(), e.node));
        self.result_temp = previous;
        r?;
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
        self.join_named(j, dest);
        let (Dest::Place(c::Place::Loc { x }, _), Some(r), Some(rg)) =
            (dest, &self.result_temp, &self.result_gives)
        else {
            return;
        };
        if x != r {
            return;
        }
        if !self.alias_holds.is_empty()
            && let Some(ty) = self.owned.get(x).cloned()
            && let Dest::Place(_, node) = dest
        {
            self.returning.insert(j.to_string(), (ty, *node));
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

    /// A fact for each parameter of [`Self::result_join`], its proof a hole
    /// the search fills here: the arguments of a jump there.
    fn result_facts(&mut self, params: Vec<(String, c::LogicalTy)>) -> Vec<c::LArg> {
        let mut named: Vec<(String, c::Tm)> = vec![];
        for (y, a) in params {
            let c::LogicalTy::Ty { r#type } = a.subst(self.st, &named) else {
                unreachable!("a `gives` a join carries is a proposition");
            };
            let prop = c::tree::tree(self.st, r#type);
            let prop = self.renumber_now(&prop, &mut BTreeMap::new());
            let id = self.next_id;
            self.next_id += 1;
            self.guarantees.insert(id);
            let x = self.fresh("q");
            self.let_fact(x.clone(), &prop, &c::TmTree::Hole { id });
            named.push((y, self.id(&c::TmTree::Var { x })));
        }
        let terms = named.into_iter().map(|(_, t)| c::LArg::Term { t });
        terms.collect()
    }

    /// Where `j` is a join of the body's result whose arms return
    /// ([`Self::result_join`]), return the result here instead of jumping.
    fn return_result(&mut self, j: &str) -> R<bool> {
        let (Some((ty, node)), Some(x)) =
            (self.returning.get(j).cloned(), self.result_temp.clone())
        else {
            return Ok(false);
        };
        // a `gives` it cannot prove is reported at the result, as at the
        // join it replaces
        let at = mem::replace(&mut self.at, node);
        let p = c::Place::Loc { x: x.clone() };
        let o = if self.copy(&ty) {
            c::Operand::Copy { p }
        } else {
            self.seg.flow.whole.remove(&x);
            c::Operand::Move { p }
        };
        // an arm's own aliases are released by now, though still listed
        // until the arm is left
        let listed = self.alias_holds.clone();
        self.alias_holds
            .retain(|(_, h)| self.seg.flow.whole.contains(h) || self.seg.flow.open.contains_key(h));
        let r = self.ret(o, Some(ty), None);
        self.alias_holds = listed;
        self.at = at;
        r?;
        Ok(true)
    }

    /// A jump to `j`, with a hole for each proof it carries.
    fn jump(&mut self, j: String) -> c::Stmt {
        let n = self.join_proofs.get(&j).map_or(0, Vec::len);
        let args: Vec<_> = (0..n)
            .map(|_| {
                let id = self.next_id;
                self.next_id += 1;
                c::LArg::Term {
                    t: c::tree::id(self.st, &c::TmTree::Hole { id }),
                }
            })
            .collect();
        self.jump_with(j, args)
    }

    /// The same, with the proofs `args` it carries.
    fn jump_with(&mut self, j: String, mut args: Vec<c::LArg>) -> c::Stmt {
        for x in self
            .named_at
            .get(&j)
            .map_or(vec![], |named| named.0.clone())
        {
            let given = self.seg.given.get(&x).cloned();
            let x = given.unwrap_or_else(|| self.local(x));
            let t = self.id(&c::TmTree::Var { x });
            args.push(c::LArg::Term { t });
        }
        self.leave_kept(&j, &mut args);
        c::Stmt::Jump { j, args }
    }

    fn operands(&mut self, es: &[t::Expr]) -> R<Vec<c::Operand>> {
        let last = es.iter().rposition(t::Expr::may_emit).unwrap_or(0);
        es.iter()
            .enumerate()
            .map(|(i, e)| self.operand_before(e, i < last))
            .collect()
    }

    fn lit(&mut self, e: &t::Expr, lit: &t::Lit) -> R<c::Const> {
        self.tys.literal(self.st, e, lit)
    }

    /// The place `e` names; a value that is not a place is put in a
    /// temporary first. The indices on the way to it are evaluated before
    /// the first step is made (`ops.deref`).
    fn place(&mut self, e: &t::Expr) -> R<c::Place> {
        self.place_before(e, false)
    }

    /// [`Self::place`], where something evaluated `later` and before the
    /// place is used may write a local that an index is read from: the index
    /// has the value from before (`ops.deref`).
    fn place_before(&mut self, e: &t::Expr, later: bool) -> R<c::Place> {
        self.before_steps(e, later)?;
        self.place_from(e)
    }

    /// Evaluate what a place with a step on the way is reached by, from left
    /// to right, before any step is made: a step holds the place it is made
    /// from, which an index may read, as in `v.*[v.len() - 1]`. The same
    /// where an index is read from a local that is written after it, as in
    /// `a[i][{ i = 1; i }]`.
    fn before_steps(&mut self, e: &t::Expr, later: bool) -> R<()> {
        let Reached {
            from: at,
            stepped,
            mut indices,
        } = Reached::by(e)?;
        indices.retain(|i| !self.ahead.indices.iter().any(|(n, _)| *n == i.node));
        let last = indices.iter().rposition(|i| may_write(i));
        let mut indices: Vec<(&t::Expr, bool)> = indices.into_iter().map(|i| (i, false)).collect();
        for (i, (index, early)) in indices.iter_mut().enumerate() {
            *early = (later || last.is_some_and(|last| i < last)) && self.may_change(index);
        }
        if indices.is_empty() || !(stepped || indices.iter().any(|(_, early)| *early)) {
            return Ok(());
        }
        let from = self.place(at)?;
        for (index, early) in indices {
            let mut o = self.operand_before(index, early)?;
            // the step holds what this would be read from
            if let c::Operand::Copy { p } = &o
                && root(p) == root(&from)
            {
                let x = self.temp(self.index_ty());
                let slot = c::Place::Loc { x };
                self.write(slot.clone(), c::RVal::Use { o });
                o = c::Operand::Copy { p: slot };
            }
            self.ahead.indices.push((index.node, o));
        }
        self.ahead.from.push((at.node, from));
        Ok(())
    }

    /// Whether `e` is read from a place that can be written after it.
    fn may_change(&self, e: &t::Expr) -> bool {
        match &e.kind {
            t::ExprKind::Use { place, .. } => match &place.kind {
                t::ExprKind::Local(x) => self.locals[x.0 as usize].mutable || self.mut_param(*x),
                _ => true,
            },
            _ => false,
        }
    }

    /// An index of a place, unless [`Self::before_steps`] evaluated it.
    fn index_operand(&mut self, e: &t::Expr) -> R<c::Operand> {
        let ahead = &mut self.ahead.indices;
        match ahead.iter().position(|(n, _)| *n == e.node) {
            Some(i) => Ok(ahead.swap_remove(i).1),
            None => self.operand(e),
        }
    }

    fn index_ty(&self) -> c::Ty {
        c::Ty::Int {
            width: self.tys.env.pointer_width,
            signed: false,
            size: true,
        }
    }

    /// The places `es` name, evaluated from left to right
    /// ([`Self::place_before`]).
    fn places(&mut self, es: &[t::Expr], later: bool) -> R<Vec<c::Place>> {
        let last = es.iter().rposition(may_write);
        es.iter()
            .enumerate()
            .map(|(i, e)| self.place_before(e, later || last.is_some_and(|last| i < last)))
            .collect()
    }

    fn place_from(&mut self, e: &t::Expr) -> R<c::Place> {
        use t::ExprKind as K;
        if let Some(i) = (self.ahead.from.iter()).position(|(n, _)| *n == e.node) {
            return Ok(self.ahead.from.swap_remove(i).1);
        }
        match &e.kind {
            K::Call {
                callee,
                args,
                needs,
            } if self
                .tys
                .env
                .accessors
                .contains(self.tys.path(callee.item).as_str()) =>
            {
                self.hold_call(e, callee, args, needs)
            }
            // A logical binding has no runtime storage. Even when the
            // snapshot and runtime types coincide (e.g. bool), a read of
            // this binding is a term and cannot produce a Core place.
            K::Local(l) if self.contract.contains(l) => {
                unsupported(e.node, "using a logical binding as a runtime place")
            }
            K::Local(l) => Ok(match self.aliases.get(l).cloned() {
                // each use of an alias of an element proves its bound anew
                Some(p) => {
                    if let Some(covering) = self.covering(&p) {
                        self.covering_length(&covering);
                    }
                    self.fresh_bounds(p)
                }
                None => {
                    let x = self.local(*l);
                    if self.opaque_moves.contains(&x)
                        && !self.seg.flow.whole.contains(&x)
                        && !self.seg.flow.open.contains_key(&x)
                    {
                        self.moved_reads.push(e.node);
                    }
                    c::Place::Loc { x }
                }
            }),
            // A text literal is an unsized constant place (text.lit.str).
            // Scope it to its owner, independently of worker or visit order.
            K::Lit(t::Lit::Str(value)) => {
                let owner = self.tys.path(self.tys.d.path);
                let x = format!("{owner}::$str${}", blake3::hash(value.as_bytes()));
                self.strings
                    .entry(x.clone())
                    .or_insert_with(|| value.clone());
                Ok(c::Place::Stat { x })
            }
            K::Static(p) => Ok(c::Place::Stat {
                x: self.tys.path(*p).to_string(),
            }),
            K::Field { base, field } => Ok(c::Place::Field {
                p: Box::new(self.place_from(base)?),
                f: field.clone(),
            }),
            K::Deref(call) => self.place_from(call),
            // A selected transparent accessor and its underlying projection
            // both require the same checked physical bound (core.check.element).
            K::Index {
                base,
                index,
                via,
                proof,
            } => {
                if let Some(member) = via
                    && !self.tys.env.projects_element(self.tys.d, member)
                {
                    return unsupported(
                        e.node,
                        "an index accessor without an exact element projection",
                    );
                }
                if !matches!(
                    self.tys.d.ty(base.ty),
                    t::Ty::Array { .. } | t::Ty::Slice(_)
                ) {
                    return unsupported(e.node, "an index into this type");
                }
                let p = self.place_from(base)?;
                let index = self.index_operand(index)?;
                let proof = self.bounds_slot(e.node, proof.as_ref())?;
                Ok(c::Place::Elem {
                    p: Box::new(p),
                    index: Box::new(index),
                    proof,
                })
            }

            // Core always takes a half-open range with both endpoints.
            K::IndexRange {
                base,
                start,
                end,
                proof,
            } => {
                // `s[..]` of a slice is `s`
                if start.is_none()
                    && end.is_none()
                    && proof.is_none()
                    && matches!(self.tys.d.ty(base.ty), t::Ty::Slice(_))
                {
                    return self.place_from(base);
                }
                let width = self.tys.env.pointer_width;
                let p = self.place_from(base)?;
                let lo = match start {
                    Some(start) => self.index_operand(start)?,
                    None => self.index_constant(0),
                };
                let hi = match (end, self.tys.d.ty(base.ty)) {
                    (Some(end), _) => self.index_operand(end)?,
                    (
                        None,
                        t::Ty::Array {
                            len: t::LenKey::Lit(n),
                            ..
                        },
                    ) => self.index_constant(*n),
                    (
                        None,
                        t::Ty::Array {
                            len: t::LenKey::Param(n),
                            ..
                        },
                    ) => c::Operand::Param { n: n.clone() },
                    (None, t::Ty::Slice(_)) => {
                        let x = self.temp(self.index_ty());
                        let slot = c::Place::Loc { x };
                        self.write(slot.clone(), c::RVal::Len { p: p.clone() });
                        c::Operand::Copy { p: slot }
                    }
                    (None, _) => {
                        return unsupported(
                            e.node,
                            "a range to the end of an array of a const length",
                        );
                    }
                };
                let proof = match (start, end, proof) {
                    (None, Some(_), Some(t::PrimProof::Term(h)))
                    | (Some(_), None, Some(t::PrimProof::Term(h))) => {
                        // The written proof covers only the nontrivial
                        // half. Supply the other half at the actual bound.
                        use c::tree as tr;
                        let value = self.logic_term(h)?;
                        let parts = self.alias_parts();
                        let mut scope =
                            logic::Scope::in_body(&self.contract, &self.names, self.next_id);
                        scope.parts = parts;
                        let prop = self.tys.proof_type(h, &value, &mut scope)?;
                        let (next, strategies) = scope.numbered();
                        self.numbered(next, strategies);
                        let Some(at) = self.integer_snapshot(&hi) else {
                            return unsupported(e.node, "a range endpoint without a snapshot");
                        };
                        let limit = tr::int_model_of(width, false, at);
                        let args = if start.is_none() {
                            [
                                tr::nat_le(tr::nat(0), limit.clone()),
                                prop,
                                tr::app(tr::c("Nat.zero_le", &[]), limit),
                                value,
                            ]
                        } else {
                            [
                                prop,
                                tr::nat_le(limit.clone(), limit.clone()),
                                value,
                                tr::app(tr::c("Nat.le.refl", &[]), limit),
                            ]
                        };
                        self.id(&tr::apps(tr::c("And.intro", &[]), args))
                    }
                    _ => self.bounds_slot(e.node, proof.as_ref())?,
                };
                let covering = self.note_covering(base, &p, [&lo, &hi], end.is_none())?;
                let at = mem::replace(&mut self.at, e.node);
                let proof = match covering {
                    Some(covering) => {
                        self.covering_length(&covering);
                        proof
                    }
                    None => self.range_length(base, &p, [&lo, &hi], proof),
                };
                self.at = at;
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
                if let Some(u) = self.source_use(e.node)
                    && !u.linear.is_empty()
                {
                    self.opaque_linear.insert(x.clone(), u.linear.clone());
                }
                let p = c::Place::Loc { x };
                self.expr_into(e, Dest::Place(p.clone(), e.node))?;
                Ok(p)
            }
        }
    }

    /// A call's generic logical arguments: each written one, and each left
    /// out found where the callee's proof parameters' propositions meet the
    /// proof arguments', and its entries' the proofs written with `#`
    /// (first-order, no unfolding; the checker checks the call).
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
        let mut known = vec![];
        for a in &callee.logical {
            known.push(match a.kind {
                t::ExprKind::Hole => None,
                _ => Some(self.logic_term(a)?),
            });
        }
        // an argument whose parameter's type has the generic parameter as
        // an index: that index of the argument's declared type, where the
        // typer keeps no term for it (`Grant<T, a, {full()}>`)
        if let Some(params) = self.tys.param_indices(&path) {
            for (fixed, a) in params.iter().zip(args) {
                let Some(ParamIndices::Logical(at)) = fixed else {
                    continue;
                };
                if !at
                    .iter()
                    .flatten()
                    .any(|&g| known.get(g).is_some_and(Option::is_none))
                {
                    continue;
                }
                let c::Ty::Named { indices, .. } = self.ty(a)? else {
                    continue;
                };
                for (g, t) in at.iter().zip(indices) {
                    if let Some(&g) = g.as_ref()
                        && let Some(slot @ None) = known.get_mut(g)
                    {
                        *slot = Some(c::tree::tree(self.st, t));
                    }
                }
            }
        }
        if known.iter().all(Option::is_some) {
            return Ok(known.into_iter().flatten().collect());
        }
        let Some((generics, props)) = self.tys.proof_patterns(&path) else {
            return unsupported(node, "a generic logical argument left to infer");
        };
        let mut solved: Vec<(String, Option<c::TmTree>)> =
            generics.iter().cloned().zip(known).collect();
        let proofs = args
            .iter()
            .filter(|a| t::is_evidence(&self.tys.d.tys, a.ty))
            .map(Some);
        let entries = needs.iter().filter_map(|e| match e {
            t::Entry::Given(proof) => Some(Some(&**proof)),
            t::Entry::Hole => Some(None),
            t::Entry::Perm { .. } | t::Entry::Passed(_) => None,
        });
        for (a, pattern) in proofs.chain(entries).zip(props) {
            let Some(a) = a else { continue };
            let parts = self.alias_parts();
            let mut s = logic::Scope::in_body(&self.contract, &self.names, self.next_id);
            s.parts = parts;
            let r#type = self.tys.entry_type(a.node, a.ty, &mut s)?;
            let (next, strategies) = s.numbered();
            self.numbered(next, strategies);
            logic::first_order_match(pattern, &r#type, &mut solved);
        }
        solved
            .into_iter()
            .map(|(_, t)| match t {
                Some(t) => Ok(t),
                None => unsupported(
                    node,
                    "a generic logical argument this call does not determine",
                ),
            })
            .collect()
    }

    /// A call's logical arguments. A run-time value among them, as `y` in
    /// `take(y)` with `n: Nat`, is its model where the call reads it.
    fn indices(&mut self, callee: &t::Callee) -> R<Vec<c::TmTree>> {
        callee
            .logical
            .iter()
            .map(|a| match a.kind {
                t::ExprKind::Hole => {
                    unsupported(a.node, "a generic logical argument left to infer")
                }
                _ => self.logic_term(a),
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
        let indices: Vec<c::Tm> = indices
            .iter()
            .map(|t| {
                let t = self.id(t);
                self.defined(t)
            })
            .collect();
        let path = self.tys.path(callee.item);
        // a trait's member may be called on such a type (`mach.type.arg`)
        let receivers = usize::from(self.tys.env.members.contains_key(path.as_str()));
        for u in callee.types.iter().skip(receivers) {
            self.tys.stored(node, *u, &path)?;
        }
        let types = callee
            .types
            .iter()
            .map(|t| self.body_ty(node, *t))
            .collect::<R<Vec<_>>>()?;
        // the implementation the call selects, when it is of a trait member
        // and selects one; other calls list what their bounds need
        let member = self.tys.env.members.contains_key(path.as_str());
        let met = callee.impls.first().filter(|_| member);
        self.tys.stored_by(node, met)?;
        // a caller that knows a bound only reads the trait's contract
        let met = met.filter(|_| !self.source_use(node).is_some_and(|u| u.through_bound));
        let selected = self.selected(node, met, &callee.types, &indices)?;
        let mut target = (Types {
            runtime_scope: &self.scope,
            ..self.tys
        })
        .call_target(self.st, node, callee, types, indices, selected)?;
        self.define_evidence(&mut target.evidence);
        Ok(target)
    }

    /// The length of the range `p[lo..hi]` as facts of the rest of the
    /// block, where `p` is a path logic follows: its bounds `$range`, which
    /// `proof` shows, and `len(p[lo..hi]) + lo = hi`, stated of the list
    /// Core gives the range as its content (`core.check.element`). Returns
    /// the proof for the range itself, so its bounds are found once. There
    /// are no such facts where `p`'s local cannot be read now, since
    /// another part of it is moved or held.
    fn range_length(
        &mut self,
        base: &t::Expr,
        p: &c::Place,
        ends: [&c::Operand; 2],
        proof: c::Tm,
    ) -> c::Tm {
        use c::tree as tr;
        if !root(p).is_some_and(|x| self.readable(x)) {
            return proof;
        }
        let width = self.tys.env.pointer_width;
        let (elem, len) = match self.tys.d.ty(base.ty) {
            t::Ty::Array { elem, len } => (*elem, Some(logic::len_tm(len))),
            t::Ty::Slice(elem) => (*elem, None),
            _ => return proof,
        };
        let Ok(elem) = self.tys.snapshot_type(base.node, elem) else {
            return proof;
        };
        let (Some(at), Some(lo), Some(hi)) = (
            self.place_snapshot(p),
            self.integer_snapshot(ends[0]),
            self.integer_snapshot(ends[1]),
        ) else {
            return proof;
        };
        let [lo, hi] = [lo, hi].map(|n| tr::int_model_of(width, false, n));
        let nat = || tr::c("Nat", &[]);
        // the content of `p`, its length, and that it has that length
        let (list, len, fits) = match len {
            Some(n) => {
                let fits = tr::array_length(elem.clone(), n.clone(), at.clone());
                (tr::array_list(elem.clone(), n.clone(), at), n, fits)
            }
            None => {
                let list = tr::slice_list(width, elem.clone(), at);
                let len = tr::list_len(elem.clone(), list.clone());
                let same = tr::apps(tr::c("Eq.refl", &[1]), [nat(), len.clone()]);
                (list, len, same)
            }
        };
        let bounds = self.fresh("range");
        let goal = tr::and_prop(
            tr::nat_le(lo.clone(), hi.clone()),
            tr::nat_le(hi.clone(), len.clone()),
        );
        let given = tr::tree(self.st, proof);
        self.ranges.push(self.at);
        self.known(bounds.clone(), &goal, &given);
        let taken = tr::apps(
            tr::c("List.take", &[1]),
            [elem.clone(), hi.clone(), list.clone()],
        );
        let range = tr::apps(tr::c("List.drop", &[1]), [elem.clone(), lo.clone(), taken]);
        let length = tr::nat_op("Nat.add", tr::list_len(elem.clone(), range), lo.clone());
        let by = tr::apps(
            tr::c("List.length_range", &[1]),
            [elem, list, lo, hi.clone(), len, tr::var(&bounds), fits],
        );
        let x = self.fresh("range");
        self.known(x, &tr::eq(nat(), length, hi), &by);
        self.id(&tr::var(&bounds))
    }

    /// Whether logic can read the local `x` now: it is whole, as what an
    /// accessor call holds is, and no hold in force keeps a part of it
    /// (`logic.capture`).
    fn readable(&self, x: &str) -> bool {
        (self.seg.flow.whole.contains(x) || self.holds.iter().any(|h| h == x))
            && self
                .alias_holds
                .iter()
                .map(|(_, h)| h)
                .chain(&self.holds)
                .filter_map(|h| self.exclusive.get(h))
                .all(|kept| kept.iter().all(|y| y != x))
    }

    /// [`Self::let_fact`], ending with the block it stands in.
    fn known(&mut self, x: String, prop: &c::TmTree, value: &c::TmTree) {
        if self.level > 0 {
            self.scoped_facts.push((x.clone(), self.level));
        }
        self.let_fact(x, prop, value);
    }

    /// The implementation `met` that a call of a trait member at the types
    /// `at`, the receiver's first, and the trait's indices `given` selects,
    /// when it is a declared one.
    fn selected(
        &mut self,
        node: t::NodeId,
        met: Option<&t::ImplRef>,
        at: &[t::TyId],
        given: &[c::Tm],
    ) -> R<Option<Selected>> {
        let Some(t::ImplRef::Impl {
            path,
            args,
            indices,
            ..
        }) = met
        else {
            return Ok(None);
        };
        Ok(Some(Selected {
            path: self.tys.path(*path).to_string(),
            types: args
                .iter()
                .map(|t| self.body_ty(node, *t))
                .collect::<R<_>>()?,
            indices: self.impl_index_args(node, *path, indices, at, given)?,
        }))
    }

    /// The indices of the implementation `path` that a call selects, in
    /// the order its members take them. The typed tree has the ones
    /// selection solves for. When there are others, each is read where the
    /// types selected at, `at`, have it, or else from `given`, the trait's
    /// indices at the call (`gen.impl.coherence`).
    fn impl_index_args(
        &mut self,
        node: t::NodeId,
        path: t::PathId,
        solved: &[t::TermId],
        at: &[t::TyId],
        given: &[c::Tm],
    ) -> R<Vec<c::Tm>> {
        let tys = self.tys;
        let declared = tys.env.impl_indices.get(tys.d.path_of(path));
        let Some(declared) = declared.filter(|xs| xs.len() != solved.len()) else {
            return self.index_args(node, solved);
        };
        let mut out = vec![];
        for x in declared {
            let known = x
                .place
                .as_ref()
                .and_then(|place| index_at(tys.d, at, place))
                .filter(|&id| !matches!(tys.d.term(id).kind, t::ExprKind::Hole));
            out.push(match (known, x.of_trait.and_then(|k| given.get(k))) {
                (Some(id), _) => self.index_args(node, &[id])?[0],
                (None, Some(&t)) => t,
                (None, None) => {
                    return unsupported(
                        node,
                        "an implementation for a type with an index left to find here",
                    );
                }
            });
        }
        Ok(out)
    }

    /// The index terms `ids` in this body.
    fn index_args(&mut self, node: t::NodeId, ids: &[t::TermId]) -> R<Vec<c::Tm>> {
        let ids = self.tys.index_ids(self.st, node, ids)?;
        Ok(ids
            .into_iter()
            .map(|t| t.subst(self.st, &self.let_values))
            .collect())
    }

    fn bounds_slot(&mut self, node: t::NodeId, proof: Option<&t::PrimProof>) -> R<c::Tm> {
        use c::terms::{Terms, View};
        let term = self.proof_slot(proof)?;
        if let View::Hole { id } = self.st.tm_view(term) {
            self.bounds.insert(id, node);
        }
        Ok(term)
    }

    /// The entries of a call of `Index::index` or `IndexMut::index_mut`, a
    /// bound left to find as `v[i]` asks for it.
    fn index_bounds(&mut self, node: t::NodeId, entries: Vec<c::LArg>) -> Vec<c::LArg> {
        use c::terms::{Terms, View};
        let mut bound = |t: c::Tm| {
            let View::Hole { id } = self.st.tm_view(t) else {
                return t;
            };
            self.bounds.insert(id, node);
            let asks = c::tree::c(strategy::INDEX, &[]);
            c::tree::id(self.st, &strategy::request(id, asks, "", [], vec![]))
        };
        let entry = |c::LArg::Term { t }| c::LArg::Term { t: bound(t) };
        entries.into_iter().map(entry).collect()
    }

    /// Evaluate explicit evidence only after the operands it refers to.
    /// The checker supplies the goal at the use site for a pending proof.
    fn proof_slot(&mut self, proof: Option<&t::PrimProof>) -> R<c::Tm> {
        let hole = match proof {
            Some(t::PrimProof::Term(p)) => return self.logic_id(p),
            Some(t::PrimProof::By(node)) => self.hole_at(*node)?,
            None => c::TmTree::Hole { id: self.next() },
        };
        Ok(self.id(&hole))
    }

    /// The number of a new hole or current value.
    fn next(&mut self) -> u32 {
        self.next_id += 1;
        self.next_id - 1
    }

    /// A hole that is left at `node`, for the strategy written there.
    fn hole_at(&mut self, node: t::NodeId) -> R<c::TmTree> {
        let id = self.next();
        if self.tys.d.strategy(node).is_none() {
            return Ok(c::TmTree::Hole { id });
        }
        let parts = self.alias_parts();
        let mut s = logic::Scope::in_body(&self.contract, &self.names, self.next_id);
        s.parts = parts;
        s.stated = &self.stated;
        let hole = self.tys.hole_at(id, node, &mut s)?;
        let (next, strategies) = s.numbered();
        self.numbered(next, strategies);
        Ok(hole)
    }

    /// Take over what a scope of this body numbered.
    fn numbered(&mut self, next: Option<u32>, strategies: Vec<(u32, t::NodeId)>) {
        self.next_id = next.unwrap_or(self.next_id);
        self.strategies.extend(strategies);
    }

    /// A call of the primitive operation `prim` on `args`; a proved one
    /// passes the proof written with `by`, or a hole the checker fills.
    fn prim_call(
        &mut self,
        (g, sig): (String, c::FnSig),
        args: &[t::Expr],
        proof: Option<&t::PrimProof>,
    ) -> R<c::RVal> {
        let operands = self.operands(args)?;
        self.primitive((g, sig), operands, proof)
    }

    /// The operand already evaluated by the runtime expression.
    fn integer_snapshot(&mut self, operand: &c::Operand) -> Option<c::TmTree> {
        use c::tree as tr;
        match operand {
            c::Operand::Copy { p } | c::Operand::Move { p } => self.place_snapshot(p),
            c::Operand::Const {
                c:
                    c::Const::Int {
                        value,
                        width,
                        signed,
                        ..
                    },
            } => Some(tr::int_const(*value, *width, *signed)),
            c::Operand::Param { n } => {
                let width = self.tys.env.pointer_width;
                let n = c::Len::Param {
                    name: n.clone().into(),
                };
                let [number, fits] = logic::const_terms(width, &n);
                Some(tr::usize_snap(width, number, fits))
            }
            _ => None,
        }
    }

    /// Check explicit evidence uniformly in the logical width before
    /// specializing it to the target. The identity function must inhabit
    /// (w : Nat) -> supplied(w) -> required(w) by conversion alone. Core
    /// still checks the instantiated proof at the actual call.
    fn width_proof(&mut self, sig: &c::FnSig, operands: &[c::Operand], p: &t::Expr) -> R<c::Tm> {
        use c::tree as tr;
        let (Some(i), c::FnResult::Owned { ty: ret }) = (sig.intrinsic, &sig.ret) else {
            return self.logic_id(p);
        };
        let c::Ty::Int { size, signed, .. } = ret else {
            return self.logic_id(p);
        };
        let proof = self.logic_term(p)?;
        if proof.hole().is_some() {
            return Ok(self.id(&proof));
        }
        // A fixed-width operation can also have a target-dependent
        // premise. Only build the extra check when either side needs it.
        let parts = self.alias_parts();
        let mut scope = logic::Scope::in_body(&self.contract, &self.names, self.next_id);
        scope.parts = parts;
        scope.width_predecessor = Some(tr::var(PRED));
        let supplied = self.tys.proof_type(p, &proof, &mut scope)?;
        let depends = supplied.any_var(&|x| x == PRED);
        if !*size && !depends {
            return Ok(self.id(&proof));
        }
        let ins: Vec<_> = sig
            .params
            .iter()
            .map(|(x, (_, ty))| (x.as_str(), ty))
            .collect();
        // Abstract over the predecessor of the width so that W-1 is
        // defined, even before the target is selected.
        let exponent = if *signed {
            predecessor(tr::var(PRED)).3
        } else {
            tr::app(tr::c("Nat.succ", &[]), tr::var(PRED))
        };
        let limit = tr::app(tr::c("foundation::logical::pow2", &[]), exponent);
        let Some(required) = c::check::prim_bound_with_limit(i, &ins, ret, size.then_some(&limit))
        else {
            return unsupported(p.node, "a primitive without a proof obligation");
        };
        // The limit is the only width-dependent part of the template.
        // A closed proposition cannot convert to one containing that
        // rigid limit. Avoid normalizing a potentially huge power here.
        if !depends {
            if !required.any_var(&|x| x == PRED) {
                return Ok(self.id(&proof));
            }
            let goal = match i {
                c::Intrinsic::Arith { op, .. } => arithmetic_requirement(op, *signed, None),
                c::Intrinsic::Neg { .. } => Some("a != -pow2(usize::BITS - 1)".into()),
                c::Intrinsic::Convert { .. } => {
                    let from_signed =
                        matches!(ins.first(), Some((_, c::Ty::Int { signed: true, .. })));
                    Some(
                        match (from_signed, *signed) {
                            (false, false) => "a < pow2(usize::BITS)",
                            (false, true) => "a < pow2(usize::BITS - 1)",
                            (true, false) => "0 <= a && a < pow2(usize::BITS)",
                            (true, true) => {
                                "-pow2(usize::BITS - 1) <= a && a < pow2(usize::BITS - 1)"
                            }
                        }
                        .into(),
                    )
                }
                _ => None,
            };
            let Some(goal) = goal else {
                return bug(
                    p.node,
                    "a width-dependent operation without an arithmetic obligation",
                );
            };
            return Err(Unsupported {
                node: p.node,
                construct: "a target-specific arithmetic proof".into(),
                diagnostic: Some(SourceError {
                    file: self.tys.d.file,
                    code: 312,
                    message: SourceMessage::ArithmeticBound(goal.into()),
                    help: if *signed {
                        "State the signed bound with `pow2(usize::BITS - 1)`.".into()
                    } else {
                        "State the unsigned bound with `pow2(usize::BITS)`.".into()
                    },
                }),
                internal: false,
                file: None,
            });
        }
        let (next, strategies) = scope.numbered();
        self.numbered(next, strategies);
        let supplied = holes::subst_under(&supplied, &[(PRED.into(), tr::bound(0))]);
        let required = holes::subst_under(&required, &[(PRED.into(), tr::bound(1))]);
        let mut subst = vec![];
        for ((x, _), operand) in ins.iter().zip(operands) {
            let snapshot = self.integer_snapshot(operand);
            let Some(snapshot) = snapshot else {
                return unsupported(p.node, "an arithmetic operand without a snapshot");
            };
            subst.push((x.to_string(), snapshot));
        }
        let required = required.subst(&subst);
        let width = self.tys.env.pointer_width;
        let nat = tr::c("Nat", &[]);
        Ok(self.id(&c::TmTree::LetE {
            ty: Arc::new(tr::pi(nat.clone(), tr::pi(supplied.clone(), required))),
            value: Arc::new(tr::lam(nat, tr::lam(supplied, tr::bound(0)))),
            body: Arc::new(tr::apps(
                tr::bound(0),
                [tr::nat(u128::from(width - 1)), proof],
            )),
        }))
    }

    fn primitive(
        &mut self,
        (g, sig): (String, c::FnSig),
        mut operands: Vec<c::Operand>,
        proof: Option<&t::PrimProof>,
    ) -> R<c::RVal> {
        let operation = self.operation(&sig, &mut operands)?;
        let proved = !sig.needs.is_empty();
        // `(e by p)` passes `p`; with no `by` the proof is a hole.
        let proof = if proved {
            Some(match proof {
                Some(t::PrimProof::Term(p)) => self.width_proof(&sig, &operands, p)?,
                _ => self.proof_slot(proof)?,
            })
        } else {
            None
        };
        self.prims.insert(g.clone(), sig.into());
        let args = operands.into_iter().map(|o| c::Arg::Val { o }).collect();
        let call = c::RVal::Call {
            f: c::Target {
                callee: c::Callee::Fn { g: g.into() },
                types: List::new(),
                indices: List::new(),
                evidence: List::new(),
            },
            args,
            largs: proof.iter().map(|t| c::LArg::Term { t: *t }).collect(),
            binds: vec![],
            apart: vec![],
        };
        match operation {
            Some(o) => self.operation_result(o, proof, call),
            None => Ok(call),
        }
    }

    /// The operands of `a / m`, `a % m` or `a & m` on an unsigned type, when
    /// the result's fact goes into scope with it. After a numeral divisor it
    /// does not: `linear` reads the fact off the quotient itself
    /// (`logic.hole.linear.facts`).
    fn operation(&mut self, sig: &c::FnSig, operands: &mut [c::Operand]) -> R<Option<Operation>> {
        use c::ArithOp as A;
        let (
            Some(c::Intrinsic::Arith {
                op: op @ (A::Div | A::Rem | A::And),
                ..
            }),
            [(_, (_, ty)), _],
            [a, m],
        ) = (sig.intrinsic, sig.params.as_slice(), operands)
        else {
            return Ok(None);
        };
        let c::Ty::Int {
            width,
            signed: false,
            ..
        } = ty
        else {
            return Ok(None);
        };
        if op != A::And && matches!(m, c::Operand::Const { .. }) {
            return Ok(None);
        }
        let mut value = |o: &mut c::Operand| match o {
            c::Operand::Const {
                c: c::Const::Int { value, .. },
            } => Ok(c::terms::mk::nat(self.st, *value)),
            _ => {
                let snapshot = self.named_operand(o, ty)?;
                let snapshot = self.id(&snapshot);
                Ok(c::kernel::int_model_of(self.st, *width, false, snapshot))
            }
        };
        Ok(Some(Operation {
            op,
            a: value(a)?,
            m: value(m)?,
            ty: ty.clone(),
        }))
    }

    /// `call`, which is the operation `o`, and the fact of its result
    /// (`ops.result-facts`): `a % m < m`, `a / m <= a`, or for `r = a & m`
    /// the one fact `r <= a && r <= m`. The fact is of the operands' values,
    /// so the result goes to a temporary first: its destination may be an
    /// operand. `nonzero` is a division's own proof of `m != 0`, which it has
    /// found or checked by then.
    fn operation_result(
        &mut self,
        Operation { op, a, m, ty }: Operation,
        nonzero: Option<c::Tm>,
        call: c::RVal,
    ) -> R<c::RVal> {
        let (prop, proof) = match (op, nonzero) {
            (c::ArithOp::And, _) => quotient::of_and(self.st, a, m),
            (_, Some(nonzero)) => quotient::of_operation(self.st, op, a, m, nonzero),
            _ => {
                return bug(
                    self.at,
                    "a division without a proof that its divisor is not 0",
                );
            }
        };
        let result = c::Place::Loc { x: self.temp(ty) };
        self.write(result.clone(), call);
        let x = self.fresh("given");
        self.let_known(x.clone(), prop, proof);
        if self.level > 0 {
            self.scoped_facts.push((x, self.level));
        }
        Ok(c::RVal::Use {
            o: c::Operand::Copy { p: result },
        })
    }

    /// The snapshot of the operand `o`, of the integer type `ty`. An
    /// operand logic does not follow, such as an element of an array, is
    /// read into a local first.
    fn named_operand(&mut self, o: &mut c::Operand, ty: &c::Ty) -> R<c::TmTree> {
        if let Some(snapshot) = self.integer_snapshot(o) {
            return Ok(snapshot);
        }
        let p = c::Place::Loc {
            x: self.temp(ty.clone()),
        };
        let o = mem::replace(o, c::Operand::Copy { p: p.clone() });
        self.write(p.clone(), c::RVal::Use { o });
        self.place_snapshot(&p)
            .map_or_else(|| bug(self.at, "a local without a snapshot"), Ok)
    }

    /// The logical arguments of a call, one per entry of the callee's
    /// `needs`: a written proof is its term; a permission is the caller's
    /// own entry of that exact type (`fn.contract.find`).
    /// The arguments a call passes for the value entries of its callee's
    /// `needs`, after the written ones (`fn.contract.entries`): what `#`
    /// passes, or else the latest local in scope of the entry's type, never
    /// a field of one. The end of `args` holds what `#` passes other than a
    /// local ([`passed`]), which is taken from there.
    fn value_args(
        &mut self,
        node: t::NodeId,
        args: &mut Vec<c::Arg>,
        needs: &[t::Entry],
    ) -> R<Vec<c::Arg>> {
        if needs.is_empty() {
            self.lent.clear();
            return Ok(vec![]);
        }
        // explicit arguments are reserved before any is looked up
        // (`fn.contract.find.choice`)
        let mut out = vec![None; needs.len()];
        // what accessor calls still held took counts as taken
        let used = Reserved {
            entries: self.hold_entries.values().flatten().cloned().collect(),
            places: self.lent_places(args),
            written: false,
        };
        let mut given = args.split_off(args.len() - passed(needs).len()).into_iter();
        for (slot, q) in needs.iter().enumerate() {
            if let t::Entry::Passed(_) = q {
                out[slot] = given.next();
            }
        }
        // each written argument is checked where the call stands, before
        // any is passed: a place written twice is moved twice (P0310, D23)
        let mut written = vec![false; needs.len()];
        let alone = Reserved {
            written: true,
            ..Reserved::default()
        };
        for (slot, q) in needs.iter().enumerate() {
            let t::Entry::Perm {
                ty,
                mode: m,
                explicit: Some(x),
            } = q
            else {
                continue;
            };
            let l = &self.locals[x.0 as usize];
            if *m == t::Mode::Mut && !l.mutable && l.name != "_" && self.param_mode(*x).is_none() {
                return Err(self.tys.not_mut_entry(node, &l.name));
            }
            written[slot] = (self.eligible_entries(node, *ty, *m, &alone)?).contains(&(*x).into());
        }
        let mut lookup = self.lookup(node, needs, used)?;
        for (slot, q) in ordered_entries(needs) {
            let t::Entry::Perm {
                ty,
                mode: m,
                explicit,
            } = q
            else {
                continue;
            };
            if !self.tys.value_entry(*ty) {
                continue;
            }
            let (ty, m) = (*ty, *m);
            // a written argument is passed under the ordinary call rules: a
            // borrowed parameter only as its borrow allows
            let parts = match explicit {
                Some(x) if written[slot] => {
                    lookup.used.entries.push(((*x).into(), m));
                    HeldParts::whole((*x).into())
                }
                Some(_) => return Err(self.tys.missing_entry(node, ty, m)),
                None => self.entry_parts(node, ty, m, slot, &mut lookup)?,
            };
            out[slot] = Some(self.pass_parts(node, ty, m, parts)?);
        }
        self.lent = lookup.used.entries.split_off(lookup.held);
        Ok(out.into_iter().flatten().collect())
    }

    /// Whether a call makes a permission of the type `ty` that it has none of
    /// (`fn.contract.ambient`).
    fn ambient(&self, ty: t::TyId) -> bool {
        matches!(self.tys.d.ty(ty), t::Ty::Adt { path, .. }
            if (self.tys.env.structs.get(self.tys.d.path_of(*path))).is_some_and(|s| s.ambient))
    }

    /// A permission of an ambient type, made for a call that has none in
    /// scope. It is an ordinary temporary, so the kernel still checks its
    /// construction, ownership and each loan at the call.
    fn ambient_place(&mut self, node: t::NodeId, ty: t::TyId) -> R<c::Place> {
        let ty = self.tys.ty(self.st, node, ty)?;
        let p = c::Place::Loc {
            x: self.temp(ty.clone()),
        };
        self.write(
            p.clone(),
            c::RVal::Struct {
                ty,
                fields: vec![],
                logical: vec![],
            },
        );
        Ok(p)
    }

    /// The places lent now, by a borrow in force or by the arguments
    /// `args` of the call being made: each one's root, and how it is lent.
    fn lent_places(&self, args: &[c::Arg]) -> Vec<(String, t::Mode)> {
        let mut lent = vec![];
        for h in self.alias_holds.iter().map(|(_, h)| h).chain(&self.holds) {
            let kept = self.exclusive.get(h);
            for root in self.held_from.get(h).into_iter().flatten() {
                let mode = if kept.is_some_and(|kept| kept.contains(root)) {
                    t::Mode::Mut
                } else {
                    t::Mode::Shr
                };
                lent.push((root.clone(), mode));
            }
        }
        for a in args {
            let mode = match a {
                c::Arg::Mut { .. } | c::Arg::Muts { .. } => t::Mode::Mut,
                _ => t::Mode::Shr,
            };
            lent.extend(lent_roots(a).into_iter().map(|root| (root, mode)));
        }
        lent
    }

    fn entry_place(&self, local: t::LocalId) -> c::Place {
        self.aliases
            .get(&local)
            .cloned()
            .unwrap_or_else(|| c::Place::Loc {
                x: self.local(local),
            })
    }

    fn unit_place(&mut self) -> c::Place {
        let p = c::Place::Loc {
            x: self.temp(c::Ty::unit()),
        };
        self.write(
            p.clone(),
            c::RVal::Use {
                o: c::Operand::Const { c: c::Const::Unit },
            },
        );
        p
    }

    /// The permission in scope, not moved out, of exactly the type `ty`, that
    /// the call's other entries leave usable in `mode` (a shared use may
    /// share a local with another, any other use takes it whole)
    /// ([`Self::choose_entry`]).
    fn find_entry(
        &mut self,
        node: t::NodeId,
        ty: t::TyId,
        mode: t::Mode,
        used: &Reserved,
    ) -> R<Option<Held>> {
        let eligible = self.eligible_entries(node, ty, mode, used)?;
        Ok(self.choose_entry(eligible))
    }

    fn entry_type(&mut self, node: t::NodeId, ty: t::TyId) -> R<c::Ty> {
        // in a return, the function's own logical results are the terms
        // given for them (`fn.result.logical`)
        let ty = self.body_ty(node, ty)?;
        let ty = self.at_given_results(ty);
        Ok(self.normal_type(&ty))
    }

    /// `ty` with the projections the caller's bounds fix replaced.
    fn normal_type(&mut self, ty: &c::Ty) -> c::Ty {
        c::kernel::Impls::new(&c::Program::default(), &self.scope).norm_ty(self.st, ty)
    }

    /// The permissions [`Self::find_entry`] may take, latest first. The type is
    /// exact once the body's logical `let`s stand for their values, as
    /// they do in every Core type of the body (`let e: Piece = ..` names
    /// its value).
    fn eligible_entries(
        &mut self,
        node: t::NodeId,
        ty: t::TyId,
        mode: t::Mode,
        used: &Reserved,
    ) -> R<Vec<Held>> {
        let candidates: Vec<_> = self.usable_entries(mode, used).collect();
        let mut out = Vec::new();
        let mut wanted = None;
        for (held, lty) in candidates {
            let local = held.local;
            let whole = held.path.is_empty();
            // the type this local was declared at has what its written type
            // does not: an index the typer keeps no term for (`from` of the
            // block `PAGE.acquire()` gave), and the logical results of the
            // call that gave it
            let named = whole && self.given_with_results.contains(&local);
            let declared = named || self.tys.has_open_index(lty);
            // an index that is a term (`{1 << 20}`) can be written twice
            let term = |k: &t::ExprKind| {
                !matches!(
                    k,
                    t::ExprKind::Local(_) | t::ExprKind::ConstParam(_) | t::ExprKind::Lit(_)
                )
            };
            let same = !named && self.tys.same_ty(lty, ty)
                || (named
                    || has_index(self.tys.d, lty, &term)
                    || !self.let_values.is_empty()
                    || !self.result_terms.is_empty()
                    || matches!(self.tys.d.ty(ty), t::Ty::Assoc { .. })
                    || matches!(self.tys.d.ty(lty), t::Ty::Assoc { .. }))
                    && {
                        // A nested trait argument can be written as either a
                        // projection or its binding. Use only the caller's bounds.
                        if wanted.is_none() {
                            wanted = Some(self.entry_type(node, ty)?);
                        }
                        let own = match self.owned.get(&self.names[local.0 as usize]) {
                            Some(ty) if declared && whole => Some(self.normal_type(&ty.clone())),
                            _ if named => None,
                            _ => self.entry_type(node, lty).ok(),
                        };
                        own == wanted
                    };
            if same {
                out.push(held);
            }
        }
        Ok(out)
    }

    /// The permissions an entry of `mode` may take, each with its type,
    /// latest first.
    fn usable_entries<'s>(
        &'s self,
        mode: t::Mode,
        used: &'s Reserved,
    ) -> impl Iterator<Item = (Held, t::TyId)> + 's {
        // what a loop's body was given is out of reach once its names are
        let known = self.names.len().min(self.locals.len());
        (self.locals[..known].iter().zip(&self.names))
            .enumerate()
            .rev()
            .filter_map(move |(i, (l, x))| {
                let local = t::LocalId(i as u32);
                let shared = |m: t::Mode| mode == t::Mode::Shr && m == t::Mode::Shr;
                let at = self.aliases.get(&local).map_or(Some(x.as_str()), root);
                let free = used
                    .places
                    .iter()
                    .all(|(lent, m)| Some(lent.as_str()) != at || shared(*m));
                // an exclusive loan only of a binding that allows one, under
                // the ordinary call rules (`fn.contract.find.choice`)
                // An unnamed entry is lent as a temporary is (M1-137).
                let lendable =
                    mode != t::Mode::Mut || l.mutable || l.name == "_" || self.mut_param(local);
                // a borrowed parameter is not owned: it serves only a use its
                // borrow allows (`fn.contract.find.choice`)
                let owned = match self.param_mode(local) {
                    Some(t::Mode::Shr) => mode == t::Mode::Shr,
                    Some(t::Mode::Mut) => mode != t::Mode::Val,
                    _ => true,
                };
                // a name of a part of another local stands while that local
                // is in scope. It is only shared, as the `Alive` a `using`
                // reads under is (`core.check.enter.pinned`), but where the
                // call writes a name that a `let` borrows by `&mut`
                let present = match self.aliases.get(&local) {
                    Some(p) => {
                        // a `let` that borrows names its borrow
                        (mode == t::Mode::Shr || mode == t::Mode::Mut && l.mutable && used.written)
                            && root(p).is_some_and(|base| {
                                self.seg.flow.scope.iter().any(|y| y == base)
                                    || self.alias_holds.iter().any(|(_, h)| h == base)
                            })
                    }
                    None => self.seg.flow.scope.contains(x) && self.seg.flow.whole.contains(x),
                };
                (free && lendable && owned && present).then_some((local, l.ty))
            })
            .flat_map(move |(local, ty)| {
                std::iter::once((local.into(), ty)).chain(self.parts_held(local, mode))
            })
            .filter(move |(held, _)| {
                let shared = |m: t::Mode| mode == t::Mode::Shr && m == t::Mode::Shr;
                (used.entries.iter()).all(|(other, m)| !other.overlaps(held) || shared(*m))
            })
    }

    /// Apply an accessor return proof to the future snapshots. Core
    /// fills these slots at RetPlaces, using the fresh values with
    /// which it restored the mutable places, in result order.
    fn release_proof(&mut self, e: &t::Expr) -> R<c::Tm> {
        let t::ExprKind::Lambda { params, body } = &e.kind else {
            return self.logic_id(e);
        };
        if params.is_empty() || params.len() != self.mutable_results {
            return unsupported(
                e.node,
                "a release proof without one snapshot per mutable result",
            );
        }
        let parts = self.alias_parts();
        let mut scope = logic::Scope::in_body(&self.contract, &self.names, self.next_id);
        scope.parts = parts;
        scope.entry = self.entry_params();
        scope.stated = &self.stated;
        let mut proof = self.tys.lambda(params, body, &mut scope)?;
        self.next_id = scope.next_id.unwrap_or(self.next_id);
        for i in 0..params.len() {
            let id = self.next_id;
            self.next_id += 1;
            proof = c::tree::app(
                proof,
                c::TmTree::Now {
                    id,
                    x: format!("$release{i}"),
                },
            );
        }
        Ok(self.id(&proof))
    }

    fn entries(&mut self, node: t::NodeId, needs: &[t::Entry], yielding: bool) -> R<Vec<c::LArg>> {
        let mut out = vec![];
        for q in needs {
            out.push(match q {
                t::Entry::Given(p) => c::LArg::Term {
                    t: if yielding {
                        self.release_proof(p)?
                    } else {
                        self.logic_id(p)?
                    },
                },
                t::Entry::Hole => {
                    let id = self.next_id;
                    self.next_id += 1;
                    c::LArg::Term {
                        t: c::tree::id(self.st, &c::TmTree::Hole { id }),
                    }
                }
                // a value entry is an ordinary argument (`value_args`)
                t::Entry::Perm { ty, .. } if self.tys.value_entry(*ty) => continue,
                t::Entry::Passed(arg) if self.tys.value_entry(arg.ty) => continue,
                t::Entry::Perm { .. } | t::Entry::Passed(_) => {
                    return unsupported(node, "a `needs` entry of this type");
                }
            });
        }
        Ok(out)
    }

    /// A proof as a fact of the rest of the block: `prove!(P)` alone is a
    /// hole for `P` (`logic.prove`); any other proof is its term, at its
    /// proposition.
    fn fact(&mut self, x: String, e: &t::Expr, written: Option<t::TyId>) -> R<()> {
        if self.level > 0 {
            self.scoped_facts.push((x.clone(), self.level));
        }
        self.fact_value(x, e, written)
    }

    /// `let P::Arm @ (h, ..) = e;` (`logic.prop.match.let`): the arm's whole
    /// condition is a fact here, and so is each part that has a name.
    fn parts_apart(&mut self, pat: &t::Pat, e: &t::Expr) -> R<()> {
        let mut found = None;
        let (value, _) = self.read_logic(None, |tys, s| {
            let apart = tys.parts_apart(pat, e, s)?;
            let value = apart.value.clone();
            found = Some(apart);
            Ok(value)
        })?;
        let props::PartsApart { prop, named, .. } = found.expect("read above");
        // what each name proves is about the values the places have here
        // (`logic.capture`)
        let now = self.captured_now(&prop, pat.node)?.unwrap_or_default();
        let whole = self.fresh("fact");
        self.let_fact(whole.clone(), &replace_now(&prop, &now), &value);
        if self.level > 0 {
            self.scoped_facts.push((whole.clone(), self.level));
        }
        let whole = c::TmTree::Var { x: whole };
        for (local, prop, value) in named {
            let prop = replace_now(&holes::instantiate(&prop, &whole), &now);
            let value = replace_now(&holes::instantiate(&value, &whole), &now);
            let t::Ty::Proof(p) = self.tys.d.ty(self.f_local_ty(local)) else {
                return unsupported(pat.node, "a part of a proof of this type");
            };
            self.stated.push((*p, prop.clone()));
            let x = self.local(local);
            self.let_fact(x.clone(), &prop, &value);
            if self.level > 0 {
                self.scoped_facts.push((x, self.level));
            }
            self.keep(local);
            self.contract.push(local);
        }
        Ok(())
    }

    /// A checked definition of the proposition, never a proof. The
    /// hole uses it now and subsequent searches find it by binder.
    fn public_goal(&mut self, x: &str, node: t::NodeId) -> R<()> {
        if !self.opaque_parameters.is_empty()
            && let Some(id) = self.source_use(node).and_then(|u| u.proposition)
        {
            let (public, opens) = self.logic_with_openings(self.tys.d.term(id))?;
            if opens.is_empty() {
                self.let_fact(
                    format!("$opaque.goal.{}.{x}", self.next_id),
                    &c::TmTree::Sort { u: 0.into() },
                    &public,
                );
            }
        }
        Ok(())
    }

    fn fact_value(&mut self, x: String, e: &t::Expr, written: Option<t::TyId>) -> R<()> {
        // `prove(P) by { .. }` in a body: the block proves `P` as the
        // block of `let h: @(P) = { .. }` does, its statements run where
        // it stands (`logic.prove`)
        if let t::ExprKind::ByProof(proof) = &e.kind
            && matches!(proof.kind, t::ExprKind::Block(_))
        {
            return self.fact_value(x, proof, Some(e.ty));
        }
        if let Some(ty) = written {
            self.tys.env.sees(self.tys.d, ty)?;
        }
        if matches!(e.kind, t::ExprKind::Prove(_)) {
            self.tys.env.sees(self.tys.d, e.ty)?;
        }
        if let t::ExprKind::Block(b) = &e.kind {
            return self.block_with(b, false, |this, tail| {
                if this.ended() {
                    return Ok(());
                }
                let Some(tail) = tail else {
                    return unsupported(e.node, "a proof block without a result");
                };
                this.fact_value(x, tail, written)
            });
        }
        if matches!(e.kind, t::ExprKind::Hole)
            && let Some(ty) = written
            && let t::Ty::Proof(p) = self.tys.d.ty(ty)
            && !matches!(self.tys.d.term(*p).kind, t::ExprKind::Hole)
        {
            let prop = self.logic_term(self.tys.d.term(*p))?;
            self.public_goal(&x, self.tys.d.term(*p).node)?;
            let hole = self.hole_at(e.node)?;
            self.let_fact(x, &prop, &hole);
            return Ok(());
        }
        if reads_goal(e)
            && let Some(ty) = written
            && let t::Ty::Proof(p) = self.tys.d.ty(ty)
        {
            let prop = self.logic_term(self.tys.d.term(*p))?;
            let value = self.logic_with_goal(e, Some(prop.clone()))?.0;
            self.let_fact(x, &prop, &value);
            return Ok(());
        }
        let (prop, value, opened) = match &e.kind {
            // where a `?` continues, what the proof of its operand's
            // `branch` says is found with the proof (`ops.try.fact`)
            t::ExprKind::Continued(given) => {
                let given = self.local(*given);
                let n = self.next_id;
                self.next_id += 2;
                self.let_fact(
                    format!("{}{n}.{given}", search::CONTINUED_FACT),
                    &c::tree::c("True", &[]),
                    &c::tree::c("True.intro", &[]),
                );
                let id = holes::continued(n);
                let prop = c::TmTree::Hole { id: n + 1 };
                (prop, c::TmTree::Hole { id }, vec![])
            }
            t::ExprKind::Prove(p) => {
                let (prop, opened) = self.logic_with_openings(p)?;
                let known = match self.tys.d.strategy(e.node) {
                    None => opened.iter().find_map(|o| o.equation(&prop)),
                    Some(_) => None,
                };
                self.public_goal(&x, p.node)?;
                let value = match known {
                    Some(proof) => proof,
                    None if opened.is_empty() => self.hole_at(e.node)?,
                    None => holes::written(prop.clone(), self.hole_at(e.node)?),
                };
                (prop, value, opened)
            }
            _ => {
                let t::Ty::Proof(p) = self.tys.d.ty(e.ty) else {
                    return unsupported(e.node, "a proof of this type");
                };
                // a proof by `match` proves the proposition written for it
                // (`logic.match.refine`)
                let due = match (&e.kind, written.map(|w| self.tys.d.ty(w))) {
                    (t::ExprKind::Match { .. }, Some(t::Ty::Proof(w)))
                        if !matches!(self.tys.d.term(*w).kind, t::ExprKind::Hole) =>
                    {
                        Some(self.logic_term(self.tys.d.term(*w))?)
                    }
                    _ => None,
                };
                if let Some(goal) = due {
                    let (value, opened) = self.logic_with_goal(e, Some(goal.clone()))?;
                    self.let_fact(x, &goal, &value);
                    let _ = opened;
                    return Ok(());
                }
                let value = self.logic_term(e)?;
                // A lemma's call is typed with its proposition left open:
                // the callee's result at the arguments. A trait member's
                // call at a known implementation states the
                // implementation's own restated contract (RFC 0041).
                let at_impl = matches!(&e.kind, t::ExprKind::Call { callee, .. }
                    if self.tys.member_at_impl(self.tys.d.path_of(callee.item), &value));
                let open = matches!(self.tys.d.term(*p).kind, t::ExprKind::Hole);
                let prop = match &e.kind {
                    t::ExprKind::Call { callee, .. } if open || at_impl => {
                        let path = self.tys.d.path_of(callee.item);
                        match self.tys.call_result(path, &value) {
                            Some(prop) => prop,
                            None => return unsupported(e.node, "a call of this lemma"),
                        }
                    }
                    // another name of a proof a call bound: it proves what
                    // that proof does, which the checker reads there
                    _ if open && !self.stated.iter().any(|(q, _)| q == p) => {
                        let id = self.next_id;
                        self.next_id += 1;
                        c::TmTree::Hole { id }
                    }
                    _ => self.stated_prop(*p)?,
                };
                (prop, value, vec![])
            }
        };
        if let Some(written) = written
            && written != e.ty
            && let t::Ty::Proof(p) = self.tys.d.ty(written)
            && !matches!(self.tys.d.term(*p).kind, t::ExprKind::Hole)
        {
            let (expected, openings) = self.logic_with_openings(self.tys.d.term(*p))?;
            let proof = openings
                .iter()
                .chain(&opened)
                .find_map(|o| o.cast(&prop, &expected, &value))
                .unwrap_or(value);
            self.let_fact(x, &expected, &proof);
        } else {
            // a binding whose proposition the typed tree left open, as a
            // lemma's result: what it proves is the one found here, for
            // the uses of its name (`logic.capture`)
            if let Some(written) = written
                && let t::Ty::Proof(p) = self.tys.d.ty(written)
                && matches!(self.tys.d.term(*p).kind, t::ExprKind::Hole)
                && !reads_now(&prop)
            {
                self.stated.push((*p, prop.clone()));
            }
            self.let_fact(x, &prop, &value);
        }
        Ok(())
    }

    /// Binds `x` to `e`, a proof held by name or that proof applied to
    /// arguments, whose written proposition reads places. The proof is
    /// about the values those places had when it was made
    /// (`logic.version`), and the proposition read here would be about the
    /// values they have now, so the checker says what it proves. False,
    /// with nothing bound, for any other proof.
    fn name_held_proof(&mut self, x: &str, e: &t::Expr) -> R<bool> {
        let t::Ty::Proof(p) = self.tys.d.ty(e.ty) else {
            return Ok(false);
        };
        if !of_named_proof(e)
            || matches!(self.tys.d.term(*p).kind, t::ExprKind::Hole)
            || !reads_now(&self.stated_prop(*p)?)
        {
            return Ok(false);
        }
        let value = self.logic_term(e)?;
        let prop = c::TmTree::Hole { id: self.next_id };
        self.next_id += 1;
        self.let_fact(x.to_string(), &prop, &value);
        Ok(true)
    }

    /// The type of the run-time value of the call `e`, as the call names its
    /// logical results: its result without those, which Core binds apart
    /// (`core.check.logical-results`), and without a proof part, which it
    /// binds as evidence.
    fn call_value_ty(&mut self, e: &t::Expr) -> R<c::Ty> {
        let k = self.tys.call_results(e);
        let evidence = |ty| t::is_evidence(&self.tys.d.tys, ty);
        let ty = if evidence(e.ty) || self.tys.only_results(e) {
            c::Ty::unit()
        } else if let t::Ty::Tuple(parts) = self.tys.d.ty(e.ty)
            && (k > 0 || self.tys.split_tuple(e.ty).is_some())
        {
            let data: Vec<t::TyId> = parts[k.min(parts.len())..]
                .iter()
                .copied()
                .filter(|&part| !evidence(part))
                .collect();
            match data[..] {
                [] => c::Ty::unit(),
                [only] => self.body_ty(e.node, only)?,
                _ => c::Ty::tuple(
                    data.into_iter()
                        .map(|part| self.body_ty(e.node, part))
                        .collect::<R<_>>()?,
                ),
            }
        } else {
            self.ty(e)?
        };
        Ok(self.at_call_results(ty))
    }

    /// `ty`, read from the types of the last call lowered, with that call's
    /// logical results named as it binds them (`ExprKind::Component`).
    fn at_call_results(&mut self, ty: c::Ty) -> c::Ty {
        let results: Vec<(String, c::Tm)> = (0..)
            .zip(self.fresh_results.clone())
            .map(|(j, x)| (logic::component_name(0, j), self.id(&c::TmTree::Var { x })))
            .collect();
        if results.is_empty() {
            return ty;
        }
        ty.subst(self.st, &[], &results)
    }

    /// The call `r`, lowered from `e`, with every accessor call its
    /// arguments hold since `depth` released just after it
    /// (`elab.accessor-extent`): its value goes through a temporary.
    fn release_after(&mut self, e: &t::Expr, r: c::RVal, depth: usize) -> R<c::RVal> {
        let ty = self.call_value_ty(e)?;
        let x = self.temp(ty.clone());
        let p = c::Place::Loc { x };
        self.write_at(e.node, p.clone(), r);
        while self.holds.len() > depth {
            let h = self.holds.pop().expect("a hold above the depth");
            self.release_hold(h);
        }
        Ok(c::RVal::Use {
            o: self.take_part(e.node, p, &ty)?,
        })
    }

    /// Only propositions may be left to proof search. A permission in
    /// `gives` consumes an owned binding even when the return omits `#`.
    /// A call `call` whose callee returns the values of its `gives` beside
    /// its result (`fn.contract.entries`): the whole into a temporary, each
    /// value moved to the local the call binds it to, and the result read
    /// from the first part.
    fn split_value_gives(&mut self, e: &t::Expr, call: c::RVal, values: &[&t::Give]) -> R<c::RVal> {
        let mut elems = vec![self.call_value_ty(e)?];
        for g in values {
            let ty = self.body_ty(e.node, g.ty)?;
            elems.push(self.at_call_results(ty));
        }
        if self.tys.call_results(e) > 0 {
            self.given_with_results
                .extend(values.iter().map(|g| g.local));
        }
        self.split_gives(e, call, c::Ty::tuple(elems), values, &[])
    }

    /// [`Self::split_value_gives`] of a call whose whole result has the type
    /// `whole`: after its `values`, that has the `proofs` the call gives.
    fn split_gives(
        &mut self,
        e: &t::Expr,
        call: c::RVal,
        whole: c::Ty,
        values: &[&t::Give],
        proofs: &[&t::Give],
    ) -> R<c::RVal> {
        let c::Ty::Tuple { elems: tys, .. } = &whole else {
            return bug(e.node, "a call that gives nothing");
        };
        let tys = tys.clone();
        let at = c::Place::Loc {
            x: self.temp(whole),
        };
        self.write(at.clone(), call);
        // a proof is named where it is, while the result is whole
        for (i, g) in proofs.iter().enumerate() {
            let x = self.local(g.local);
            self.push(Frame::Bind {
                x: x.clone(),
                p: c::Place::Field {
                    p: Box::new(at.clone()),
                    f: (1 + values.len() + i).to_string(),
                },
            });
            if self.level > 0 {
                self.scoped_facts.push((x, self.level));
            }
            self.contract.push(g.local);
            self.give_proof(g.local);
        }
        for (i, g) in values.iter().enumerate() {
            let part = c::Place::Field {
                p: Box::new(at.clone()),
                f: (i + 1).to_string(),
            };
            let o = self.take_part(e.node, part, &tys[i + 1])?;
            // what the source does not name goes back into the place of a
            // `using` block that a call emptied (`ops.using.deed`)
            let unnamed = self.locals[g.local.0 as usize].name == "_";
            let x = match unnamed.then(|| self.emptied_place(&tys[i + 1])).flatten() {
                Some(place) => place,
                None => match self.passed_to.get(&g.local) {
                    Some(&to) => self.local(to),
                    None => {
                        let x = self.local(g.local);
                        self.declare(x.clone(), tys[i + 1].clone());
                        x
                    }
                },
            };
            self.write(c::Place::Loc { x }, c::RVal::Use { o });
        }
        let first = c::Place::Field {
            p: Box::new(at),
            f: "0".into(),
        };
        let o = self.take_part(e.node, first, &tys[0])?;
        Ok(c::RVal::Use { o })
    }

    /// Read the part `p` of a temporary out: copied, or moved.
    fn take_part(&mut self, node: t::NodeId, p: c::Place, ty: &c::Ty) -> R<c::Operand> {
        if self.copy(ty) {
            return Ok(c::Operand::Copy { p });
        }
        self.moved(node, &p)?;
        Ok(c::Operand::Move { p })
    }

    /// The value entries of `gives`, each with what it is known to be before
    /// the drops at the end of the function, where there are some
    /// (`values.drop.before-gives`). What is written in the `#` list has been
    /// moved out by then.
    fn value_gives(&mut self, drops: bool) -> R<Vec<(t::TyId, GivenValue)>> {
        let slots: Vec<(usize, t::TyId)> = self
            .gives
            .iter()
            .enumerate()
            .filter(|(_, g)| self.tys.value_entry(g.ty))
            .map(|(i, g)| (i, g.ty))
            .collect();
        let written = self.giving.clone().unwrap_or_default();
        let mut out: Vec<(t::TyId, GivenValue)> = vec![];
        let mut used = Reserved::default();
        for (i, ty) in slots {
            let given = match written.get(i) {
                Some(e @ (t::Entry::Perm { .. } | t::Entry::Passed(_))) => {
                    if let t::Entry::Perm {
                        explicit: Some(x), ..
                    } = e
                    {
                        used.entries.push(((*x).into(), t::Mode::Val));
                    }
                    GivenValue::Written(self.given_value(e.clone())?)
                }
                _ => GivenValue::Later,
            };
            out.push((ty, given));
        }
        for (ty, given) in &mut out {
            match given {
                GivenValue::Written(o) if drops => {
                    let core = self.body_ty(self.at, *ty)?;
                    let core = self.at_given_results(core);
                    *o = self.read_out(o.clone(), core);
                }
                GivenValue::Later => {
                    if let Some(held) = self.find_entry(self.at, *ty, t::Mode::Val, &used)? {
                        *given = GivenValue::Kept(held.local);
                        used.entries.push((held, t::Mode::Val));
                    }
                }
                GivenValue::Written(_) | GivenValue::Kept(_) => {}
            }
        }
        Ok(out)
    }

    /// What the entry of `gives` moves out.
    fn given_value(&mut self, entry: t::Entry) -> R<c::Operand> {
        let mut args = self.args(&passed(std::slice::from_ref(&entry)))?;
        let args = self.value_args(self.at, &mut args, &[entry])?;
        match args.as_slice() {
            [c::Arg::Val { o }] => Ok(o.clone()),
            _ => unsupported(self.at, "a value in `gives` by reference"),
        }
    }

    /// The result `o` of type `ty`, and after it each value entry of
    /// `gives`, as the one tuple the function returns: the value written
    /// in the `#` list at its place, or else the latest local in scope of
    /// its type (`fn.contract.entries`). `o` itself where there is none.
    fn with_value_gives(
        &mut self,
        o: c::Operand,
        ty: Option<c::Ty>,
        slots: Vec<(t::TyId, GivenValue)>,
    ) -> R<c::Operand> {
        if slots.is_empty() {
            return Ok(o);
        }
        let mut elems = vec![o];
        let mut tys = vec![ty.unwrap_or(c::Ty::unit())];
        for (give, given) in slots {
            let explicit = match given {
                GivenValue::Written(_) | GivenValue::Later => None,
                GivenValue::Kept(x) => Some(x),
            };
            elems.push(match given {
                GivenValue::Written(o) => o,
                _ => self.given_value(t::Entry::Perm {
                    ty: give,
                    mode: t::Mode::Val,
                    explicit,
                })?,
            });
            // it may name the function's logical results, as the value's
            // type does (`types.tuple.dependent`)
            let ty = self.body_ty(self.at, give)?;
            tys.push(self.at_given_results(ty));
        }
        let ty = c::Ty::tuple(tys);
        let x = self.temp(ty.clone());
        self.write(
            c::Place::Loc { x: x.clone() },
            c::RVal::Tuple {
                elems,
                ty: None,
                logical: vec![],
            },
        );
        self.seg.flow.scope.retain(|y| *y != x);
        let p = c::Place::Loc { x };
        Ok(if self.copy(&ty) {
            c::Operand::Copy { p }
        } else {
            c::Operand::Move { p }
        })
    }

    fn return_entries(&mut self, mut entries: Vec<t::Entry>) -> R<Vec<c::LArg>> {
        entries.resize_with(self.gives.len(), || t::Entry::Hole);
        for (entry, give) in entries.iter_mut().zip(self.gives) {
            if matches!(entry, t::Entry::Hole) && !matches!(self.tys.d.ty(give.ty), t::Ty::Proof(_))
            {
                *entry = t::Entry::Perm {
                    ty: give.ty,
                    explicit: None,
                    mode: t::Mode::Val,
                };
            }
        }
        self.entries(self.at, &entries, self.accessor)
    }

    /// The logical term a `let` in run-time code binds, where it stands for
    /// a value that has no place to read (`logic.classify`):
    /// * a term or a proposition;
    /// * a copy or move of a logical local or of a field of one (`let k: Nat
    ///   = j`, `let loans: Asset<Loans> = key.loans`);
    /// * a read of a field of a logical type of a run-time local (`let says:
    ///   Says = body.says`), the value it has now;
    /// * a value of a logical type built here (`let s: State = State { of:
    ///   snap!(p) }`), or a logic function's (`let s: State = next(t)`).
    fn logical_read<'e>(&self, e: &'e t::Expr) -> Option<&'e t::Expr> {
        if matches!(e.role, t::Role::Term | t::Role::Prop) {
            return Some(e);
        }
        let logical = self.tys.env.logical(self.tys.d, e.ty);
        let read = match &e.kind {
            t::ExprKind::Use { place, .. } => &**place,
            t::ExprKind::Struct { .. } | t::ExprKind::Variant { .. } => {
                return logical.then_some(e);
            }
            t::ExprKind::Call { callee, .. } => {
                let logic = &self.tys.env.logic_fns;
                return (logical && logic.contains_key(self.tys.d.path_of(callee.item)))
                    .then_some(e);
            }
            _ => return None,
        };
        let mut root = read;
        while let t::ExprKind::Field { base, .. } = &root.kind {
            root = base;
        }
        let t::ExprKind::Local(l) = root.kind else {
            return None;
        };
        if self.contract.contains(&l) {
            return Some(e);
        }
        // a permission moves, and a proof is a fact
        let value = logical
            && match self.tys.d.ty(e.ty) {
                t::Ty::Proof(_) => false,
                t::Ty::Adt { path, .. } => {
                    !(self.tys.env.perms).contains(self.tys.d.path_of(*path))
                }
                _ => true,
            };
        (value && matches!(read.kind, t::ExprKind::Field { .. })).then_some(read)
    }

    /// A logical term of the body, its current values numbered on.
    /// Each `Nat` quotient it writes gives its facts, which join `L` here,
    /// before the term's use (see [`quotient::quotients`]).
    fn logic_term(&mut self, e: &t::Expr) -> R<c::TmTree> {
        self.logic_with_openings(e).map(|(t, _)| t)
    }

    fn logic_with_openings(&mut self, e: &t::Expr) -> R<(c::TmTree, Vec<opening::Opening>)> {
        let read = self.read_term(e)?;
        Ok(self.settle(read))
    }

    /// The logical term `e` of the body, at the values the places have here.
    /// In a proposition, a proof under a variable is one of its needs
    /// ([`holes::Lift`]).
    fn read_term(&mut self, e: &t::Expr) -> R<Read> {
        let mut read = self.read(|tys, s| tys.term(e, s))?;
        if matches!(self.tys.d.ty(e.ty), t::Ty::Prop) && trees::has_hole(&read.term) {
            let under = |_: u32, scope: &[holes::Around]| !scope.is_empty();
            let name = |id: u32, others: usize| format!("{}.{others}", logic::need(id));
            let mut lift = holes::Lift::new(&under, &name, &c::tree::var);
            read.term = lift.term(&read.term, &mut vec![]);
            for fact in lift.facts {
                // it stands before the proposition: its current values are
                // numbered again, for where it stands
                let mut ids = BTreeMap::new();
                read.needs.push(Need {
                    name: fact.name,
                    left: None,
                    prop: self.renumber_now(&fact.ty, &mut ids),
                    proof: self.renumber_now(&fact.value, &mut ids),
                });
            }
        }
        Ok(read)
    }

    /// `e`'s term where `goal`, when known, is the proposition due: a
    /// proof by `match` proves it at each arm (`logic.match.refine`).
    fn logic_with_goal(
        &mut self,
        e: &t::Expr,
        goal: Option<c::TmTree>,
    ) -> R<(c::TmTree, Vec<opening::Opening>)> {
        self.read_logic(goal, |tys, s| tys.term(e, s))
    }

    /// The term `read` gives for the logic of this body, for the statement
    /// that stands here, with `goal` the proposition due, when known.
    fn read_logic(
        &mut self,
        goal: Option<c::TmTree>,
        read: impl FnOnce(&Types<'a>, &mut logic::Scope) -> R<c::TmTree>,
    ) -> R<(c::TmTree, Vec<opening::Opening>)> {
        let read = self.read_at(goal, read)?;
        Ok(self.settle(read))
    }

    /// The term `read` gives for the logic of this body, at the values the
    /// places have here.
    fn read(
        &mut self,
        read: impl FnOnce(&Types<'a>, &mut logic::Scope) -> R<c::TmTree>,
    ) -> R<Read> {
        self.read_at(None, read)
    }

    /// [`Self::read`], with `goal` the proposition due, when known.
    fn read_at(
        &mut self,
        goal: Option<c::TmTree>,
        read: impl FnOnce(&Types<'a>, &mut logic::Scope) -> R<c::TmTree>,
    ) -> R<Read> {
        let parts = self.alias_parts();
        let own = self.next_id;
        let mut s = logic::Scope::in_body(&self.contract, &self.names, own);
        s.goal = goal;
        s.opaque = self.opaque;
        s.parts = parts;
        s.entry = self.entry_params();
        s.prerequisites = Some(vec![]);
        s.stated = &self.stated;
        let mut term = read(&self.tys, &mut s)?;
        let openings = mem::take(&mut s.openings);
        let needs = s.prerequisites.take().unwrap_or_default().into_iter();
        let needs = needs.map(|(id, node, prop)| Need {
            name: logic::need(id),
            left: Some((id, node)),
            prop,
            proof: c::TmTree::Hole { id },
        });
        let needs = needs.collect();
        let (next, strategies) = s.numbered();
        self.numbered(next, strategies);
        holes::set_apart(&mut term, own, &mut self.next_id);
        Ok(Read {
            term,
            openings,
            needs,
        })
    }

    /// The term `read` for the statement that stands here: what its calls
    /// need is proved first. The facts of a quotient are known from the first
    /// of these on that has it.
    fn settle(&mut self, read: Read) -> (c::TmTree, Vec<opening::Opening>) {
        let mut known = vec![];
        for need in read.needs {
            self.quotients(&need.prop, &mut known);
            self.let_fact(need.name, &need.prop, &need.proof);
        }
        self.quotients(&read.term, &mut known);
        (read.term, read.openings)
    }

    /// The facts of the quotients in `t`, a term that stands here, but for
    /// those of `known`, which gets them.
    fn quotients(&mut self, t: &c::TmTree, known: &mut Vec<(c::Tm, c::Tm)>) {
        let written = self.id(t);
        self.quotients_in(written, known, &|_| false);
    }

    /// [`Self::quotients`] of `t`, without those of a value that a name which
    /// stands only for something in `t`, as `free` says, has a part in.
    fn quotients_in(
        &mut self,
        t: c::Tm,
        known: &mut Vec<(c::Tm, c::Tm)>,
        free: &dyn Fn(&str) -> bool,
    ) {
        for (a, m) in quotient::quotients(self.st, t) {
            if [a, m].iter().any(|t| c::terms::any_var(self.st, *t, free)) {
                continue;
            }
            // the same places have the same values: only their numbers differ
            let at = (term::by_place(self.st, a), term::by_place(self.st, m));
            if known.contains(&at) {
                continue;
            }
            known.push(at);
            for (prop, proof) in quotient::gives(self.st, a, m) {
                let prop = c::tree::tree(self.st, prop);
                let proof = c::tree::tree(self.st, proof);
                // The fact stands before the term: its current values are
                // numbered again, for where it stands.
                let mut ids = BTreeMap::new();
                let r#type = self.renumber_now(&prop, &mut ids);
                let value = self.renumber_now(&proof, &mut ids);
                let x = self.fresh("given");
                self.let_fact(x, &r#type, &value);
            }
        }
    }

    /// `t` over the current values of the places it reads, where it stands
    /// again and they may have changed.
    fn read_again(&mut self, t: c::Tm) -> c::Tm {
        let t = c::tree::tree(self.st, t);
        let here = self.renumber_now(&t, &mut BTreeMap::new());
        self.id(&here)
    }

    /// `t` with each current value `Now` given a fresh number, the same for
    /// the same number in `ids`.
    fn renumber_now(&mut self, t: &c::TmTree, ids: &mut BTreeMap<u32, u32>) -> c::TmTree {
        let mut fresh = vec![];
        for (id, x) in t.holes() {
            // `x` is `None` for a hole, which keeps its number
            let Some(x) = x else { continue };
            let new = *ids.entry(id).or_insert_with(|| {
                self.next_id += 1;
                self.next_id - 1
            });
            fresh.push((id, c::TmTree::Now { id: new, x }));
        }
        t.fill(&fresh)
    }

    fn args<E: std::borrow::Borrow<t::Expr>>(&mut self, es: &[E]) -> R<Vec<c::Arg>> {
        self.args_with(es, &mut |_, _| Ok(()))
    }

    fn moved_field_root(e: &t::Expr) -> Option<t::LocalId> {
        if let t::ExprKind::Use {
            mode: t::UseMode::Move,
            place,
        } = &e.kind
            && let t::ExprKind::Field { base, .. } = &place.kind
            && let t::ExprKind::Local(x) = base.kind
        {
            return Some(x);
        }
        None
    }

    /// [`Self::args`], calling `before(i)` before the `i`-th is evaluated.
    fn args_with<E: std::borrow::Borrow<t::Expr>>(
        &mut self,
        es: &[E],
        before: &mut dyn FnMut(&mut Self, usize) -> R<()>,
    ) -> R<Vec<c::Arg>> {
        let last = es.iter().rposition(|e| e.borrow().may_emit()).unwrap_or(0);
        let last_write = es.iter().rposition(|e| may_write(e.borrow()));
        let written_after = |i| last_write.is_some_and(|last| i < last);
        // A trailing sequence of direct field reads only opens their
        // parents. Moving an indexed field to a temporary here would
        // re-evaluate its sibling indices on an already opened parent.
        let last_effect = es
            .iter()
            .rposition(|e| {
                let e = e.borrow();
                e.may_emit()
                    && !matches!(&e.kind, t::ExprKind::Use { place, .. }
                if matches!(&place.kind, t::ExprKind::Field { base, .. }
                    if matches!(base.kind, t::ExprKind::Local(_))))
            })
            .unwrap_or(0);
        let mut args = vec![];
        for (i, e) in es.iter().enumerate() {
            let e = e.borrow();
            let direct = i >= last_effect
                && Self::moved_field_root(e).is_some()
                && has_any_index(self.tys.d, e.ty);
            before(self, i)?;
            args.push(match &e.kind {
                t::ExprKind::Borrow { mode, place } => {
                    let p = self.place_before(place, written_after(i))?;
                    match mode {
                        t::Mode::Shr => c::Arg::Shr { p },
                        t::Mode::Mut => {
                            self.wrote(&p);
                            c::Arg::Mut { p }
                        }
                        t::Mode::Val => return unsupported(e.node, "a borrow by value"),
                    }
                }
                t::ExprKind::PlaceTuple { mode, .. } => {
                    let mut group = PlaceGroup::default();
                    self.group_written(e, written_after(i), &mut group)?;
                    if *mode == t::Mode::Mut {
                        for p in &group.ps {
                            self.wrote(p);
                        }
                    }
                    group.arg(*mode)
                }
                _ => c::Arg::Val {
                    o: self.operand_before(e, i < last && !direct)?,
                },
            });
        }
        self.reads_first(es, &mut args)?;
        Ok(args)
    }

    /// Read each of the `args` that the call cannot read itself into a
    /// temporary: one copied out of a place that another one lends by
    /// `&mut`, or moved out of a place that another one lends. Core reads
    /// such an argument as part of the call, which has the access. In the
    /// source the read ends with its expression, before the call
    /// (`values.exclusive.extent`): a copy is then no conflict, and after a
    /// move the call lacks what it borrows.
    fn reads_first<E: std::borrow::Borrow<t::Expr>>(
        &mut self,
        es: &[E],
        args: &mut [c::Arg],
    ) -> R<()> {
        for i in 0..args.len() {
            let c::Arg::Val { o } = &args[i] else {
                continue;
            };
            let (p, moved) = match o {
                c::Operand::Copy { p } => (p, false),
                c::Operand::Move { p } => (p, true),
                _ => continue,
            };
            let overlaps = |q| separation(p, q) != Separation::Disjoint;
            if !args.iter().any(|a| match a {
                c::Arg::Mut { p } => overlaps(p),
                c::Arg::Muts { ps, .. } => ps.iter().any(overlaps),
                c::Arg::Shr { p } => moved && overlaps(p),
                c::Arg::Shrs { ps } | c::Arg::Group { ps, .. } => moved && ps.iter().any(overlaps),
                c::Arg::Val { .. } => false,
            }) {
                continue;
            }
            let o = o.clone();
            let e = es[i].borrow();
            let ty = self.ty(e)?;
            let x = self.temp(ty);
            self.operand_temps.insert(x.clone(), e.ty);
            let p = c::Place::Loc { x: x.clone() };
            self.write_at(e.node, p.clone(), c::RVal::Use { o });
            args[i] = c::Arg::Val {
                o: if moved {
                    self.seg.flow.whole.remove(&x);
                    c::Operand::Move { p }
                } else {
                    c::Operand::Copy { p }
                },
            };
        }
        Ok(())
    }

    /// Whether `e` is a call of a function whose result has proof parts,
    /// which [`Self::dependent_call_temp`] evaluates.
    fn dependent_call(&self, e: &t::Expr) -> bool {
        matches!(&e.kind, t::ExprKind::Call { callee, .. }
            if self.tys.has_open_part(e.ty)
                && self.tys.env.dependent_results.contains_key(self.dependent_callee(callee)))
    }

    /// The function whose declared result a call of `callee` has: the
    /// implementation's own member when the call selects one, as
    /// [`Self::target`] calls it (`gen.trait.contract.restate`), and
    /// otherwise the callee.
    fn dependent_callee(&self, callee: &t::Callee) -> &str {
        let d = self.tys.d;
        if let Some(m) = self.tys.env.members.get(d.path_of(callee.item))
            && let Some(t::ImplRef::Impl { path, .. }) = callee.impls.first()
            && let Some(f) = self
                .tys
                .env
                .impl_members
                .get(d.path_of(*path))
                .and_then(|ms| ms.get(&m.name))
        {
            return f;
        }
        d.path_of(callee.item)
    }

    /// The type arguments a call of [`Self::dependent_callee`] gives it,
    /// and what meets its bounds: an implementation's own member takes the
    /// implementation's, then the member's own.
    fn dependent_arguments<'c>(
        &self,
        callee: &'c t::Callee,
    ) -> (Vec<t::TyId>, Vec<&'c t::ImplRef>) {
        let path = self.tys.d.path_of(callee.item);
        if self.dependent_callee(callee) != path
            && let Some(m) = self.tys.env.members.get(path)
            && let Some(t::ImplRef::Impl { args, impls, .. }) = callee.impls.first()
        {
            let own = callee.types.iter().skip(m.trait_arity);
            let met = callee.impls.iter().skip(1);
            return (
                args.iter().chain(own).copied().collect(),
                impls.iter().chain(met).collect(),
            );
        }
        (callee.types.clone(), callee.impls.iter().collect())
    }

    /// The call `e` ([`Self::dependent_call`]) into a fresh temporary at
    /// its result's type, which the arguments fix: none if it does not
    /// return.
    fn dependent_call_temp(&mut self, e: &t::Expr) -> R<Option<c::Place>> {
        let t::ExprKind::Call { callee, .. } = &e.kind else {
            return bug(e.node, "a dependent call that is not a call");
        };
        let r = self.rval(e)?;
        if self.ended() {
            return Ok(None);
        }
        let ty = self.dependent_result(e.node, callee, &r)?;
        let x = self.temp(ty);
        let p = c::Place::Loc { x };
        self.write_at(e.node, p.clone(), r);
        Ok(Some(p))
    }

    /// The type of the result of the call `r` of `callee`, a function whose
    /// result has proof parts: its declared result type with each
    /// parameter's value the argument's, as Core instantiates it
    /// (`core.check.call`, `types.tuple.dependent`).
    ///
    /// The logical results before it are the names the call, the last one
    /// built, binds them to ([`Self::fresh_results`]).
    fn dependent_result(&mut self, node: t::NodeId, callee: &t::Callee, r: &c::RVal) -> R<c::Ty> {
        let path = self.dependent_callee(callee);
        let DependentResult {
            params,
            types: names,
            bounds,
            generic,
            results,
            ty: ret,
        } = self.tys.env.dependent_results[path].clone();
        if results.len() > self.fresh_results.len() {
            return unsupported(node, "a call's logical results bound to other parts");
        }
        let c::RVal::Call { args, f, .. } = r else {
            return unsupported(node, "a call with a dependent result of this form");
        };
        // the type arguments, a trait member's trait's first (`Self`, then
        // its parameters), as Core instantiates the signature
        // (`core.check.call`)
        let mut types: Vec<c::Ty> = match &f.callee {
            c::Callee::Member { args, indices, .. } => {
                if !indices.is_empty() {
                    return unsupported(node, "a dependent result of a member of an indexed trait");
                }
                args.to_vec()
            }
            c::Callee::Fn { .. } => vec![],
        };
        types.extend(f.types.iter().cloned());
        if types.len() != names.len() || f.indices.len() != generic.len() {
            return unsupported(node, "a generic call with a dependent result");
        }
        let types: Vec<(c::Name, c::Ty)> = names.iter().map(c::Name::from).zip(types).collect();
        // An index that reads a local, as `f<{x}>(..)` does, is named before
        // the call like the arguments below: the type of the result's place
        // is read after it (`logic.capture`).
        let mut values: Vec<(String, c::Tm)> = vec![];
        for (x, index) in generic.into_iter().zip(f.indices.iter().copied()) {
            let read = !index.holes(self.st).is_empty() && ret.any_name(self.st, &|y| y == x);
            let index = if read {
                let index = self.capture_now(&c::tree::tree(self.st, index), node)?;
                self.id(&index)
            } else {
                index
            };
            values.push((x, index));
        }
        // a type parameter given another one stands for it in the terms
        // too: its snapshot type, model type, model function, layout and
        // exact type, and, for a trait member's `Self`, its witness of the trait
        // (`Kernel.typeTerms`). A const parameter stands for its argument.
        for (a, t) in &types {
            if let c::Ty::Const { arg } = t {
                let terms = logic::const_terms(self.tys.env.pointer_width, arg);
                for (x, v) in logic::const_vars(a).into_iter().zip(terms) {
                    values.push((x, self.id(&v)));
                }
                continue;
            }
            let c::Ty::Param { name: q } = t else {
                continue;
            };
            let of = |x| logic::type_vars(x).into_iter();
            let mut renamed: Vec<(String, String)> = of(a).zip(of(q)).collect();
            if let c::Callee::Member { r#trait, .. } = &f.callee
                && a == "Self"
            {
                renamed.push((
                    c::kernel::dict_name(a, r#trait),
                    c::kernel::dict_name(q, r#trait),
                ));
            }
            // and so do its associated types
            let of_assoc = std::cell::RefCell::new(std::collections::BTreeSet::new());
            let prefix = format!("{a}::");
            ret.any_name(self.st, &|x| {
                if let Some(rest) = x.strip_prefix(&prefix) {
                    of_assoc.borrow_mut().insert(rest.to_string());
                }
                false
            });
            for rest in of_assoc.into_inner() {
                let x = format!("{prefix}{rest}");
                if renamed.iter().all(|(known, _)| *known != x) {
                    renamed.push((x, format!("{q}::{rest}")));
                }
            }
            for (x, y) in renamed {
                let v = self.id(&c::TmTree::Var { x: y });
                values.push((x, v));
            }
        }
        // the terms of the other types, where the result names them
        let logical = |a: &str, x: &str| {
            (x.strip_prefix(a)).is_some_and(|rest| rest.is_empty() || rest.starts_with("::"))
        };
        let declared = ret.subst(self.st, &types, &values);
        let named = |x: &str| {
            (types.iter()).any(|(a, t)| !matches!(t, c::Ty::Param { .. }) && logical(a, x))
        };
        if declared.any_name(self.st, &named) {
            let (at, impls) = self.dependent_arguments(callee);
            for (x, v) in (self.tys).type_values(node, (&names, &bounds), &at, impls)? {
                if values.iter().all(|(y, _)| *y != x) {
                    values.push((x, self.id(&v)));
                }
            }
        }
        for (x, a) in params.iter().zip(args) {
            let snapshot = match a {
                c::Arg::Val { o } => self.integer_snapshot(o),
                c::Arg::Shr { p } | c::Arg::Mut { p } => self.place_snapshot(p),
                _ => None,
            };
            let Some(v) = snapshot else {
                return unsupported(node, "an argument a dependent result names");
            };
            // the argument's content here, named before the call, as the
            // type of the result's place is read after it
            // (`logic.capture`)
            let v = self.capture_now(&v, node)?;
            values.push((x.clone(), self.id(&v)));
        }
        for (x, bound) in results.iter().zip(self.fresh_results.clone()) {
            let v = self.id(&c::TmTree::Var { x: bound });
            values.push((x.clone(), v));
        }
        Ok(ret.subst(self.st, &types, &values))
    }

    /// The tuple literal `es` at the tuple type `ty`, whose components may
    /// be logical (`types.tuple.dependent`): the run-time components'
    /// operands in order, and the logical ones' terms, `_` a hole that
    /// search fills at the component's type with the earlier values.
    fn dependent_tuple(&mut self, node: t::NodeId, es: &[t::Expr], ty: c::Ty) -> R<c::RVal> {
        let c::Ty::Tuple { elems: tys, .. } = &ty else {
            return unsupported(node, "a tuple at another type");
        };
        if tys.len() != es.len() {
            return unsupported(node, "a tuple at a type with another number of parts");
        }
        let last = es.iter().rposition(|v| v.may_emit()).unwrap_or(0);
        let mut elems = vec![];
        let mut logical = vec![];
        for (i, (v, u)) in es.iter().zip(tys).enumerate() {
            if matches!(u, c::Ty::Logical { .. }) {
                logical.push(self.logic_part(v)?);
            } else {
                elems.push(self.operand_before(v, i < last)?);
            }
        }
        Ok(c::RVal::Tuple {
            elems,
            ty: Some(ty),
            logical,
        })
    }

    /// The right-hand side that computes `e`.
    fn rval(&mut self, e: &t::Expr) -> R<c::RVal> {
        self.rval_with_result(e, None)
    }

    fn rval_with_result(&mut self, e: &t::Expr, result: Option<results::Output>) -> R<c::RVal> {
        use t::ExprKind as K;
        Ok(match &e.kind {
            K::Lit(_) | K::ConstParam(_) | K::Use { .. } | K::FreshField { .. } | K::FnItem(_) => {
                c::RVal::Use {
                    o: self.operand(e)?,
                }
            }
            K::Tuple(es) => c::RVal::Tuple {
                elems: self.operands(es)?,
                ty: None,
                logical: vec![],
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
            // Core's [o; n] copies o. A nullary union constructor
            // captures nothing, so build each element separately instead
            // of copying a slot that could carry a linear value.
            K::Repeat {
                value,
                len: t::LenKey::Lit(n),
            } if matches!(&value.kind, K::Variant { fields, .. } if fields.is_empty())
                && let elem = self.ty(value)?
                && self.is_union(&elem)
                && !self.copy(&elem) =>
            {
                let elems = (0..*n).map(|_| self.operand(value)).collect::<R<_>>()?;
                c::RVal::Array { elem, elems }
            }
            K::Repeat { value, len } => c::RVal::Repeated {
                o: self.operand(value)?,
                n: logic::core_len(len),
            },
            K::Struct { fields, base } => {
                if base.is_some() {
                    return unsupported(e.node, "struct update syntax");
                }
                let ty = self.ty(e)?;
                let c::Ty::Named { name, .. } = &ty else {
                    return unsupported(e.node, "a struct of this type");
                };
                let Some(decl) = self.tys.env.structs.get(&**name) else {
                    return unsupported(e.node, "a struct of this type");
                };
                // Evaluate in source order. Core takes the resulting
                // operands in declaration order (core.syntax.rvalues).
                // Logical fields emit no statements. In particular, reading
                // a captured model cannot require spilling a slice descriptor
                // to a temporary of its logical pointer type.
                let last = fields
                    .iter()
                    .rposition(|(name, e)| {
                        e.may_emit() && decl.fields.iter().any(|(f, logical)| f == name && !logical)
                    })
                    .unwrap_or(0);
                let mut runtime = vec![];
                let mut logical = vec![];
                if fields.len() != decl.fields.len() {
                    return unsupported(e.node, "a struct with a field left out");
                }
                for (i, (f, v)) in fields.iter().enumerate() {
                    let Some((index, (_, is_logical))) =
                        decl.fields.iter().enumerate().find(|(_, (g, _))| g == f)
                    else {
                        return unsupported(e.node, "an unknown field");
                    };
                    if *is_logical {
                        logical.push((index, (f.clone(), self.logic_part(v)?)));
                    } else {
                        runtime.push((index, (f.clone(), self.operand_before(v, i < last)?)));
                    }
                }
                runtime.sort_unstable_by_key(|(index, _)| *index);
                logical.sort_unstable_by_key(|(index, _)| *index);
                c::RVal::Struct {
                    ty,
                    fields: runtime.into_iter().map(|(_, field)| field).collect(),
                    logical: logical.into_iter().map(|(_, field)| field).collect(),
                }
            }
            // `core.any.construct`
            K::AnyMk {
                witnesses,
                impls,
                value,
            } => {
                let ty = self.ty(e)?;
                let c::Ty::Any { binders, .. } = &ty else {
                    return unsupported(e.node, "construction without a trait value type");
                };
                let tys = Types {
                    runtime_scope: &self.scope,
                    ..self.tys
                };
                let witnesses = tys.tys(self.st, e.node, witnesses)?;
                if witnesses.len() != binders.len()
                    || impls.len() != binders.iter().map(|b| b.0.len()).sum::<usize>()
                {
                    return unsupported(e.node, "trait value witnesses or evidence missing");
                }
                // Core checks each implementation at the receiver and
                // the trait arguments instantiated with all witnesses.
                let mut evidence = Vec::with_capacity(impls.len());
                for (w, binder) in witnesses.iter().zip(binders) {
                    for bound in c::any::bounds_at(self.st, &witnesses, &[], &binder.0) {
                        let mut at = vec![w.clone()];
                        at.extend(bound.args);
                        evidence.push(tys.evidence(
                            self.st,
                            e.node,
                            &impls[evidence.len()],
                            &at,
                            &[],
                        )?);
                    }
                }
                c::RVal::AnyMk {
                    ty,
                    witnesses,
                    logical: vec![],
                    evidence,
                    o: self.operand(value)?,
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
            K::Deref(_) => {
                let o = self.read_held(e, t::UseMode::Copy, e)?;
                c::RVal::Use { o }
            }
            K::Call { callee, .. }
                if self
                    .tys
                    .env
                    .accessors
                    .contains(self.tys.path(callee.item).as_str()) =>
            {
                let o = self.read_held(e, t::UseMode::Copy, e)?;
                c::RVal::Use { o }
            }
            K::Call {
                callee,
                args,
                needs,
            } => {
                let held = self.holds.len();
                let mut indices = self.call_indices(e.node, callee, args, needs)?;
                // Capture only indices read from owners about to open.
                // Unrelated arguments keep their usual evaluation point.
                if !indices.is_empty() {
                    let owners: Vec<_> = args
                        .iter()
                        .filter_map(Self::moved_field_root)
                        .map(|x| self.local(x))
                        .collect();
                    if !owners.is_empty() {
                        // All of a record's indices read the same snapshot.
                        let mut captured = BTreeMap::new();
                        for index in &mut indices {
                            let mut reads = vec![];
                            collect_now(index, &mut reads);
                            for (id, x) in reads {
                                if owners.contains(&x) && !captured.contains_key(&x) {
                                    let now = c::TmTree::Now { id, x: x.clone() };
                                    captured.insert(x, self.capture_now(&now, e.node)?);
                                }
                            }
                            *index = map_now(index, &mut |_, x| captured.get(x).cloned());
                        }
                    }
                }
                let f = self.target_at(e.node, callee, indices)?;
                // proof arguments first, as the callee's `needs` entries
                let evidence = |a: &t::Expr| t::is_evidence(&self.tys.d.tys, a.ty);
                // a proof argument sees the state where it is written: one
                // that a later argument may change is proved before that
                // argument runs, after the ones before it
                let positions: Vec<usize> = args
                    .iter()
                    .enumerate()
                    .filter(|(_, a)| evidence(a))
                    .map(|(i, _)| args[..i].iter().filter(|b| !evidence(b)).count())
                    .collect();
                let (proofs, args): (Vec<&t::Expr>, Vec<&t::Expr>) =
                    args.iter().partition(|a| evidence(a));
                let mut largs = vec![];
                let mut early: Vec<(usize, String, c::TmTree, c::TmTree)> = vec![];
                let target = self.tys.path(callee.item);
                for (i, a) in proofs.into_iter().enumerate() {
                    let (value, openings) = self.logic_with_openings(a)?;
                    let value = self
                        .tys
                        .proof_patterns(&target)
                        .and_then(|(_, props)| props.get(i))
                        .and_then(|expected| {
                            openings
                                .iter()
                                .find_map(|o| o.fold_argument(expected, &value))
                        })
                        .unwrap_or(value);
                    let at = positions[i];
                    if args[at..].iter().any(|b| b.may_emit())
                        && let t::Ty::Proof(p) = self.tys.d.ty(a.ty)
                        && !matches!(self.tys.d.term(*p).kind, t::ExprKind::Hole)
                    {
                        let prop = self.logic_term(self.tys.d.term(*p))?;
                        let x = self.fresh("arg");
                        largs.push(c::LArg::Term {
                            t: self.id(&c::TmTree::Var { x: x.clone() }),
                        });
                        early.push((at, x, prop, value));
                        continue;
                    }
                    largs.push(c::LArg::Term { t: self.id(&value) });
                }
                // The pattern belongs to this call. Claim its result
                // names before a nested argument call can consume them.
                let results = mem::take(&mut self.call_results);
                // Evaluate arguments before choosing implicit permissions.
                // A nested call may consume or produce one.
                let args = [args, passed(needs)].concat();
                let mut args = self.args_with(&args, &mut |fx, i| {
                    for (at, x, prop, value) in &early {
                        if *at == i {
                            fx.let_fact(x.clone(), prop, value);
                        }
                    }
                    Ok(())
                })?;
                let entries = self.value_args(e.node, &mut args, needs)?;
                args.extend(entries);
                largs.extend(self.entries(e.node, needs, false)?);
                let counts = self.tys.gives_count(&target);
                if !results.is_empty() && results.len() != counts.results {
                    return unsupported(e.node, "a call's logical results bound to other parts");
                }
                let mut binds: Vec<_> = results
                    .iter()
                    .map(|x| match x {
                        Some(x) => self.local(*x),
                        None => self.fresh("result"),
                    })
                    .collect();
                self.contract.extend(results.into_iter().flatten());
                while binds.len() < counts.results {
                    binds.push(self.fresh("result"));
                }
                // the names this call binds its logical results to, for a
                // return of the call's result as this function's
                self.fresh_results = binds.clone();
                if counts.results > 0 {
                    self.fresh_call = Some((f.clone(), args.clone()));
                }
                let first = binds.len();
                binds.extend((0..counts.immediate).map(|_| self.fresh("given")));
                // the values `gives` returns are parts of the call's result,
                // not Core `gives` (`fn.contract.entries`)
                let mut values: Vec<&t::Give> = vec![];
                let mut value_slots = vec![];
                for (slot, g) in &callee.outputs {
                    if self.tys.value_entry(g.ty) {
                        values.push(g);
                        value_slots.push(first + *slot);
                    } else if matches!(self.tys.d.ty(g.ty), t::Ty::Proof(_)) {
                        // Bind before removing value slots, while positions
                        // still match the source contract.
                        let Some(name) = binds.get_mut(first + *slot) else {
                            return unsupported(
                                e.node,
                                "a proof outside the immediate call outputs",
                            );
                        };
                        *name = self.local(g.local);
                        self.contract.push(g.local);
                        self.give_proof(g.local);
                    }
                }
                value_slots.sort_unstable();
                for slot in value_slots.into_iter().rev() {
                    if slot < binds.len() {
                        binds.remove(slot);
                    }
                }
                self.bind_checked_output(e.node, result, &mut binds)?;
                let apart = (0..apart_pairs(&args))
                    .map(|_| {
                        let id = self.next_id;
                        self.next_id += 1;
                        self.id(&c::TmTree::Hole { id })
                    })
                    .collect();
                // The result need not mention the witness. Keep the public
                // argument bundle beside each postcondition until Core
                // supplies the actual argument and post-state snapshots.
                // The same holds of a condition that a hole here proves.
                let conditions = largs.iter().filter_map(|c::LArg::Term { t }| {
                    c::terms::hole(self.st, *t).map(c::check::condition_name)
                });
                let stated: Vec<_> = binds.iter().cloned().chain(conditions).collect();
                if !self.opaque_parameters.is_empty()
                    && !stated.is_empty()
                    && let Some(source) = self.source_use(e.node)
                {
                    let source = source.clone();
                    for (slot, public) in self.public_slots(&f, callee, source) {
                        let args = self.tys.type_arg_terms(e.node, public)?;
                        for bind in &stated {
                            let key = format!("$opaque.call.{bind}.{slot}");
                            let binders = logic::type_var_binders(self.tys.env.pointer_width, &key);
                            for ((name, ty), arg) in binders.into_iter().zip(&args) {
                                self.let_fact(name, &ty, arg);
                            }
                        }
                    }
                }
                let call = c::RVal::Call {
                    f,
                    args,
                    largs,
                    binds,
                    apart,
                };
                let call = if values.is_empty() {
                    call
                } else {
                    self.split_value_gives(e, call, &values)?
                };
                // a call that does not return has nothing after it
                if self.holds.len() > held && self.tys.d.ty(e.ty) != &t::Ty::Never {
                    self.release_after(e, call, held)?
                } else {
                    call
                }
            }
            K::Prim { op, args, proof } => {
                let ins = args.iter().map(|a| self.ty(a)).collect::<R<Vec<_>>>()?;
                let ret = self.ty(e)?;
                let Some(prim) = prim_sig(self.st, *op, &ins, &ret) else {
                    return unsupported(e.node, "this operator on these operands");
                };
                self.prim_call(prim, args, proof.as_ref())?
            }
            K::Cast { value, proof } => {
                let (from, to) = (self.ty(value)?, self.ty(e)?);
                let Some(prim) = convert_sig(self.st, &from, &to) else {
                    return unsupported(e.node, "a cast between these types");
                };
                self.prim_call(prim, std::slice::from_ref(&**value), proof.as_ref())?
            }
            K::Transport { value, proofs } => self.transport(e, value, proofs)?,
            K::CallPtr {
                f,
                args,
                needs,
                outputs,
            } => {
                let args: Vec<&t::Expr> = args.iter().chain(passed(needs)).collect();
                let o = self.operand_before(f, args.iter().any(|a| a.may_emit()))?;
                let mut args = self.args(&args)?;
                let entries = self.value_args(e.node, &mut args, needs)?;
                args.extend(entries);
                args.extend(self.pointer_proofs(f, needs)?);
                let call = c::RVal::CallPtr { o, args };
                if outputs.is_empty() {
                    call
                } else {
                    // this call has no logical results
                    self.fresh_results = vec![];
                    let values: Vec<_> = outputs.iter().map(|(_, g)| g).collect();
                    self.pointer_outputs(e, f, call, &values)?
                }
            }
            K::Local(_) | K::Field { .. } | K::Static(_) => {
                return unsupported(e.node, "a place read without a move or a copy");
            }
            K::Closure(_) => return unsupported(e.node, "a closure"),
            K::Using { .. } => return bug(e.node, "a `using` block read as a value"),
            K::Index { .. } | K::IndexRange { .. } => {
                return unsupported(e.node, "a place read without a move or a copy");
            }
            // the length of a built-in array or slice place, read while the
            // accessor calls it is reached through are held
            K::Len { base } if self.holds_accessor(base) => {
                let depth = self.holds.len();
                let read = c::RVal::Len {
                    p: self.place(base)?,
                };
                let ty = self.ty(e)?;
                c::RVal::Use {
                    o: self.read_then_release(ty, read, depth),
                }
            }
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
// and bind from. An arm whose rows bind none of the payload leaves the
// value whole and tests the payload in place. Any other scrutinee is
// matched in place: `case` on the place, payload as places, bindings by
// copy.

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
    /// An owned enum matched by value, with its name and type arguments,
    /// whose bindings were provisional until this guarded match's arm won.
    /// A failed guard still has the original place.
    commit: Option<(c::Place, c::Name, c::List<c::Ty>)>,
    node: t::NodeId,
    pat: Option<&'e t::Pat>,
    guard: Option<&'e t::Expr>,
    code: ArmCode<'e>,
    fact: Option<ArmFact<'e>>,
}

/// What an arm knows of the matched value on each path to it, besides how
/// the path tested it.
#[derive(Clone)]
struct ArmFact<'e> {
    states: States,
    /// Whether the proposition holds in the arm, or its negation, as in the
    /// `else` of an `if` that tests a pattern.
    holds: bool,
    matched: Matched<'e>,
}

#[derive(Clone, Copy)]
enum States {
    /// What the proof local of a named arm states, `h: p =>`
    /// (`ops.match.named`).
    Named(t::LocalId),
    /// What a `matches!` states (`ops.matches`).
    Came(c::Tm),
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
    /// The test of a `matches!` came to what the arm's fact states: the path
    /// goes on by the join point of that side, without the pattern's bindings,
    /// which only the guard reads.
    Tested,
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
        // A sole unguarded move is an irrefutable binding. Keep the
        // arm in its lexical scope, like a let. A join around the open
        // would require a consumed payload to be whole again.
        if let [arm] = arms
            && arm.guard.is_none()
            && arm.name.is_none()
            && matches!(arm.pat.kind, t::PatKind::Any { .. })
            && !binds_alias(&arm.pat)
        {
            let scope = t::Block {
                node: arm.pat.node,
                ty: arm.body.ty,
                stmts: vec![],
                tail: None,
            };
            return self.block_with(&scope, false, |fx, _| {
                fx.let_pattern(&arm.pat, scrutinee, None, None)?;
                fx.expr_into(&arm.body, dest)
            });
        }
        let named = |a: &t::Arm| a.name.map(|h| (States::Named(h), true));
        let states: Vec<_> = arms.iter().map(named).collect();
        self.match_stating(scrutinee, arms, &states, dest)
    }

    /// A `match` whose arms know what `states` says: that their pattern
    /// matches, or, where that does not hold, that the first arm's does not.
    fn match_stating(
        &mut self,
        scrutinee: &t::Expr,
        arms: &[t::Arm],
        states: &[Option<(States, bool)>],
        dest: Dest,
    ) -> R<()> {
        let held = self.holds.len();
        let (place, by_value) = self.matched(scrutinee)?;
        // A place an accessor yields is held for the whole match, the
        // smallest statement that uses it (`elab.accessor-extent`), and
        // released before each exit from the arms as an alias's is.
        let named: Vec<String> = self.holds.drain(held..).collect();
        for h in &named {
            if self.tuples.contains(h) {
                self.seg.flow.open.insert(h.clone(), Opened::new());
            } else {
                self.seg.flow.whole.insert(h.clone());
            }
        }
        // at the enclosing block's level: an arm's own scope ends inside it
        let level = self.level;
        self.alias_holds
            .extend(named.iter().map(|h| (level, h.clone())));
        let r = self.match_held(place, by_value, scrutinee, arms, states, dest);
        self.alias_holds.retain(|(_, h)| !named.contains(h));
        r?;
        if !self.ended() {
            for h in named.into_iter().rev() {
                self.seg.flow.whole.remove(&h);
                self.seg.flow.open.remove(&h);
                self.release_hold(h);
            }
        }
        Ok(())
    }

    /// [`Self::match_stating`] once the scrutinee is a place.
    fn match_held(
        &mut self,
        place: c::Place,
        by_value: bool,
        scrutinee: &t::Expr,
        arms: &[t::Arm],
        states: &[Option<(States, bool)>],
        dest: Dest,
    ) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        self.matched_types(&place, arms.iter().map(|a| &a.pat))?;
        if arms.is_empty() {
            let h = self.fresh("case");
            let stmt = if by_value {
                c::Stmt::Case {
                    o: c::Operand::Move { p: place },
                    h,
                    arms: vec![],
                }
            } else {
                c::Stmt::CasePlace {
                    exclusive: false,
                    p: place,
                    h,
                    arms: vec![],
                }
            };
            self.end_with(stmt, vec![]);
            return Ok(());
        }
        // A guarded match by value moves nothing until an arm wins
        // (`values.match.move`): the tree tests the owned place, each
        // guard reads its bindings in place, and the winning leaf commits,
        // so a failed guard still passes the whole value on. So does a
        // match where one arm binds a part another arm tests inside, whose
        // test must not move that part. A Copy value is simply copied at
        // each binding.
        let mut commit = None;
        if by_value
            && (arms.iter().any(|a| a.guard.is_some()) || binds_above_a_test(arms))
            && matches!(&place, c::Place::Loc { x } if self.owned.contains_key(x))
            && let ty @ c::Ty::Named { .. } = self.ty(scrutinee)?
            && !self.copy(&ty)
            && !self.kept_whole(&place, &ty)
            && let c::Ty::Named { name, args, .. } = ty
            && declared(&self.tys.env.adts.1, &name).is_some()
        {
            commit = Some((place.clone(), name, args));
        }
        let by_value = by_value && commit.is_none();
        // Where some arm moves the value, an arm that tests inside it
        // moves it too, binding names or not; an arm that is only `_` or
        // a name leaves it whole (`values.match.move`).
        let moves = arms.iter().any(|a| !pat_locals(&a.pat).is_empty());
        let refs: Vec<ArmRef> = arms
            .iter()
            .zip(states)
            .enumerate()
            .map(|(i, (a, states))| ArmRef {
                commit: commit.clone().filter(|_| {
                    !pat_locals(&a.pat).is_empty()
                        || moves
                            && !matches!(a.pat.kind, t::PatKind::Wild | t::PatKind::Bind { .. })
                }),
                node: a.pat.node,
                pat: Some(&a.pat),
                guard: a.guard.as_ref(),
                code: ArmCode::Expr(&a.body),
                fact: states.map(|(states, holds)| {
                    let of = if holds { i } else { 0 };
                    ArmFact {
                        states,
                        holds,
                        matched: self.matched_value(&arms[of].pat, of, &place),
                    }
                }),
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
    fn if_matches(
        &mut self,
        cond: &t::Expr,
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
        let t::ExprKind::Matches {
            scrutinee,
            pat,
            guard,
        } = &cond.kind
        else {
            return unsupported(cond.node, "this test of a pattern");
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
                guard: guard.as_deref().cloned(),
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
        let states = match name {
            Some(h) => Some(States::Named(h)),
            None => self.stated(cond).map(States::Came),
        };
        let states = [true, false].map(|holds| Some((states?, holds)));
        self.match_stating(scrutinee, &arms, &states, dest)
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
            K::Borrow { mode, place } => {
                // Test access once, before branching. The arm's bindings
                // acquire their own holds. With no bindings the whole place
                // is immediately available for assignment (values.match.assign).
                let (p, _) = self.matched(place)?;
                let x = self.fresh(&HELD[1..]);
                self.push(Frame::Hold {
                    x: x.clone(),
                    exclusive: *mode == t::Mode::Mut,
                    p: self.covering(&p).map_or_else(|| p.clone(), |c| c.array),
                });
                self.release_hold(x);
                (p, false)
            }
            // An owned `!Discard` struct or enum taken apart by a pattern
            // is taken apart by value, which consumes it, even where its
            // parts are Copy (`values.open.owned`, `values.match.move`).
            K::Local(x)
                if self.linear_adt(&scrutinee.ty)
                    && self.owned.contains_key(&self.names[x.0 as usize]) =>
            {
                (self.place(scrutinee)?, true)
            }
            // The `self` of an enum's own `drop` gives its payload up
            // (`values.drop.fields`).
            K::Local(x)
                if self.drop_self.as_ref() == Some(&self.names[x.0 as usize])
                    && self.enum_adt(&scrutinee.ty) =>
            {
                (self.place(scrutinee)?, true)
            }
            K::Local(_) | K::Field { .. } | K::Deref(_) | K::Static(_) | K::Lit(t::Lit::Str(_)) => {
                (self.place(scrutinee)?, false)
            }
            // A slice borrow is a place. Hold evaluates both endpoints
            // when it creates the slice, before either local can change.
            K::IndexRange { .. } => (self.place(scrutinee)?, false),
            // an element: its index is read once, where it is matched or
            // bound, so a later write to the index's local does not move a
            // binding by reference (`values.alias`)
            K::Index { index, .. } => {
                let place = self.place(scrutinee)?;
                let ty = self.ty(index)?;
                let place = self.frozen_index(place, ty);
                self.note_element(scrutinee, &place)?;
                (place, false)
            }
            // the places an accessor call yields (`values.alias.tuple`)
            K::Call { callee, .. }
                if self
                    .tys
                    .env
                    .accessors
                    .contains(self.tys.path(callee.item).as_str()) =>
            {
                (self.place(scrutinee)?, false)
            }
            K::Use {
                mode: t::UseMode::Copy,
                place,
            } => (self.place(place)?, false),
            // a local this body owns is matched by value; a borrowed
            // parameter names a place it does not own, so a pattern on it
            // is matched there and its bindings borrow, as in a `match`
            // on it (`ops.pat.modes`, owner decision 9)
            K::Use {
                mode: t::UseMode::Move,
                place,
            } if let K::Local(x) = &place.kind => {
                let owned = self.owned.contains_key(&self.names[x.0 as usize]);
                // The pattern consumes the source even when its hidden
                // representation is Copy. Materialize the move just as for
                // any other by-value expression, before splitting the pattern.
                // Proof-bearing tuples are opened at their declaration:
                // the expression alone has no proposition to reconstruct.
                if !self.tys.has_proof(scrutinee.ty)
                    && !matches!(self.tys.d.ty(scrutinee.ty), t::Ty::Tuple(_))
                    && !matches!(self.tys.d.ty(scrutinee.ty), t::Ty::Adt {path,..}
                        if declared(&self.tys.env.adts.0, self.tys.d.path_of(*path)).is_some())
                    && self
                        .owned
                        .get(&self.names[x.0 as usize])
                        .is_some_and(|ty| self.copy(ty))
                {
                    let x = self.fresh("t");
                    let node = scrutinee.node;
                    self.declare_with(&x, (node, scrutinee.ty), scrutinee, node)?;
                    (c::Place::Loc { x }, true)
                } else {
                    (self.place(place)?, owned)
                }
            }
            K::Call { .. } if self.dependent_call(scrutinee) => {
                match self.dependent_call_temp(scrutinee)? {
                    Some(p) => (p, true),
                    // the call does not return: nothing is matched
                    None => (
                        c::Place::Loc {
                            x: self.temp(c::Ty::Never),
                        },
                        true,
                    ),
                }
            }
            _ => {
                let x = self.fresh("t");
                let node = scrutinee.node;
                self.declare_with(&x, (node, scrutinee.ty), scrutinee, node)?;
                (c::Place::Loc { x }, true)
            }
        })
    }

    /// The decision tree for `rows`, the code each arm runs, and the code
    /// after them.
    fn match_rows<'e>(&mut self, rows: Vec<Row<'e>>, arms: &[ArmRef<'e>], dest: Dest) -> R<()> {
        let rows = self.normalize(rows)?;
        // Open a shared column before the result join. The guard and all
        // alternatives must see the same opened value at the join.
        let opens = rows.len() > 1
            && rows.iter().all(|r| {
                r.cols
                    .first()
                    .is_some_and(|c| matches!(c.pat.kind, t::PatKind::Any { .. }))
            });
        let rows = self.hoist(rows, opens)?;
        let leaves = self.count_leaves(rows.clone(), arms)?;
        // an arm's code runs inside the `open` of its trait value
        // patterns only when one path reaches it
        if let Some(a) = arms
            .iter()
            .zip(&leaves)
            .find(|(a, n)| **n > 1 && a.pat.is_some_and(has_any))
        {
            return unsupported(
                a.0.node,
                "a trait value pattern in an arm that more than one path reaches",
            );
        }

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
            // (as `conditions` copies such a branch)
            let copied = a.guard.is_none()
                && a.fact.is_none()
                && matches!(a.code, ArmCode::Expr(e) if plain_expr(e));
            // Each arm with path holds has its own lexical roots. The
            // body must live inside those holds even for an or-pattern.
            let borrowed = matches!(a.code, ArmCode::Expr(_)) && a.pat.is_some_and(binds_alias);
            if leaves[i] > 1 && !copied && !borrowed {
                for x in a.pat.map(pat_locals).unwrap_or_default() {
                    let ty = self.binder_ty(a.node, x)?;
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
            // The tree, on a path of its own that ends in jumps.
            let tree = fx.path_from(inner.clone(), |fx| {
                let rows = rows.clone();
                fx.tree(rows, arms, &exits, &end, inner_depth, &dest, &mut arrivals)
            })?;

            // Each arm's join point: its body, then the end.
            let mut rest = tree;
            for (i, exit) in exits.iter().enumerate().rev() {
                let ArmExit::Join(j) = exit else { continue };
                let entries: Vec<Flow> = arrivals
                    .iter()
                    .filter(|(a, _)| a == j)
                    .map(|(_, f)| f.clone())
                    .collect();
                let params = match arms[i].fact.as_ref().map(|f| (f.states, f.holds)) {
                    Some((States::Named(h), holds)) => {
                        fx.named_params(Some((h, holds)), arms[i].node)?
                    }
                    Some((States::Came(prop), holds)) => {
                        let prop = match holds {
                            true => prop,
                            false => conditions::not(fx.st, prop),
                        };
                        let r#type = fx.read_again(prop);
                        vec![(fx.fresh("came"), c::LogicalTy::Ty { r#type })]
                    }
                    None => vec![],
                };
                let j = j.clone();
                rest = fx.join_path(j, &inner.scope, &entries, params, rest, |fx| {
                    let at = mem::replace(&mut fx.at, arms[i].node);
                    let code = &arms[i].code;
                    fx.arm_code(code, inner_depth, depth, &end, &dest, &mut arrivals)?;
                    fx.at = at;
                    Ok(())
                })?;
            }
            let ends: Vec<Flow> = arrivals
                .iter()
                .filter(|(a, _)| *a == end)
                .map(|(_, f)| f.clone())
                .collect();
            Ok((rest, ends))
        });
        self.match_depths.pop();
        let (mut rest, ends) = r?;
        for (x, ty) in shared.into_iter().rev() {
            rest.0 = c::Stmt::Var {
                x,
                ty,
                rest: Box::new(rest.0),
            };
        }
        self.seg.flow = inner;
        if ends.is_empty() {
            self.seg.tail = Some(rest);
            return Ok(());
        }
        self.join(end, &base.scope, &ends, rest)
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
            ArmCode::Bound | ArmCode::Tested => {
                unsupported(self.at, "a pattern that is matched inline")
            }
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
        let (rest, ends) = self.with_drops(&end, &base.scope, |fx| {
            let ce = ChainEnd::If {
                then,
                dest: dest.clone(),
                end: end.clone(),
                els: je.clone(),
                depth,
                name,
            };
            let ((chain, mut arrivals), entries) = fx.with_drops(&je, &base.scope, |fx| {
                let mut arrivals = vec![];
                let chain = fx.path(|fx| fx.condition_chain(links, &ce, &mut arrivals))?;
                let entries: Vec<Flow> = arrivals
                    .iter()
                    .filter(|(a, _)| *a == je)
                    .map(|(_, f)| f.clone())
                    .collect();
                Ok(((chain, arrivals), entries))
            })?;
            let rest = if entries.is_empty() {
                chain
            } else {
                let (scope, je) = (&base.scope, je.clone());
                fx.join_path(je, scope, &entries, vec![], chain, |fx| {
                    match els {
                        Some(e) => fx.expr_into(e, dest.clone())?,
                        None => fx.unit_into(dest.clone()),
                    }
                    fx.leave_to(depth, depth, &end, &mut arrivals)
                })?
            };
            let ends: Vec<Flow> = arrivals
                .iter()
                .filter(|(a, _)| *a == end)
                .map(|(_, f)| f.clone())
                .collect();
            Ok((rest, ends))
        })?;
        if ends.is_empty() {
            self.seg.tail = Some(rest);
            return Ok(());
        }
        self.join(end, &base.scope, &ends, rest)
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
                        self.named_fact(*h, then.node, true, None)?;
                    }
                    self.block(then, dest.clone())?;
                    self.leave_scope(self.level)?;
                    self.leave_to(*depth, *depth, end, arrivals)
                }
                ChainEnd::While { body, i, name, .. } => {
                    if let Some(h) = name {
                        self.named_fact(*h, body.node, true, None)?;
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
                self.test_link(cond, name, &mut |fx| fx.chain_fail(ce, arrivals))?;
                self.chain(rest, ce, arrivals)
            }
            t::Link::Let { pat, value } => {
                let (place, by_value) = self.matched(value)?;
                if self.ended() {
                    return Ok(());
                }
                self.matched_types(&place, [pat])?;
                let arms = [
                    ArmRef {
                        commit: None,
                        node: pat.node,
                        pat: Some(pat),
                        guard: None,
                        code: ArmCode::Chain(rest, ce.clone()),
                        fact: None,
                    },
                    ArmRef {
                        commit: None,
                        node: pat.node,
                        pat: None,
                        guard: None,
                        code: ArmCode::Fail(ce.clone()),
                        fact: None,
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
                self.declare_joined(pat)?;
                let scope = self.seg.flow.scope.clone();
                let depth = scope.len();
                let jc = self.fresh("j");
                let exits = [ArmExit::Join(jc.clone()), ArmExit::Inline];
                let mut here = vec![];
                let tree = self.path(|fx| {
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
                self.join(jc, &scope, &entries, tree)?;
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
                self.leave_scope(self.level)?;
                self.end_to(*depth)?;
                self.drop_doomed(els)?;
                self.end_to(*depth)?;
                arrivals.push((els.clone(), self.seg.flow.clone()));
                let jump = self.jump(els.clone());
                self.end_with(jump, vec![]);
            }
            ChainEnd::While {
                i,
                els,
                else_entries,
                ..
            } => {
                // the name of `while h: let ..` is the body's alone
                self.leave_scope(self.level)?;
                let outer = self
                    .alias_holds
                    .partition_point(|(level, _)| *level < self.level);
                let ended = self.alias_holds.split_off(outer);
                let result = self.false_exit(*i, *els, else_entries);
                self.alias_holds.extend(ended);
                result?;
            }
        }
        Ok(())
    }

    fn hold_place(&mut self, place: c::Place, exclusive: bool) -> String {
        // Releasing an exclusive path writes its final snapshot back to
        // the parent, even on a link that fails before the first write.
        let x = self.fresh(&HELD[1..]);
        if exclusive && let Some(parent) = root(&place) {
            let parent = parent.to_string();
            self.wrote(&place);
            self.exclusive.insert(x.clone(), vec![parent]);
        }
        self.held_from.insert(
            x.clone(),
            root(&place).map(str::to_string).into_iter().collect(),
        );
        self.push(Frame::Hold {
            x: x.clone(),
            exclusive,
            p: place,
        });
        x
    }

    /// Hold `place` under a name, and the place that name stands for: a
    /// range that covers an array holds the array, and stands for the
    /// range of the held name that covers it (`core.check.alias`).
    fn hold_view(&mut self, place: c::Place, exclusive: bool) -> (String, c::Place) {
        let Some(covering) = self.covering(&place) else {
            let x = self.hold_place(place, exclusive);
            return (x.clone(), c::Place::Loc { x });
        };
        // the bound lives as long as the alias
        if let c::Operand::Copy {
            p: c::Place::Loc { x },
        } = &covering.hi
            && is_temp(x)
        {
            self.alias_temps.insert(x.clone());
        }
        let x = self.hold_place(covering.array.clone(), exclusive);
        let covering = Covering {
            array: c::Place::Loc { x: x.clone() },
            ..covering
        };
        let place = c::Place::Range {
            p: Box::new(covering.array.clone()),
            lo: Box::new(self.index_constant(0)),
            hi: Box::new(covering.hi.clone()),
            proof: self.id(&c::tree::nat(0)),
        };
        self.covering.push(covering);
        (x, place)
    }

    fn hold_path(&mut self, local: t::LocalId, place: c::Place, exclusive: bool) -> String {
        let (x, place) = self.hold_view(place, exclusive);
        self.aliases.insert(local, place);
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
        self.bind_pattern(pat, place, by_value, init.ty, els, name)
    }

    /// Bind `pat` to the place `place` of type `ty`, as `let` does: taken
    /// apart by value where `by_value`.
    fn bind_pattern(
        &mut self,
        pat: &t::Pat,
        place: c::Place,
        by_value: bool,
        ty: t::TyId,
        els: Option<&t::Block>,
        name: Option<t::LocalId>,
    ) -> R<()> {
        if self.ended() {
            return Ok(());
        }
        self.matched_types(&place, [pat])?;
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
        let depth = self.seg.flow.scope.len();
        let jk = self.fresh("j");
        let matched = self.matched_value(pat, 0, &place);
        let mut arms = vec![ArmRef {
            commit: None,
            node: pat.node,
            pat: Some(pat),
            guard: None,
            code: ArmCode::Bound,
            fact: name.map(|h| ArmFact {
                states: States::Named(h),
                holds: true,
                matched,
            }),
        }];
        let mut rows = vec![Row {
            cols: vec![Col {
                place,
                by_value,
                ty,
                pat,
                known: None,
                copied: false,
            }],
            binds: vec![],
            arm: 0,
        }];
        if let Some(b) = els {
            arms.push(ArmRef {
                commit: None,
                node: b.node,
                pat: None,
                guard: None,
                code: ArmCode::Diverge(b),
                fact: None,
            });
            rows.push(Row {
                cols: vec![],
                binds: vec![],
                arm: 1,
            });
        }
        let rows = self.normalize(rows)?;
        // the trait values the pattern takes apart stay open for the
        // bindings' scope: those it cannot open on every path are not
        // taken apart here
        let rows = self.hoist(rows, true)?;
        if let Some(c) = rows.iter().flat_map(|r| &r.cols).find(|c| has_any(c.pat)) {
            return unsupported(
                c.pat.node,
                "a trait value pattern in `let` under a pattern that may not match",
            );
        }
        // Product decomposition may leave no test at all. A jump here
        // would discard facts and owned permissions even though control
        // never splits. Keep these bindings in the current continuation.
        if let [row] = rows.as_slice()
            && row.cols.is_empty()
            && name.is_none()
        {
            // each binding declared as it is made, so a later one's type
            // may name an earlier one (`types.param.index`)
            let at = mem::replace(&mut self.at, pat.node);
            self.bind_row(row, pat.node, false, true, false)?;
            self.at = at;
            self.end_temps(depth)?;
            return self.hold_bindings(pat);
        }
        self.declare_joined(pat)?;
        let scope = self.seg.flow.scope.clone();
        let depth = scope.len();
        let exits = [ArmExit::Join(jk.clone()), ArmExit::Inline];
        let mut arrivals = vec![];
        let tree = self.path(|fx| {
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
        // `h: let p = e else {..};`: each path where `p` matched passes
        // the proof that it did (`ops.match.named.let`)
        let params = self.named_params(name.map(|h| (h, true)), pat.node)?;
        self.join_with(jk, &scope, &entries, params, tree)?;
        self.hold_bindings(pat)
    }

    fn hold_bindings(&mut self, pat: &t::Pat) -> R<()> {
        // Every successful path agrees on a place for each alias. Begin
        // the holds at the common continuation, after the decision tree
        // has finished reading the scrutinee and before any use.
        for (x, mode) in pat_bindings(pat) {
            if mode != t::BindMode::ByValue {
                let Some(place) = self.aliases.get(&x).cloned() else {
                    return unsupported(pat.node, "a reference pattern without a matched place");
                };
                let ended = |x: &String| is_temp(x) && !is_hold(x) && !self.in_scope(x);
                let from = root(&place).map(str::to_string);
                if self.reached_through(from).iter().any(ended) {
                    return Err(unnamed_value(pat.node, self.tys.d.file));
                }
                let h = self.hold_path(x, place, mode == t::BindMode::ByRefMut);
                self.holds.push(h);
            }
        }
        Ok(())
    }

    /// Whether `x` is a parameter or `needs` entry the function holds by
    /// `&mut`: it lends exclusively though its binding is not `mut`.
    fn mut_param(&self, x: t::LocalId) -> bool {
        self.param_mode(x) == Some(t::Mode::Mut)
    }

    /// The parameters of this function that no statement has written yet.
    fn entry_params(&self) -> Vec<t::LocalId> {
        let (t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f)) = &self.tys.d.kind else {
            return vec![];
        };
        f.params
            .iter()
            .map(|p| p.local)
            .filter(|&x| !self.seg.flow.written.contains(&self.names[x.0 as usize]))
            .collect()
    }

    /// The mode a parameter or `needs` entry of this function takes the
    /// local `x` in, if it is one.
    fn param_mode(&self, x: t::LocalId) -> Option<t::Mode> {
        let (t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f)) = &self.tys.d.kind else {
            return None;
        };
        f.params
            .iter()
            .find(|p| p.local == x)
            .map(|p| p.mode)
            .or_else(|| f.needs.iter().find(|q| q.local == x).map(|q| q.mode))
    }

    fn f_local_ty(&self, x: t::LocalId) -> t::TyId {
        self.locals[x.0 as usize].ty
    }

    /// A pattern's binder of a logical value that is never assigned: a
    /// proof, or a value of a logical type (`types.logical`). It names
    /// the value where it is, with `bind` (`core.check.bind`), and is not
    /// declared and written as a run-time local.
    fn logical_binder(&mut self, node: t::NodeId, x: t::LocalId) -> R<bool> {
        let id = self.f_local_ty(x);
        if t::is_evidence(&self.tys.d.tys, id) {
            return Ok(true);
        }
        if self.locals[x.0 as usize].mutable {
            return Ok(false);
        }
        Ok(self.logical_param_value(id)
            || matches!(self.binder_ty(node, x)?, c::Ty::Logical { .. }))
    }

    /// The Core type of the local `x` a pattern binds: the part of a
    /// call's declared result it stands for ([`Self::binder_tys`]), or
    /// its own.
    fn binder_ty(&mut self, node: t::NodeId, x: t::LocalId) -> R<c::Ty> {
        match self.binder_tys.get(&x) {
            Some(ty) => Ok(ty.clone()),
            None => self.body_ty(node, self.f_local_ty(x)),
        }
    }

    /// A value of a type parameter bound `Logical` (`C: Charter`): a
    /// logical value, as a parameter or a field of the type is.
    fn logical_param_value(&self, id: t::TyId) -> bool {
        matches!(self.tys.d.ty(id), t::Ty::Param(_)) && self.tys.env.logical(self.tys.d, id)
    }

    /// Declare the run-time locals of a pattern bound on more than one
    /// path, before the paths' join. A proof it binds would be named on
    /// each path alone, so is not supported there yet.
    fn declare_joined(&mut self, pat: &t::Pat) -> R<()> {
        for x in pat_locals(pat) {
            if t::is_evidence(&self.tys.d.tys, self.f_local_ty(x)) {
                return unsupported(pat.node, "a proof bound by a pattern on more than one path");
            }
            let ty = self.binder_ty(pat.node, x)?;
            self.declare(self.local(x), ty);
        }
        Ok(())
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
        // The join can only require drops of locals that predate the
        // pattern bindings, including those shared by alternative patterns.
        self.end_to(inner)?;
        self.end_to(outer)?;
        self.drop_doomed(end)?;
        // The outer drops can give permissions to this path.
        self.end_to(outer)?;
        if self.return_result(end)? {
            return Ok(());
        }
        arrivals.push((end.to_string(), self.seg.flow.clone()));
        let jump = self.jump(end.to_string());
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
                    | t::PatKind::Slice { .. }
                    | t::PatKind::Any { .. } => i += 1,
                    // a match on a proof is only in a proof, which no
                    // run-time match is (`logic.prop.match`)
                    t::PatKind::Proof { .. } => {
                        return unsupported(col.pat.node, "a pattern of a proof here");
                    }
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
                Step::Open(params) => work.push(self.expand_any(rows, &col, &params, None)?),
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
                        work.push(yes.1);
                        work.push(no.1);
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
            // the rest of the path, the arm's code included, is the body
            // of the `open`, which every exit closes
            Step::Open(params) => {
                let rows = self.expand_opened(rows, &col, &params)?;
                self.tree(rows, arms, exits, end, depth, dest, arrivals)
            }
            Step::Elems(n) => {
                let rows = self.copy_elems(rows, &col, n)?;
                self.tree(rows, arms, exits, end, depth, dest, arrivals)
            }
            Step::Compare => match self.compare_split(&rows, &col)? {
                Split::Matched(rows) => self.tree(rows, arms, exits, end, depth, dest, arrivals),
                Split::Test {
                    op,
                    value,
                    yes: (at_yes, yes),
                    no: (at_no, no),
                } => {
                    let ty = self.col_ty(&col)?;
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
                        self.prims.insert(g.clone(), sig.into());
                        let b = self.temp(c::Ty::Bool);
                        self.write(
                            c::Place::Loc { x: b.clone() },
                            c::RVal::Call {
                                f: c::Target {
                                    callee: c::Callee::Fn { g: g.into() },
                                    types: List::new(),
                                    indices: List::new(),
                                    evidence: List::new(),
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
                    let h = self.fresh("h");
                    let mut side = |fx: &mut Self, holds, known, rows| {
                        let found = Found::Number {
                            place: col.place.clone(),
                            op,
                            value,
                            holds,
                            h: h.clone(),
                            known,
                        };
                        fx.having_found(found, |fx| {
                            fx.path(|fx| fx.tree(rows, arms, exits, end, depth, dest, arrivals))
                        })
                    };
                    let pass = side(self, true, at_yes, yes)?;
                    let fail = side(self, false, at_no, no)?;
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
                let ty = self.col_ty(&col)?;
                if self.is_union(&ty) {
                    return self
                        .union_test(rows, &col, &ctors, arms, exits, end, depth, dest, arrivals);
                }
                let h = self.fresh("h");
                let is_bool = ty == c::Ty::Bool;
                let mut outs = vec![];
                let mut origins = vec![];
                // a Copy value matched by value is copied, not moved
                let copied = !is_bool && self.copy(&ty);
                let operand = if col.by_value && copied {
                    Some(c::Operand::Copy {
                        p: col.place.clone(),
                    })
                } else if col.by_value && !is_bool && !self.kept_whole(&col.place, &ty) {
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
                                // a row reads the payload where it binds a
                                // part of it now, or a pattern still to be
                                // tested inside it binds by value
                                sub.iter().any(|r| {
                                    r.binds
                                        .iter()
                                        .any(|c| binds.iter().any(|b| mentions(&c.1, b)))
                                        || r.cols.iter().any(|c| {
                                            binds.iter().any(|b| mentions(&c.place, b))
                                                && !pat_locals(c.pat).is_empty()
                                        })
                                })
                            });
                    plans.push((v, *n, binds, read));
                }
                // A plain representation may still own a linear witness.
                // Consume the empty variant too when a sibling moves it.
                let owes = matches!(&col.place, c::Place::Loc { x } if self.linear_left(x, &[]));
                let every = by_value && plans.iter().any(|p| p.3) && (owes || !self.plain(&ty));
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
                        // The payload stays part of the value, so what its
                        // patterns test is tested in place too.
                        binds.clear();
                        let kept = Col {
                            by_value: false,
                            ..col.clone()
                        };
                        self.specialize(&rows, &kept, v, n, |i| payload_place(&col.place, v, i))?
                    };
                    let mut flow = self.seg.flow.clone();
                    if moving {
                        if let c::Place::Loc { x } = &col.place
                            && !copied
                        {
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
                    let place = |i: usize| match moving {
                        true => c::Place::Loc {
                            x: binds[i].clone(),
                        },
                        false => payload_place(&col.place, v, i),
                    };
                    let found = Found::Variant {
                        place: col.place.clone(),
                        h: h.clone(),
                        variant: v.clone(),
                        payload: (0..n).map(place).collect(),
                    };
                    let path = self.having_found(found, |fx| {
                        fx.path_from(flow, |fx| {
                            fx.tree(sub, arms, exits, end, depth, dest, arrivals)
                        })
                    });
                    let (stmt, chain) = path?;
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
            if declared(&self.tys.env.adts.1, name).is_some_and(|e| e.union))
    }

    /// Whether an arm's code is `unreachable(_)`: a call of the language
    /// item "unreachable" whose proof is left to find.
    fn unreachable_arm(&self, code: &ArmCode<'_>) -> bool {
        let ArmCode::Expr(e) = code else {
            return false;
        };
        matches!(&e.kind, t::ExprKind::Call { callee, args, .. }
            if self.tys.env.unreachable_fns.contains(self.tys.path(callee.item).as_str())
                && matches!(args.as_slice(), [p] if matches!(p.kind, t::ExprKind::Hole)
                    && self.tys.d.strategy(p.node).is_none()))
    }

    /// The slot shape of Core's slotOf. An explicitly linear wrapper
    /// has its own obligation, independent of the payload.
    fn empty_slot_variant(&self, ty: &c::Ty) -> Option<String> {
        let c::Ty::Named { name, .. } = ty else {
            return None;
        };
        let d = declared(&self.tys.env.adts.1, name)?;
        let [(empty, none), (_, full)] = d.variants.as_slice() else {
            return None;
        };
        (d.union
            && !d.linear
            && d.drop.is_none()
            && none.is_empty()
            && full.len() == 1
            && !self.plain(ty))
        .then(|| empty.clone())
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
        let ty = self.col_ty(col)?;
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
        // A `Copy` union is copied out where no pattern names a part of its
        // place: `select` by value tells what the value is, `select` of a
        // place only that its payload can be used.
        let copied = self.copy(&ty);
        let named =
            |row: &Row<'_>| (row.cols.iter()).any(|c| c.place == col.place && binds_alias(c.pat));
        let sub = if col.by_value || copied && !rows.iter().any(named) {
            let binds: Vec<String> = (0..n).map(|_| self.fresh("p")).collect();
            let h = self.fresh("h");
            let p = col.place.clone();
            self.push(Frame::SelectVal {
                o: if copied {
                    c::Operand::Copy { p }
                } else {
                    c::Operand::Move { p }
                },
                v: v.clone(),
                proof,
                h,
                binds: binds.clone(),
            });
            if let c::Place::Loc { x } = &col.place
                && !copied
            {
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
        let us: Vec<c::Ty> = self
            .variant_tys(ty, v)?
            .into_iter()
            .filter(|u| !u.is_logical())
            .collect();
        if us.len() != n {
            return unsupported(self.at, "matching a value of this type");
        }
        Ok(us)
    }

    /// The payload types of variant `v` of the enum type `ty`.
    fn variant_tys(&self, ty: &c::Ty, v: &str) -> R<Vec<c::Ty>> {
        let c::Ty::Named { name, args, .. } = ty else {
            return unsupported(self.at, "matching a value of this type");
        };
        let Some(e) = declared(&self.tys.env.adts.1, name) else {
            return unsupported(self.at, "matching a value of this type");
        };
        let sigma: Vec<(c::Name, c::Ty)> = e
            .type_params
            .iter()
            .map(|q| q.name)
            .zip(args.iter().cloned())
            .collect();
        Ok(e.variants
            .iter()
            .find(|(w, _)| w == v)
            .map(|(_, us)| us.iter().map(|u| u.subst_types(&sigma)).collect())
            .unwrap_or_default())
    }

    /// `provisional`: the arm commits after its guard, so a name bound by
    /// value to a part that is not Copy stands for that part until then.
    fn bind_row(
        &mut self,
        row: &Row<'_>,
        node: t::NodeId,
        scoped: bool,
        declare: bool,
        provisional: bool,
    ) -> R<()> {
        // the logical values bound so far, by name, with their types
        let mut bound: Vec<(String, c::TmTree)> = vec![];
        for (x, place, how) in &row.binds {
            if let Binding::Alias(exclusive) = how {
                if scoped {
                    let h = self.hold_path(*x, place.clone(), *exclusive);
                    self.seg.flow.whole.insert(h.clone());
                    self.alias_holds.push((self.level, h));
                    continue;
                }
                // the same place on every path to the arm
                match self.aliases.get(x) {
                    Some(p) if p != place => {
                        return unsupported(
                            node,
                            "a binding by reference to different places on different paths",
                        );
                    }
                    _ => self.aliases.insert(*x, place.clone()),
                };
                continue;
            }
            let name = self.local(*x);
            // a proof is a logical value: named where it is, never moved
            // (`core.check.bind`)
            // (a declared one is written on each of several paths)
            if !self.owned.contains_key(&name) && self.logical_binder(node, *x)? {
                let id = self.f_local_ty(*x);
                if self.logical_param_value(id) {
                    bound.push((name.clone(), self.tys.logical_type(node, id)?));
                } else if !t::is_evidence(&self.tys.d.tys, self.f_local_ty(*x))
                    && let c::Ty::Logical {
                        ty: c::LogicalTy::Ty { r#type },
                        ..
                    } = self.binder_ty(node, *x)?
                {
                    bound.push((name.clone(), c::tree::tree(self.st, r#type)));
                }
                self.push(Frame::Bind {
                    x: name,
                    p: place.clone(),
                });
                // a logical local of the body from here on: a term reads
                // the variable itself, not a current value
                self.contract.push(*x);
                continue;
            }
            let ty = self.binder_ty(node, *x)?;
            let consume = self.copy(&ty)
                && *how == Binding::Value
                && self
                    .source_use(self.locals[x.0 as usize].node)
                    .is_some_and(|u| u.by_move);
            if consume {
                self.note_opaque_read(node, place);
                self.moved(node, place)?;
                if let c::Place::Loc { x } = place {
                    self.opaque_moves.insert(x.clone());
                }
            }
            let o = if self.copy(&ty) {
                c::Operand::Copy { p: place.clone() }
            } else if *how == Binding::Value {
                self.moved(node, place)?;
                c::Operand::Move { p: place.clone() }
            } else if provisional {
                // read in place until the arm commits ([`Self::commit_arm`])
                self.aliases.insert(*x, place.clone());
                continue;
            } else {
                if self.in_kept_whole(place) {
                    return Err(self.payload_moved(node));
                }
                return unsupported(node, "moving a value out of a matched place");
            };
            // A later field's type names an earlier field this row binds:
            // the place's type has the field's projection where the local's
            // has the bound name, equal by definition (`logic.transport`).
            let proofs = self.bound_index_proofs(&ty, &bound);
            let r = if proofs.is_empty() {
                c::RVal::Use { o }
            } else {
                c::RVal::Transport {
                    o,
                    ty: ty.clone(),
                    proofs,
                }
            };
            if declare {
                self.declare(name.clone(), ty);
            }
            let dst = c::Place::Loc { x: name };
            self.write(dst.clone(), r);
            let local = &self.locals[x.0 as usize];
            if self
                .source_use(local.node)
                .is_some_and(|u| u.public.is_some())
            {
                self.record_opaque(local.node, local.ty, &dst);
            }
            if consume {
                self.push(Frame::Clear { p: place.clone() });
            }
        }
        Ok(())
    }

    /// A local that one of `pats` binds whose type has an index the typer
    /// keeps no term for has that part's type of the matched `place`'s: a
    /// call's declared result, a struct's declared field.
    fn matched_types<'p>(
        &mut self,
        place: &c::Place,
        pats: impl IntoIterator<Item = &'p t::Pat>,
    ) -> R<()> {
        let c::Place::Loc { x } = place else {
            return Ok(());
        };
        for pat in pats {
            let open = |x| self.tys.has_open_index(self.f_local_ty(x));
            if pat_locals(pat).into_iter().any(open)
                && let Some(ty) = self.owned.get(x).cloned()
            {
                self.part_types(pat, &ty)?;
            }
        }
        Ok(())
    }

    /// Record, for each local `pat` binds by value, the part of `ty` it
    /// stands for, where the pattern's shape follows the type's
    /// ([`Self::binder_tys`]).
    fn part_types(&mut self, pat: &t::Pat, ty: &c::Ty) -> R<()> {
        match (&pat.kind, ty) {
            (
                t::PatKind::Bind {
                    local,
                    mode: t::BindMode::ByValue,
                    sub: None,
                },
                _,
            ) => {
                if self.tys.has_open_index(self.f_local_ty(*local)) {
                    self.binder_tys.insert(*local, ty.clone());
                }
            }
            (t::PatKind::Tuple(parts), c::Ty::Tuple { elems, .. })
                if parts.len() == elems.len() =>
            {
                // Open each component at this pattern's earlier bindings.
                // An inferred compound index, unlike a simple component
                // reference, has no separate source term at the call site.
                let mut renamed = vec![];
                for (i, p) in parts.iter().enumerate() {
                    if self.tys.has_open_index(p.ty) {
                        let elem = c::Ty::tuple_element(self.st, elems, i);
                        let ty = elem.subst(self.st, &[], &renamed);
                        self.part_types(p, &ty)?;
                    } else {
                        self.part_types(p, &elems[i])?;
                    }
                    if let t::PatKind::Bind { local, .. } = p.kind {
                        let x = self.local(local);
                        renamed.push((
                            c::kernel::field_name(&i.to_string()),
                            self.id(&c::TmTree::Var { x }),
                        ));
                    }
                }
            }
            (t::PatKind::Variant { variant, fields }, c::Ty::Named { .. }) => {
                for (p, u) in fields.iter().zip(self.variant_tys(ty, variant)?) {
                    self.part_types(p, &u)?;
                }
            }
            (t::PatKind::Struct { fields, .. }, c::Ty::Named { .. })
                if fields.iter().any(|(_, p)| self.tys.has_open_index(p.ty)) =>
            {
                let declared = self.fields_of(ty)?;
                // a field's type names the earlier fields it depends on by
                // their field names: here they are the locals bound to them
                let mut renamed: Vec<(String, c::Tm)> = vec![];
                for (f, p) in fields {
                    if let t::PatKind::Bind { local, .. } = &p.kind {
                        let x = self.local(*local);
                        if x != *f {
                            let v = self.id(&c::TmTree::Var { x });
                            renamed.push((f.clone(), v));
                        }
                    }
                }
                for (f, p) in fields {
                    if let Some((_, u)) = declared.iter().find(|(g, _)| g == f) {
                        let u = if renamed.is_empty() {
                            u.clone()
                        } else {
                            u.subst(self.st, &[], &renamed)
                        };
                        self.part_types(p, &u)?;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// One proof for each logical index of `ty` that names a value in
    /// `bound`, in Core's order of a type's indices (its arguments' first):
    /// `Eq.refl` of a bound name, a hole for a larger term.
    fn bound_index_proofs(&mut self, ty: &c::Ty, bound: &[(String, c::TmTree)]) -> Vec<c::Tm> {
        fn indices(t: &c::Ty, out: &mut Vec<c::Tm>) {
            match t {
                c::Ty::Ptr { target: e }
                | c::Ty::Array { elem: e, .. }
                | c::Ty::Slice { elem: e } => indices(e, out),
                c::Ty::Tuple { elems, .. } => elems.iter().for_each(|e| indices(e, out)),
                c::Ty::Named {
                    args, indices: is, ..
                }
                | c::Ty::Assoc {
                    args, indices: is, ..
                } => {
                    args.iter().for_each(|e| indices(e, out));
                    out.extend(is.iter().copied());
                }
                c::Ty::FnPtr { params, ret, .. } | c::Ty::ExternFn { params, ret, .. } => {
                    params.iter().for_each(|e| indices(e, out));
                    indices(ret, out);
                }
                _ => {}
            }
        }
        if bound.is_empty() {
            return vec![];
        }
        let mut all = vec![];
        indices(ty, &mut all);
        let mut proofs = vec![];
        for i in all {
            let t = c::tree::tree(self.st, i);
            if !t.any_var(&|y| bound.iter().any(|(x, _)| x == y)) {
                continue;
            }
            let proof = match &t {
                c::TmTree::Var { x } => {
                    let (_, a) = bound.iter().find(|(b, _)| b == x).expect("a bound name");
                    let vars: Vec<_> = self
                        .tys
                        .env
                        .runtime_level_names(&self.scope)
                        .into_iter()
                        .enumerate()
                        .map(|(i, n)| (n, proverb_core::proof_kernel::Level::param(i as u32)))
                        .collect();
                    let mut a = a.clone();
                    self.tys.env.field_levels(&mut a, &vars);
                    let level = self.tys.env.level_under(&a, &vars);
                    c::tree::apps(c::tree::at_levels("Eq.refl", [level]), [a, t.clone()])
                }
                _ => {
                    let id = self.next_id;
                    self.next_id += 1;
                    c::TmTree::Hole { id }
                }
            };
            proofs.push(self.id(&proof));
        }
        proofs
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
        let arm_scope = matches!(arm.code, ArmCode::Expr(_) | ArmCode::Tested)
            && row
                .binds
                .iter()
                .any(|(_, _, b)| matches!(b, Binding::Alias(_)));
        if arm_scope {
            self.level += 1;
        }
        let shared = matches!(exits[row.arm], ArmExit::Join(_));
        // A failed guard must leave the opened package available to
        // the next arm. Move the payload only once the guard succeeds.
        let mut before = row.clone();
        let deferred = arm.guard.is_some() && arm.pat.is_some_and(has_any);
        if deferred {
            before.binds.retain(|(x, place, how)| {
                if *how == Binding::Value {
                    self.aliases.insert(*x, place.clone());
                    false
                } else {
                    true
                }
            });
        }
        self.bind_row(
            &before,
            arm.node,
            arm_scope || chain_scope,
            !shared || matches!(arm.code, ArmCode::Tested),
            arm.commit.is_some(),
        )?;
        self.at = at;
        let go = |fx: &mut Self, arrivals: &mut Vec<(String, Flow)>| -> R<()> {
            // Established on each path that matches, after the guard, where
            // the match's facts still stand. A shared arm receives the proof
            // as a logical parameter, just like a named let.
            let fact = fx.arm_fact(arm)?;
            if let Some((p, name, args)) = &arm.commit {
                let declare = matches!(exits[row.arm], ArmExit::Inline);
                fx.commit_arm(arm.node, p.clone(), name, args, &row.binds, declare)?;
            }
            match &exits[row.arm] {
                ArmExit::Inline => {
                    let outer = fx.match_depths.last().copied().unwrap_or(depth);
                    if arm_scope && let ArmCode::Expr(body) = &arm.code {
                        fx.expr_into(body, dest.clone())?;
                        fx.leave_scope(fx.level)?;
                        fx.leave_to(depth, outer.min(depth), end, arrivals)?;
                    } else {
                        fx.arm_code(&arm.code, depth, outer.min(depth), end, dest, arrivals)?;
                    }
                }
                ArmExit::Join(j) => {
                    if !fx.ended() {
                        let proof = fact.map(|x| c::LArg::Term {
                            t: c::terms::mk::var(fx.st, &x),
                        });
                        if arm_scope {
                            fx.leave_scope(fx.level)?;
                        }
                        fx.end_to(depth)?;
                        arrivals.push((j.clone(), fx.seg.flow.clone()));
                        let jump = fx.jump_with(j.clone(), proof.into_iter().collect());
                        fx.end_with(jump, vec![]);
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
        // a named arm, and a `matches!`, know what the guard came to
        let proved = arms.iter().any(|a| a.fact.is_some());
        let result = self.branches(guard, None, proved, &mut |fx, value, proof| {
            // one by reference is read through its hold
            let bound = row.binds.iter().map(|(x, ..)| match fx.aliases.get(x) {
                Some(c::Place::Loc { x: hold }) => (*x, hold.clone()),
                _ => (*x, fx.local(*x)),
            });
            let found = Found::Guard {
                arm: row.arm,
                holds: value,
                proof,
                bound: bound.collect(),
            };
            if value {
                if deferred {
                    let mut payload = row.clone();
                    payload
                        .binds
                        .retain(|(x, _, b)| *b == Binding::Value && fx.aliases.remove(x).is_some());
                    fx.bind_row(&payload, arm.node, false, !shared, false)?;
                }
                return fx.having_found(found, |fx| go(fx, arrivals));
            }
            let (holds, level) = (fx.alias_holds.clone(), fx.level);
            if arm_scope {
                fx.leave_scope(level)?;
            }
            leave_arm(fx);
            let rest = rows[1..].to_vec();
            let result = fx.end_to(bound_from).and_then(|()| {
                fx.having_found(found, |fx| {
                    fx.tree(rest, arms, exits, end, depth, dest, arrivals)
                })
            });
            (fx.alias_holds, fx.level) = (holds, level);
            result
        });
        leave_arm(self);
        result
    }

    fn named_params(
        &mut self,
        name: Option<(t::LocalId, bool)>,
        at: t::NodeId,
    ) -> R<Vec<(String, c::LogicalTy)>> {
        let Some((h, holds)) = name else {
            return Ok(vec![]);
        };
        let prop = self.named_prop(h, at, holds)?;
        Ok(vec![(
            self.local(h),
            c::LogicalTy::Ty {
                r#type: self.id(&prop),
            },
        )])
    }

    /// The fact of `arm`, proved on the path here, and its name.
    fn arm_fact(&mut self, arm: &ArmRef) -> R<Option<String>> {
        let at = mem::replace(&mut self.at, arm.node);
        let name = match &arm.fact {
            Some(ArmFact {
                states,
                holds,
                matched,
            }) => Some(match *states {
                States::Named(h) => {
                    self.named_fact(h, arm.node, *holds, Some(matched))?;
                    self.local(h)
                }
                States::Came(prop) => {
                    let prop = self.read_again(prop);
                    let proof = self.found_proof(prop, *holds, matched)?;
                    let came = self.fresh("came");
                    let prop = match holds {
                        true => prop,
                        false => conditions::not(self.st, prop),
                    };
                    self.let_known(came.clone(), prop, proof);
                    came
                }
            }),
            None => None,
        };
        self.at = at;
        Ok(name)
    }

    /// A named arm's proof (`ops.match.named`): a fact `h` of the arm's
    /// proposition, proved where the arm's bindings and the match's case
    /// facts are known: by what the path found of the value `matched`, or a
    /// hole the search fills.
    fn named_fact(
        &mut self,
        h: t::LocalId,
        at: t::NodeId,
        holds: bool,
        matched: Option<&Matched>,
    ) -> R<()> {
        let (prop, captured) = self.captured_prop(h, at, holds)?;
        let here = self.renumber_now(&prop, &mut BTreeMap::new());
        let mut proof = match matched {
            Some(matched) => {
                let states = match &here {
                    c::TmTree::Pi { domain, .. } if !holds => domain,
                    here => here,
                };
                let states = self.id(states);
                self.found_proof(states, holds, matched)?
            }
            None => self.hole(),
        };
        if captured != prop {
            let here = self.id(&here);
            let found = self.fresh("named");
            self.let_known(found.clone(), here, proof);
            proof = c::terms::mk::var(self.st, &found);
        }
        let captured = self.id(&captured);
        self.let_known(self.local(h), captured, proof);
        Ok(())
    }

    /// [`Self::named_fact`] by `proof`, where it is known already.
    fn named_fact_by(
        &mut self,
        h: t::LocalId,
        at: t::NodeId,
        holds: bool,
        proof: Option<c::Tm>,
    ) -> R<()> {
        let Some(proof) = proof else {
            return self.named_fact(h, at, holds, None);
        };
        let (_, captured) = self.captured_prop(h, at, holds)?;
        let captured = self.id(&captured);
        self.let_known(self.local(h), captured, proof);
        Ok(())
    }

    /// The proposition of a named arm's proof, over the places as they are
    /// here and as the name states it.
    fn captured_prop(
        &mut self,
        h: t::LocalId,
        at: t::NodeId,
        holds: bool,
    ) -> R<(c::TmTree, c::TmTree)> {
        let r#type = self.named_prop(h, at, holds)?;
        // What the name proves is captured here, where it is written
        // (`logic.capture`): each current value it reads is a logical
        // value of the body from here on, and a later use of the name
        // reads the proposition over those values, not the places again.
        // The proof is found over the places as they are here, and the
        // name states it over the captured values, which are those
        // places' values here: the same proposition (`core.ctx`).
        let captured = self.capture_now(&r#type, at)?;
        // The typed tree has one type for the name, a proof of the condition,
        // also in the branch where it proves that the condition is false.
        if let t::Ty::Proof(p) = self.tys.d.ty(self.f_local_ty(h)) {
            self.stated.retain(|(q, _)| q != p);
            if captured != r#type || !holds {
                self.stated.push((*p, captured.clone()));
            }
        }
        Ok((r#type, captured))
    }

    /// The logical type of a body's logical value of type `ty`, as
    /// `let before = snap!(p)` binds it: a struct, enum or tuple's snapshot
    /// is of its shape (`types.logical.snapshot`).
    fn logical_let_ty(&mut self, node: t::NodeId, ty: t::TyId) -> R<c::LogicalTy> {
        let ty = match self.body_ty(node, ty)? {
            c::Ty::Logical { ty, .. } => ty,
            // a type that is its own snapshot, `bool`: its logical type
            _ => c::LogicalTy::Ty {
                r#type: c::tree::id(self.st, &self.tys.logical_type(node, ty)?),
            },
        };
        Ok(match &ty {
            c::LogicalTy::Ty { r#type } => match c::tree::tree(self.st, *r#type) {
                c::TmTree::ShapeTy { s } => c::LogicalTy::Snap {
                    s: c::tree::shape_id(self.st, &s),
                },
                _ => ty,
            },
            _ => ty,
        })
    }

    /// `t` with each current value of a local of the body (`Now`) bound
    /// here as a logical value of the body and read by name: `t` then
    /// means the same wherever it is used later.
    fn capture_now(&mut self, t: &c::TmTree, at: t::NodeId) -> R<c::TmTree> {
        Ok(match self.captured_now(t, at)? {
            Some(bound) => replace_now(t, &bound),
            None => t.clone(),
        })
    }

    /// The names [`Self::capture_now`] gives the current values that `t`
    /// reads, by number: none where one is of no local of the body and of no
    /// operand held in a temporary.
    fn captured_now(&mut self, t: &c::TmTree, at: t::NodeId) -> R<Option<Vec<(u32, String)>>> {
        let mut nows = vec![];
        collect_now(t, &mut nows);
        let mut bound: Vec<(u32, String)> = vec![];
        for (id, x) in nows {
            if bound.iter().any(|(i, _)| *i == id) {
                continue;
            }
            let local = self.names.iter().position(|n| *n == x);
            let Some(ty) = local
                .map(|l| self.locals[l].ty)
                .or_else(|| self.operand_temps.get(&x).copied())
            else {
                return Ok(None);
            };
            bound.push((id, self.capture(id, &x, ty, at)?));
        }
        Ok(Some(bound))
    }

    /// Bind the current value of the local `x` of type `ty`, numbered `id`,
    /// as a logical value of the body, and give its name.
    fn capture(&mut self, id: u32, x: &str, ty: t::TyId, at: t::NodeId) -> R<String> {
        // the snapshot of the local's type, a shape's as a shape
        let snap = self.tys.snapshot_type(at, ty)?;
        let snap = self.id(&snap);
        let ty = search::entry(self.st, snap);
        let v = self.fresh("captured");
        let value = self.id(&c::TmTree::Now {
            id,
            x: x.to_string(),
        });
        self.push(Frame::LetE {
            x: v.clone(),
            ty,
            value,
        });
        Ok(v)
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
        self.open_value(col.pat.node, col.place.clone(), col.ty)
    }

    /// Open the product value at `p`, of type `ty`, to take it apart.
    fn open_value(&mut self, node: t::NodeId, p: c::Place, ty: t::TyId) -> R<()> {
        let at = mem::replace(&mut self.at, node);
        if self.linear_struct(&ty) {
            let c::Place::Loc { x } = &p else {
                self.at = at;
                return unsupported(
                    node,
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
    /// path, so each arrival has them as the join point does. With
    /// `opens`, the trait values too: the code after the join points is
    /// then in the `open`, and the opened place stays open in the scope
    /// around (a `let`'s bindings).
    fn hoist<'e>(&mut self, mut rows: Vec<Row<'e>>, opens: bool) -> R<Vec<Row<'e>>> {
        loop {
            let Some(col) = rows.first().and_then(|r| r.cols.first()).cloned() else {
                return Ok(rows);
            };
            match self.step(&col)? {
                Step::Product(fields) => {
                    if col.by_value {
                        self.open_product(&col)?;
                    }
                    rows = self.expand(rows, &col, &fields)?;
                }
                Step::Open(params) if opens => {
                    rows = self.expand_opened(rows, &col, &params)?;
                }
                _ => return Ok(rows),
            }
        }
    }

    /// Record a move out of `place` where it is in an open trait value's
    /// payload: a move of the whole payload leaves the open place, an
    /// owned local, moved-out (`core.any.exit`); a move of a part of it is
    /// not taken apart here.
    fn any_payload_moved(&mut self, node: t::NodeId, place: &c::Place) -> R<()> {
        let mut q = place;
        let mut whole = true;
        loop {
            match q {
                c::Place::AnyPayload { p } => {
                    if !whole {
                        return unsupported(node, "moving a part of a trait value's payload");
                    }
                    let entry = self
                        .any_opens
                        .iter()
                        .find(|(e, o)| *o == &**p && self.seg.flow.scope.contains(e))
                        .map(|(e, _)| e.clone());
                    if let Some(e) = entry {
                        self.seg.flow.whole.remove(&e);
                    }
                    if let c::Place::Loc { x } = &**p {
                        self.seg.flow.whole.remove(x);
                    }
                    return Ok(());
                }
                c::Place::Field { p, .. } | c::Place::Payload { p, .. } => {
                    whole = false;
                    q = p;
                }
                _ => return Ok(()),
            }
        }
    }

    /// Open the trait value place of `col` for the rest of the path
    /// (`core.any.open`), naming its binders `params`: each is a type
    /// parameter with its binder's bounds from here on, and a scope entry
    /// closes the place where the path leaves the scope.
    fn open_any(&mut self, col: &Col, params: &[String]) -> R<c::Place> {
        let at = mem::replace(&mut self.at, col.pat.node);
        let r = (|| {
            let p = col.place.clone();
            // Core opens a root or a field already unpacked by value.
            // Give a borrowed field or variant payload a root for the
            // duration of the opening, including all exits from its arm.
            let held = if !col.by_value
                && matches!(
                    p,
                    c::Place::Field { .. } | c::Place::Payload { .. } | c::Place::Elem { .. }
                ) {
                let exclusive = pat_bindings(col.pat)
                    .iter()
                    .any(|(_, mode)| *mode == t::BindMode::ByRefMut);
                let h = self.hold_place(p.clone(), exclusive);
                if !exclusive {
                    self.shared.insert(h.clone());
                }
                Some(h)
            } else {
                None
            };
            let p = held.as_ref().map_or(p, |x| c::Place::Loc { x: x.clone() });
            let mut q = &p;
            while let c::Place::Field { p: inner, .. } = q {
                q = inner;
            }
            if !matches!(q, c::Place::Loc { .. }) {
                return unsupported(
                    col.pat.node,
                    "a trait value pattern on a part of this value",
                );
            }
            let ty = self.tys.ty(self.st, col.pat.node, col.ty)?;
            let c::Ty::Any { binders, .. } = &ty else {
                return unsupported(col.pat.node, "a trait value pattern of this type");
            };
            if binders.len() != params.len() {
                return unsupported(col.pat.node, "a trait value pattern of this type");
            }
            let cs: Vec<c::Ty> = params
                .iter()
                .map(|x| c::Ty::Param {
                    name: x.as_str().into(),
                })
                .collect();
            for (x, b) in params.iter().zip(binders) {
                self.scope.push(c::TyParam {
                    any_level: false,
                    maybe_foreign: false,
                    name: x.as_str().into(),
                    r#const: false,
                    phantom: false,
                    bounds: c::any::bounds_at(self.st, &cs, &[], &b.0),
                    maybe_linear: b.1.maybe_linear,
                    maybe_local: b.1.maybe_local,
                    copy: false,
                });
            }
            self.push(Frame::OpenAny {
                p: p.clone(),
                ty,
                types: params.to_vec(),
            });
            let entry = self.fresh("open");
            self.seg.flow.scope.push(entry.clone());
            self.seg.flow.whole.insert(entry.clone());
            // Opening a temporary keeps its storage alive until the
            // matching pack. The open entry and the root have distinct
            // names, so end_temps must preserve both.
            if let Some(x) = root(&p)
                && is_temp(x)
            {
                self.alias_temps.insert(x.to_owned());
            }
            if let Some(h) = held {
                self.any_holds.insert(entry.clone(), h);
            }
            self.any_opens.insert(entry, p.clone());
            Ok(p)
        })();
        self.at = at;
        r
    }

    /// An owned product pattern consumes the payload as a unit. Move it
    /// into a local before unpacking fields so that partial moves and drops
    /// have a root, and the now-empty package is not packed again.
    fn expand_opened<'e>(
        &mut self,
        rows: Vec<Row<'e>>,
        col: &Col<'e>,
        params: &[String],
    ) -> R<Vec<Row<'e>>> {
        let opened = self.open_any(col, params)?;
        let mut local = Some(c::Place::AnyPayload {
            p: Box::new(opened),
        });
        if col.by_value
            && let t::PatKind::Any { sub, .. } = &col.pat.kind
            && (rows.len() > 1
                || matches!(sub.kind, t::PatKind::Struct { .. } | t::PatKind::Tuple(_)))
        {
            let ty = self.body_ty(sub.node, sub.ty)?;
            let p = c::Place::AnyPayload {
                p: Box::new(col.place.clone()),
            };
            let o = if self.copy(&ty) {
                c::Operand::Copy { p }
            } else {
                self.moved(sub.node, &p)?;
                c::Operand::Move { p }
            };
            let dst = c::Place::Loc { x: self.temp(ty) };
            self.write(dst.clone(), c::RVal::Use { o });
            local = Some(dst);
        }
        self.expand_any(rows, col, params, local)
    }

    /// Replace the trait value pattern at the place of `col` in every row
    /// by its payload's pattern, at the payload place. Every row names
    /// the binders as `params` do.
    fn expand_any<'e>(
        &self,
        rows: Vec<Row<'e>>,
        col: &Col<'e>,
        params: &[String],
        local: Option<c::Place>,
    ) -> R<Vec<Row<'e>>> {
        let mut out = vec![];
        for mut row in rows {
            if let Some(i) = row.cols.iter().position(|c| c.place == col.place) {
                let c0 = row.cols.remove(i);
                let t::PatKind::Any { params: names, sub } = &c0.pat.kind else {
                    return unsupported(c0.pat.node, "this pattern");
                };
                if names != params {
                    return unsupported(
                        c0.pat.node,
                        "two trait value patterns on one value that name its types differently",
                    );
                }
                row.cols.insert(
                    i,
                    Col {
                        place: local.clone().unwrap_or_else(|| c::Place::AnyPayload {
                            p: Box::new(c0.place.clone()),
                        }),
                        by_value: col.by_value,
                        ty: sub.ty,
                        pat: sub,
                        known: None,
                        copied: c0.copied,
                    },
                );
            }
            out.push(row);
        }
        self.normalize(out)
    }

    /// How the first row's literal or range at `col` splits `rows`: by
    /// `==` for a literal, else by the end of its range that the values
    /// still possible do not already meet.
    fn compare_split<'e>(&mut self, rows: &[Row<'e>], col: &Col<'e>) -> R<Split<'e>> {
        let ty = self.body_ty(col.pat.node, col.ty)?;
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
        let (yes_rows, no_rows) = (
            self.refine(rows, col, &ty, &all, &yes)?,
            self.refine(rows, col, &ty, &all, &no)?,
        );
        Ok(Split::Test {
            op,
            value,
            yes: (yes, yes_rows),
            no: (no, no_rows),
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
        self.path_from(self.seg.flow.clone(), f)
    }

    /// The same, for a path that starts from `flow`.
    fn path_from(&mut self, flow: Flow, f: impl FnOnce(&mut Self) -> R<()>) -> R<Closed> {
        let ((), path) = self.on_path(flow, f)?;
        let tail = path.tail.expect("a path ends");
        Ok(close(path.frames, tail))
    }

    /// What the column's pattern asks of its place.
    fn step(&mut self, col: &Col) -> R<Step> {
        Ok(match &col.pat.kind {
            t::PatKind::Tuple(ps) => Step::Product((0..ps.len()).map(|i| i.to_string()).collect()),
            t::PatKind::Struct { .. } => {
                let Some(name) = self.adt_name(col.ty) else {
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
                let elem = self.body_ty(col.pat.node, *elem)?;
                if !self.copy(&elem) {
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
                let Some(name) = self.adt_name(col.ty) else {
                    return unsupported(col.pat.node, "a variant pattern of this type");
                };
                let Some(vs) = self.tys.env.enums.get(&name) else {
                    return unsupported(col.pat.node, "a variant pattern of this type");
                };
                Step::Test(vs.clone())
            }
            t::PatKind::Any { params, .. } => Step::Open(params.clone()),
            _ => return unsupported(col.pat.node, "this pattern"),
        })
    }

    /// The Core type of the column's place. One with proof parts, or an
    /// index the typer keeps no term for, is the type the place has, from
    /// the local it is in (`types.tuple.dependent`).
    fn col_ty(&mut self, col: &Col) -> R<c::Ty> {
        if self.tys.has_open_part(col.ty)
            && let Some(ty) = self.place_core_ty(&col.place)
        {
            return Ok(ty);
        }
        self.body_ty(col.pat.node, col.ty)
    }

    /// The Core type of a place within a local, as far as an enum's
    /// payload and a tuple's components go.
    fn place_core_ty(&self, p: &c::Place) -> Option<c::Ty> {
        match p {
            c::Place::Loc { x } => self.owned.get(x).cloned(),
            c::Place::Field { p, f } => {
                let i: usize = f.parse().ok()?;
                match &**p {
                    c::Place::Payload { p, variant } => {
                        let ty = self.place_core_ty(p)?;
                        let n = self.payload_count(&ty, variant)?;
                        self.payload_tys(&ty, variant, n).ok()?.into_iter().nth(i)
                    }
                    p => match self.place_core_ty(p)? {
                        // a later component that names an earlier one has
                        // its type only at the place's values
                        c::Ty::Tuple { elems, proofs } if proofs.is_empty() || i == 0 => {
                            elems.into_iter().nth(i)
                        }
                        _ => None,
                    },
                }
            }
            _ => None,
        }
    }

    /// How many run-time parts variant `v` of the enum type `ty` has.
    fn payload_count(&self, ty: &c::Ty, v: &str) -> Option<usize> {
        let c::Ty::Named { name, .. } = ty else {
            return None;
        };
        let e = declared(&self.tys.env.adts.1, name)?;
        let (_, us) = e.variants.iter().find(|(w, _)| w == v)?;
        Some(us.iter().filter(|u| !u.is_logical()).count())
    }

    /// The Core name of the struct or enum type `ty`, whose arguments a
    /// pattern's shape does not need (they may have proof parts that only
    /// the matched place's type states).
    fn adt_name(&self, ty: t::TyId) -> Option<String> {
        match self.tys.d.ty(ty) {
            t::Ty::Adt { path, .. } if !self.tys.env.perms.contains(self.tys.d.path_of(*path)) => {
                Some(self.tys.path(*path).to_string())
            }
            _ => None,
        }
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
        let elem = self.body_ty(col.pat.node, *elem)?;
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
    /// A trait value pattern: the place is opened with these names for
    /// its binders, and its payload matched.
    Open(Vec<String>),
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
        /// The rows left where the test holds, and the values left there.
        yes: (Values, Vec<Row<'e>>),
        no: (Values, Vec<Row<'e>>),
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
fn apart_pairs(args: &[c::Arg]) -> usize {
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
            c::Arg::Group { ps, .. } | c::Arg::Shrs { ps } => {
                uses.extend(ps.iter().map(|p| (p, false)))
            }
            c::Arg::Muts { ps, .. } => uses.extend(ps.iter().map(|p| (p, true))),
        }
    }
    let mut n = 0;
    for (i, (p, pw)) in uses.iter().enumerate() {
        for (q, qw) in &uses[i + 1..] {
            if (*pw || *qw) && separation(p, q) == Separation::AtElements {
                n += 1;
            }
        }
    }
    n
}

/// How two places lie to each other, as far as their paths tell (`PathSep`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Separation {
    /// They have different roots or first differ at two fields.
    Disjoint,
    /// They first differ at two elements or ranges of one sequence, which
    /// are apart where a proof says so.
    AtElements,
    /// One is the other or a part of it, or nothing tells them apart.
    Overlap,
}

fn separation(p: &c::Place, q: &c::Place) -> Separation {
    /// The root of `p`, and its steps from there in `out`.
    fn path<'p>(p: &'p c::Place, out: &mut Vec<&'p c::Place>) -> &'p c::Place {
        let base = match p {
            c::Place::Loc { .. } | c::Place::Stat { .. } => return p,
            c::Place::Field { p: b, .. }
            | c::Place::Elem { p: b, .. }
            | c::Place::Range { p: b, .. }
            | c::Place::Payload { p: b, .. }
            | c::Place::AnyPayload { p: b } => b,
        };
        let root = path(base, out);
        out.push(p);
        root
    }
    let (mut ps, mut qs) = (vec![], vec![]);
    if path(p, &mut ps) != path(q, &mut qs) {
        return Separation::Disjoint;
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
    match ps.into_iter().zip(qs).find(|(a, b)| !same(a, b)) {
        Some((c::Place::Field { .. }, c::Place::Field { .. })) => Separation::Disjoint,
        Some((a, b)) if sequence(a) && sequence(b) => Separation::AtElements,
        _ => Separation::Overlap,
    }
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
            t::PatKind::Deref(p) | t::PatKind::Any { sub: p, .. } => go(p, out),
            t::PatKind::Proof {
                witnesses, names, ..
            } => {
                witnesses.iter().for_each(|p| go(p, out));
                for x in names.iter().flatten() {
                    if !out.iter().any(|(y, _)| y == x) {
                        out.push((*x, t::BindMode::ByValue));
                    }
                }
            }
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

/// A name a winning arm binds, the place it is bound from, and whether
/// it is still provisional (an alias of the place, not yet a copy).
type CommitBind = (t::LocalId, c::Place, bool);

/// Whether a trait value pattern is in `p`.
fn has_any(p: &t::Pat) -> bool {
    match &p.kind {
        t::PatKind::Any { .. } => true,
        t::PatKind::Bind { sub, .. } => sub.as_deref().is_some_and(has_any),
        t::PatKind::Tuple(ps) | t::PatKind::Variant { fields: ps, .. } | t::PatKind::Or(ps) => {
            ps.iter().any(has_any)
        }
        t::PatKind::Struct { fields, .. } => fields.iter().any(|(_, p)| has_any(p)),
        t::PatKind::Slice {
            prefix,
            rest,
            suffix,
        } => prefix
            .iter()
            .chain(suffix)
            .chain(rest.as_deref())
            .any(has_any),
        t::PatKind::Deref(p) => has_any(p),
        t::PatKind::Proof { .. }
        | t::PatKind::Wild
        | t::PatKind::Lit(_)
        | t::PatKind::Range { .. } => false,
    }
}

fn pat_locals(p: &t::Pat) -> Vec<t::LocalId> {
    pat_bindings(p)
        .into_iter()
        .filter_map(|(x, mode)| (mode == t::BindMode::ByValue).then_some(x))
        .collect()
}

fn plain_block(b: &t::Block) -> bool {
    match (&b.stmts[..], b.tail.as_deref()) {
        ([], tail) => tail.is_none_or(plain_expr),
        ([t::Stmt::Expr(e)], None) if matches!(e.kind, t::ExprKind::Return(_)) => plain_expr(e),
        _ => false,
    }
}

/// A simple operand or an immediate return of one. No duplicated calls.
fn plain_expr(e: &t::Expr) -> bool {
    match &e.kind {
        t::ExprKind::Lit(_) | t::ExprKind::ConstParam(_) | t::ExprKind::Local(_) => true,
        t::ExprKind::Use { place, .. } => matches!(place.kind, t::ExprKind::Local(_)),
        t::ExprKind::Block(b) => plain_block(b),
        t::ExprKind::Return(value) => value.as_deref().is_none_or(plain_expr),
        _ => false,
    }
}

/// The current values (`Now`) a term reads, in order.
fn collect_now(t: &c::TmTree, out: &mut Vec<(u32, String)>) {
    map_now(t, &mut |id, x| {
        out.push((id, x.to_string()));
        None
    });
}

/// `ty`, and the variables its terms name.
fn named_in(st: &mut Store, ty: c::Ty) -> (c::Ty, BTreeSet<String>) {
    let named = std::cell::RefCell::new(BTreeSet::new());
    let ty = map_ty_terms(st, ty, 0, &mut |st, t, _| {
        t.any_var(st, &|x| {
            named.borrow_mut().insert(x.to_string());
            false
        });
        t
    });
    (ty, named.into_inner())
}

/// Whether `e` is a proof's name, or that proof applied to arguments.
fn of_named_proof(e: &t::Expr) -> bool {
    match &e.kind {
        t::ExprKind::ApplyProof { proof, .. } => of_named_proof(proof),
        _ => logic::named_local(e).is_some(),
    }
}

/// Whether a term reads a current value (`Now`).
fn reads_now(t: &c::TmTree) -> bool {
    let mut found = vec![];
    collect_now(t, &mut found);
    !found.is_empty()
}

/// `t` with each current value bound in `bound` read by its name.
fn replace_now(t: &c::TmTree, bound: &[(u32, String)]) -> c::TmTree {
    map_now(t, &mut |id, _| {
        bound
            .iter()
            .find(|(i, _)| *i == id)
            .map(|(_, v)| c::TmTree::Var { x: v.clone() })
    })
}

/// `t` with each current value `Now { id, x }` replaced by `f(id, x)`
/// where that gives one, in every subterm and shape.
fn map_now(t: &c::TmTree, f: &mut dyn FnMut(u32, &str) -> Option<c::TmTree>) -> c::TmTree {
    t.map(0, &mut |t, _| match t {
        c::TmTree::Now { id, x } => c::tree::Part::Is(f(*id, x)),
        _ => c::tree::Part::Within,
    })
}
