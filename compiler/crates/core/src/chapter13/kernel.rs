//! The logic and the declarations of a chapter 13 program over the proof
//! kernel: a port of the model's `CoreSpec.Kernel`, function for function.
//!
//! `L |- t : A` is the kernel's check of `t` at `A` under the telescope of
//! `L`. A variable of `L` is written by name and becomes a de Bruijn index
//! where a term is checked; a variable of a permission type, or of a type
//! the kernel does not represent, is not bound, so a term that mentions it is
//! rejected. Struct snapshot types are the products of [`crate::runtime_model`].
//!
//! A type parameter in scope is the variable `a : Type`, and each bound
//! `a: I` the variable `a::I` of the trait's family at `a` (reading 13 of
//! `issues/core-relations-readings.md`).

use super::context::RProj;
use super::exact::parts_named;
use super::followed::{self, Current, Followed, Logic, Marks};
use super::lookup::declared;
use super::lower::{Memo, Scope, TypeDecls, changes_meaning, lower_id, lower_ty_id};
use super::snaps::SnapDecl;
use super::terms::{ShapeId, ShapeView, Terms, TmId, View, mk};
use super::{
    Bound, Callee, Const, EnumDecl, Ev, Form, Integer, Len, List, LogicalTy, Name, Program, Shape,
    StructDecl, Tm, Ty, TyParam, exactly, form,
};
use crate::layered::LayeredVec;
use crate::proof_kernel::{
    AdmissionReuse, Certified, CheckedLogicEnv, Definition, Inductive, Term, stored,
};
use crate::runtime_model;
use crate::shared::SharedTerm;
use proverb_store::terms::{Id, Store, Sym};
use std::borrow::Cow;
use std::cell::{Ref, RefCell};
use std::collections::BTreeSet;
use std::rc::Rc;

impl super::exact::Declarations for Kernel<'_> {
    fn large_inductive(&self, name: &str) -> bool {
        declared(&self.program.inductives, name).is_some_and(|i| {
            matches!(
                &*i.r#type,
                Term::Sort {
                    level: crate::proof_kernel::Level::Num(2)
                }
            )
        })
    }

    fn normal(&self, st: &mut Store, t: &Ty) -> Ty {
        self.norm_ty(st, t)
    }

    fn normal_form(&self, st: &mut Store, f: &Form) -> Form {
        form::normal(&self.impls(), st, f, &[])
    }

    fn assoc_var(&self, st: &mut Store, t: &Ty) -> Option<String> {
        Kernel::assoc_var(self, st, t)
    }

    fn values(&self, name: &str) -> Vec<usize> {
        declared(&self.program.structs, name).map_or_else(Vec::new, StructDecl::values)
    }

    fn value_types(&self, st: &mut Store, t: &Ty) -> Option<Vec<Tm>> {
        let Ty::Named {
            name,
            args,
            indices,
            evidence,
        } = t
        else {
            return None;
        };
        let d = declared(&self.program.structs, name)?;
        let values = d.values();
        let asked = Asked::by(|note| {
            for i in &values {
                d.indices[*i].1.any_var(st, note);
            }
        });
        // the types are written over the declaration's parameters
        let at = self.terms_at(st, &Within::TOP, name, &asked, args, indices, &evidence.0)?;
        (values.iter())
            .map(|i| {
                let a = d.indices[*i].1.subst(st, &at);
                super::exact::as_term(st, &a)
            })
            .collect()
    }

    fn image(&self, st: &mut Store, t: &Ty) -> Tm {
        Kernel::image(self, st, t)
    }
}

/// How a field type refers to the preceding fields of its record.
#[derive(Clone, Copy)]
enum FieldScope {
    /// By [`field_name`].
    Named,
    Bound,
    Snapshot(Tm),
}

/// Type and term arguments for the parameters of a signature.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Inst {
    pub types: Vec<(Name, Ty)>,
    pub terms: Vec<(String, Tm)>,
    /// The type parameters `types` instantiate, whose bounds say which
    /// dictionaries the logical variables of each stand for.
    pub params: Vec<TyParam>,
    /// The evidence for each parameter's bounds at its type, in declaration
    /// order, by parameter: the dictionaries of the parameter's logical
    /// variables are those it names (`Context.Inst.evidence`,
    /// `core.check.evidence`).
    pub evidence: Vec<(Name, Vec<super::Ev>)>,
}

/// A proposition as a caller states it that knows some types by their bounds
/// only ([`Kernel::public_tm`]).
pub struct PublicTm {
    pub prop: Tm,
    /// The variables in it that stand for evidence: the name, the evidence
    /// and the type that the caller knows.
    pub evidence: Vec<(String, Tm, Tm)>,
}

/// What the names of [`PublicTm::evidence`] begin with.
pub const EVIDENCE: &str = "$evidence.";

/// The same evidence known at the same type has one name.
fn evidence_name(value: Tm, ty: Tm) -> String {
    format!("{EVIDENCE}{}.{}", value.0.0, ty.0.0)
}

impl Inst {
    /// This instantiation of a trait's own parameters, followed by that of a
    /// member's.
    pub(super) fn then(&self, own: &Inst) -> Inst {
        fn both<T: Clone>(a: &[T], b: &[T]) -> Vec<T> {
            [a, b].concat()
        }
        Inst {
            types: both(&self.types, &own.types),
            terms: both(&self.terms, &own.terms),
            params: both(&self.params, &own.params),
            evidence: both(&self.evidence, &own.evidence),
        }
    }
}

/// The evidence a call gives each type parameter's bounds, in order: the
/// bounds of the parameters in declaration order take `es` in turn
/// (`Context.evidenceFor`).
pub fn evidence_for(type_params: &[TyParam], es: &[super::Ev]) -> Vec<(Name, Vec<super::Ev>)> {
    let mut rest = es;
    type_params
        .iter()
        .map(|q| {
            let n = q.bounds.len().min(rest.len());
            let (now, later) = rest.split_at(n);
            rest = later;
            (q.name, now.to_vec())
        })
        .collect()
}

impl Inst {
    /// The values of a struct's fields, or a tuple's components, for the
    /// names their siblings' types call them by ([`field_name`]).
    pub fn fields<'a>(values: impl IntoIterator<Item = (&'a String, Tm)>) -> Inst {
        Inst {
            terms: values
                .into_iter()
                .map(|(f, t)| (field_name(f), t))
                .collect(),
            ..Inst::default()
        }
    }

    /// The newest binding of a name shadows older ones.
    /// Calls thread the instantiation through every parameter, need
    /// and result. Retain the already checked type arguments and evidence.
    pub fn bind(mut self, x: &str, t: Tm) -> Inst {
        self.terms.insert(0, (x.to_owned(), t));
        self
    }
}

/// The type parameters a trait's member signatures are written over:
/// `Self`, bounded by the trait at its own parameters, then those
/// parameters (`Kernel.TraitDecl.lead`).
/// A trait's interface at these arguments (`applyInterface`). One of them
/// that proofs can't describe, as a function's model type, is put in place of
/// its parameter: it is then nowhere in the type unless some law speaks about
/// it, and a type that holds it is refused.
pub(super) fn apply_interface(st: &mut Store, interface: Tm, args: Vec<Tm>) -> Tm {
    if !(args.iter()).any(|a| super::terms::any_unrepresented(st, *a)) {
        return apps(st, interface, args);
    }
    args.into_iter()
        .fold(interface, |f, a| match st.tm_view(f) {
            View::Lam { body, .. } => super::terms::instantiate(st, body, a),
            _ => mk::app(st, f, a),
        })
}

/// The type of a witness of the trait `t` (`TraitDecl.dictTy`): its
/// interface applied to the receiver's model type, then the model types
/// of the trait's arguments and of its associated types, then the
/// receiver's dictionaries `dicts` for the supertraits `t.super_dicts`
/// lists.
pub fn dict_ty(
    st: &mut Store,
    t: &super::TraitDecl,
    me: Tm,
    args: Vec<Tm>,
    assocs: Vec<Tm>,
    dicts: Vec<Tm>,
) -> Tm {
    let all = std::iter::once(me).chain(args).chain(assocs).chain(dicts);
    apply_interface(st, t.interface, all.collect())
}

/// The supertraits whose dictionaries `t`'s interface takes, at the
/// receiver `recv` and the trait's arguments `args`
/// (`TraitDecl.superDictsAt`).
pub fn super_dicts_at(t: &super::TraitDecl, recv: &Ty, args: &[Ty]) -> Vec<Bound> {
    let mut sigma = vec![(Name::new("Self"), recv.clone())];
    sigma.extend(t.params.iter().cloned().zip(args.iter().cloned()));
    t.super_dicts.iter().map(|b| b.subst(&sigma)).collect()
}

/// A substitution of type parameters and of index variables.
type ParamSubst = (Vec<(Name, Ty)>, Vec<(String, Tm)>);

/// The substitution of an implementation's type parameters and indices at
/// the types and index terms evidence names it at.
fn impl_subst(m: &super::Impl, types: &[Ty], indices: &[Tm]) -> ParamSubst {
    let sigma = m
        .type_params
        .iter()
        .map(|q| q.name)
        .zip(types.iter().cloned())
        .collect();
    let iota = m
        .indices
        .iter()
        .map(|(x, _)| x.clone())
        .zip(indices.iter().copied())
        .collect();
    (sigma, iota)
}

/// The logical parameters of an implementation's definition of the associated
/// type `n`, at the indices `own` a projection gives it.
fn assoc_iota<'a>(
    m: &'a super::Impl,
    n: &str,
    own: &'a [Tm],
) -> impl Iterator<Item = (String, Tm)> + 'a {
    lookup(&m.assoc_binders, n)
        .into_iter()
        .flatten()
        .cloned()
        .zip(own.iter().copied())
}

/// The name of the built-in implementation of `Scope` for tuples of `n`
/// scopes (`gen.scope.tuple`), by which evidence names it
/// (`Kernel.tupleScopeImplName`).
pub fn tuple_scope_impl_name(n: usize) -> String {
    format!("scope.tuple.{n}")
}

/// The name of the function that runs the member `m` (`enter` or `exit`) of
/// that implementation (`Kernel.tupleScopeName`).
pub fn tuple_scope_name(n: usize, m: &str) -> String {
    format!("{}.{m}", tuple_scope_impl_name(n))
}

/// The implementation [`tuple_scope_impl_name`] names
/// (`Kernel.Program.tupleScopeImpl`): for the tuple of its `n` parameters,
/// each bounded by `Scope`. Each associated type is the tuple of the
/// components', at the components of the key where it has one; its logical
/// members have no term here. Erasure, which makes no term and reads
/// neither indices nor a witness, gives no store: the indices are then left
/// out, and the witness stands for nothing.
pub fn tuple_scope_impl(
    p: &super::Program,
    name: &str,
    st: Option<&mut Store>,
) -> Option<super::Impl> {
    let n: usize = name.strip_prefix("scope.tuple.")?.parse().ok()?;
    if n < 2 || name != tuple_scope_impl_name(n) {
        return None;
    }
    let i = p.scope_trait.as_deref()?;
    let t = declared(&p.traits, i)?;
    let params: Vec<Ty> = (0..n)
        .map(|j| Ty::Param {
            name: format!("A{j}").into(),
        })
        .collect();
    let ty = Ty::tuple(params.clone());
    let keys = |a: &str| -> Vec<String> {
        (0..lookup(&t.assoc_params, a).map_or(0, |ps| ps.len()))
            .map(|l| format!("k{l}"))
            .collect()
    };
    let mut st = st;
    let assoc_tys = t
        .assocs
        .iter()
        .map(|a| {
            let keys = keys(a);
            let elems = params.iter().enumerate().map(|(j, u)| Ty::Assoc {
                r#trait: i.into(),
                name: (*a),
                args: [u.clone()].into(),
                indices: match st.as_deref_mut() {
                    Some(st) => keys
                        .iter()
                        .map(|k| {
                            let k = mk::var(st, k);
                            mk::field(st, k, &j.to_string())
                        })
                        .collect(),
                    None => List::new(),
                },
                evidence: super::Evidence(
                    vec![super::Ev::Bound {
                        recv: u.clone(),
                        k: 0,
                        via: List::new(),
                    }]
                    .into(),
                ),
            });
            (*a, Ty::tuple(elems.collect()))
        })
        .collect();
    let witness = match st {
        Some(st) => mk::unrepresented(st, "the logical members of a tuple of scopes"),
        None => t.interface,
    };
    Some(super::Impl {
        closed: vec![],
        name: name.to_string(),
        type_params: (0..n)
            .map(|j| TyParam {
                any_level: false,
                name: format!("A{j}").into(),
                r#const: false,
                bounds: vec![Bound::new(i)],
                maybe_linear: true,
                maybe_local: true,
                copy: false,
                byte_extent: false,
                phantom: false,
                maybe_foreign: false,
            })
            .collect(),
        indices: vec![],
        ty: ty.clone(),
        r#trait: i.to_string(),
        witness,
        args: vec![],
        trait_indices: vec![],
        assoc_tys,
        assoc_binders: t.assocs.iter().map(|a| (*a, keys(a))).collect(),
        members: ["enter", "exit"]
            .map(|m| (m.into(), tuple_scope_name(n, m).into()))
            .to_vec(),
        supers: vec![],
        argument_evidence: vec![],
        assoc_evidence: vec![],
        member_evidence: vec![],
    })
}

/// The trait `Drop`, which has the member marked as a `drop`
/// (`Kernel.Program.dropTrait`).
pub fn drop_trait(p: &super::Program) -> Option<&super::TraitDecl> {
    (p.traits.iter()).find(|t| t.members.iter().any(|m| m.1.drop_def))
}

fn is_drop_trait(p: &super::Program, i: &str) -> bool {
    declared(&p.traits, i).is_some_and(|t| t.members.iter().any(|m| m.1.drop_def))
}

/// The name evidence gives to what proves `Drop` of a type that is `Discard`
/// and has no implementation of its own (`values.drop.discard`): its values
/// go with no permission, and give nothing. Its one type is the receiver
/// (`Kernel.discardImplName`).
pub const DISCARD_IMPL: &str = "drop.discard";

/// The name of that implementation's function (`Kernel.discardDropName`).
pub const DISCARD_DROP: &str = "drop.discard.drop";

/// The evidence that a type that is `Discard` has that `Drop`.
pub fn discard_ev(t: Ty) -> super::Ev {
    super::Ev::Impl {
        name: DISCARD_IMPL.into(),
        types: vec![t].into(),
        indices: List::new(),
        reqs: List::new(),
    }
}

/// The implementation [`DISCARD_IMPL`] names (`Kernel.Program.discardImpl`).
/// As in [`tuple_scope_impl`], the witness stands for nothing without a
/// store.
pub fn discard_impl(p: &super::Program, name: &str, st: Option<&mut Store>) -> Option<super::Impl> {
    if name != DISCARD_IMPL {
        return None;
    }
    let t = drop_trait(p)?;
    let param = TyParam {
        any_level: false,
        name: "T".into(),
        r#const: false,
        bounds: vec![],
        maybe_linear: false,
        maybe_local: true,
        copy: false,
        byte_extent: false,
        phantom: false,
        maybe_foreign: false,
    };
    let assocs = t.assocs.iter().map(|a| (*a, Ty::tuple(vec![])));
    let members = (t.members.iter()).map(|(m, _)| (*m, DISCARD_DROP.into()));
    Some(super::Impl {
        closed: vec![],
        name: name.to_string(),
        ty: param.arg(),
        type_params: vec![param],
        indices: vec![],
        r#trait: t.name.clone(),
        witness: match st {
            Some(st) => mk::unrepresented(st, "the dictionary of a built-in implementation"),
            None => t.interface,
        },
        args: vec![],
        trait_indices: vec![],
        assoc_tys: assocs.collect(),
        assoc_binders: vec![],
        members: members.collect(),
        supers: vec![],
        assoc_evidence: vec![],
        argument_evidence: vec![],
        member_evidence: vec![],
    })
}

/// The evidence that an implementation's receiver meets its trait, at the
/// implementation's own parameters and indices, each bound of a parameter
/// by that bound: how its own declarations see `Self`
/// (`Kernel.Impl.selfEv`, `core.check.evidence`).
pub fn self_ev(st: &mut Store, i: &super::Impl) -> super::Ev {
    super::Ev::Impl {
        name: i.name.clone().into(),
        types: i.type_params.iter().map(TyParam::arg).collect(),
        indices: i.indices.iter().map(|(x, _)| mk::var(st, x)).collect(),
        reqs: i.type_params.iter().flat_map(bound_evs).collect(),
    }
}

/// The evidence for each bound of the type parameter `q`: that bound.
pub fn bound_evs(q: &TyParam) -> Vec<super::Ev> {
    (0..q.bounds.len())
        .map(|k| super::Ev::Bound {
            recv: Ty::Param { name: q.name },
            k,
            via: List::new(),
        })
        .collect()
}

pub fn lead(st: &mut Store, t: &super::TraitDecl) -> Vec<TyParam> {
    let indices = t.indices.iter().map(|(x, _)| mk::var(st, x)).collect();
    lead_at(t, indices)
}

/// [`lead`] with `Self`'s bound at the trait's indices `indices`: none
/// where they do not matter, as in erasure, where indices are erased.
pub fn lead_at(t: &super::TraitDecl, indices: Vec<Tm>) -> Vec<TyParam> {
    std::iter::once(TyParam {
        any_level: t.marked_params.iter().any(|p| p == "Self"),
        name: Name::new("Self"),
        r#const: false,
        bounds: vec![Bound {
            r#trait: t.name.clone().into(),
            args: t
                .params
                .iter()
                .enumerate()
                .map(|(j, &name)| {
                    if t.param_decls.get(j).is_some_and(|q| q.r#const) {
                        Ty::Const {
                            arg: super::Len::Param { name },
                        }
                    } else {
                        Ty::Param { name }
                    }
                })
                .collect(),
            indices: indices.into(),
            bindings: List::new(),
        }],
        // Any type may implement a trait, linear ones included: a default
        // body never drops a `Self` value.
        maybe_linear: true,
        maybe_local: t.maybe_local,
        copy: false,
        byte_extent: false,
        phantom: false,
        maybe_foreign: false,
    })
    .chain(t.params.iter().enumerate().map(|(j, p)| {
        if let Some(q) = t.param_decls.get(j) {
            return TyParam {
                name: *p,
                any_level: t.marked_params.contains(p),
                ..q.clone()
            };
        }
        TyParam {
            any_level: t.marked_params.contains(p),
            name: *p,
            r#const: false,
            bounds: vec![],
            maybe_linear: t.maybe_linear_params.contains(p),
            maybe_local: t.maybe_local_params.contains(p),
            copy: false,
            byte_extent: false,
            phantom: false,
            maybe_foreign: false,
        }
    }))
    .collect()
}

pub fn lookup<'a, N: PartialEq<K> + 'a, K: ?Sized, V: 'a>(
    list: impl IntoIterator<Item = &'a (N, V)>,
    key: &K,
) -> Option<&'a V> {
    list.into_iter().find(|e| e.0 == *key).map(|e| &e.1)
}

/// The name `final x` has in a `gives` block.
pub fn final_name(x: &str) -> String {
    format!("final {x}")
}

/// The names a signature binds, which its types and entries may use: its
/// type parameters, logical parameters, parameters, `needs` entries, result
/// and `gives` entries (`Kernel.binders`).
pub fn binders(sig: &super::FnSig) -> impl Iterator<Item = &str> {
    (sig.type_params.iter().map(|q| &*q.name))
        .chain(sig.generic.iter().map(|g| &*g.0))
        .chain(sig.params.iter().map(|q| &*q.0))
        .chain(sig.needs.iter().map(|n| &*n.name))
        .chain([&*sig.result])
        .chain(sig.gives.iter().map(|g| &*g.0))
}

/// Renames what `sig` binds, and the names listed as `Closed`, which are
/// some of them.
fn rename_binders(sig: &mut super::FnSig, to: impl Fn(&str) -> Option<String>) {
    for q in &mut sig.type_params {
        q.name = to(&q.name).map_or(q.name, Name::from);
    }
    (sig.generic.iter_mut().map(|g| &mut g.0))
        .chain(sig.params.iter_mut().map(|q| &mut q.0))
        .chain(sig.needs.iter_mut().flat_map(|n| {
            [&mut n.name]
                .into_iter()
                .chain(n.place.as_mut().map(|at| &mut at.0))
                .chain(n.form.as_mut())
        }))
        .chain([&mut sig.result])
        .chain(sig.gives.iter_mut().map(|g| &mut g.0))
        .chain(sig.closed.iter_mut())
        .for_each(|x| {
            if let Some(y) = to(x) {
                *x = y;
            }
        });
}

/// The variables of the types, terms and entries of `sig`.
fn note_vars(sig: &super::FnSig, st: &Store, note: &dyn Fn(&str) -> bool) {
    for b in sig.type_params.iter().flat_map(|q| &q.bounds) {
        for t in b.args.iter().chain(b.bindings.iter().map(|(_, t)| t)) {
            t.any_term_var(st, note);
        }
        for t in &b.indices {
            t.any_var(st, note);
        }
    }
    for (_, (_, t)) in &sig.params {
        t.any_term_var(st, note);
    }
    match &sig.ret {
        super::FnResult::Owned { ty } => {
            ty.any_term_var(st, note);
        }
        super::FnResult::Places { components } => {
            for (_, t) in components {
                t.any_term_var(st, note);
            }
        }
    }
    let entries = (sig.generic.iter().chain(&sig.gives).map(|(_, a)| a))
        .chain(sig.needs.iter().map(|n| &n.ty));
    for a in entries {
        a.any_var(st, note);
    }
}

/// The names `sig` binds that the types and terms put in for others
/// mention, each with the first number of primes that names nothing there
/// (`Kernel.substSig`).
fn captured(
    st: &Store,
    sig: &super::FnSig,
    types: &[(Name, Ty)],
    indices: &[(String, Tm)],
) -> Vec<(String, String)> {
    // every name put in, asked once: most types put in name nothing
    let names = std::cell::RefCell::new(vec![]);
    let note = |y: &str| {
        names.borrow_mut().push(y.to_owned());
        false
    };
    for (_, t) in types {
        t.any_name(st, &note);
    }
    for (_, t) in indices {
        t.any_var(st, &note);
    }
    let names = names.into_inner();
    if names.is_empty() {
        return vec![];
    }
    // a variable of `x`: itself, one of its type parameter's, its final value
    let mentions = |x: &str| {
        names
            .iter()
            .any(|y| is_of(y, x) || y.strip_prefix("final ") == Some(x))
    };
    let replaced =
        |x: &str| types.iter().any(|(a, _)| a == x) || indices.iter().any(|(a, _)| a == x);
    let mut out: Vec<(String, String)> = vec![];
    for x in binders(sig) {
        if replaced(x) || !mentions(x) || out.iter().any(|(c, _)| c == x) {
            continue;
        }
        let mut y = format!("{x}'");
        while mentions(&y) || replaced(&y) || binders(sig).any(|b| *b == y) {
            y.push('\'');
        }
        out.push((x.to_string(), y));
    }
    out
}

/// Is this the name of a final value (`final_name`)?
pub fn is_final(x: &str) -> bool {
    x.starts_with("final ")
}

/// What the type of a struct's field calls an earlier field `f`, or a
/// component of a tuple an earlier one, outside the struct
/// (`core.syntax.decls`). No program binds a name spelled so, and an
/// argument put in for a parameter of the struct is never taken for a field.
pub fn field_name(f: &str) -> String {
    format!("field {f}")
}

/// A name kept for what [`final_name`] and [`field_name`] name.
pub(super) fn is_reserved(x: &str) -> bool {
    is_final(x) || x.starts_with("field ")
}

pub use super::terms::mk::{app, apps, c};

pub fn unit_ty(st: &mut Store) -> Tm {
    c(st, "PUnit", &[1])
}

pub fn bool_ty(st: &mut Store) -> Tm {
    c(st, "Bool", &[])
}

/// Whether a binder of the type `t` is for a type, or for one at each value
/// of its indices, and not for a term, as a predicate is.
fn is_type_family(st: &Store, t: Tm) -> bool {
    if let View::Sort { .. } = st.tm_view(t) {
        return true;
    }
    let mut t = t;
    while let View::Pi { body, .. } = st.tm_view(t) {
        t = body;
    }
    matches!(st.tm_view(t), View::Sort { u } if u != 0)
}

/// A closed kernel term as a term of the logic: the same nodes.
pub fn embed(st: &mut Store, t: &Term) -> Tm {
    Tm::from(crate::proof_kernel::stored::intern(st, t).expect("a kernel term fits the store"))
}

/// A kernel term in the scope of `names` as a term of the logic: each
/// variable is the name at its level. A part the term repeats is read once.
fn embed_named_id(st: &mut Store, t: Id, names: &[String]) -> Tm {
    use proverb_store::terms::View::Local;
    let id = st.rewrite(
        t,
        &|i| !i.has_local(),
        &mut |st, i| match st.kernel_view(i) {
            Some(Local { level, .. }) => Some(mk::var(st, &names[level as usize]).0),
            _ => None,
        },
        &mut Default::default(),
    );
    Tm::from(id)
}

pub(crate) fn kc(name: &str, levels: &[u32]) -> Term {
    Term::Constant {
        name: name.to_string(),
        levels: levels.iter().copied().map(Into::into).collect(),
    }
}

pub(crate) fn kapps(f: Term, xs: impl IntoIterator<Item = Term>) -> Term {
    xs.into_iter().fold(f, |f, a| Term::App {
        r#fn: Box::new(f),
        arg: Box::new(a),
    })
}

pub(super) fn knat(n: impl ToString) -> Term {
    Term::Nat {
        value: n.to_string(),
    }
}

/// The prelude's name for the range of an integer type, `u8.fits` to
/// `i128.fits` (`Kernel.fitsName`): `v <= 2^W - 1`, or the magnitude of
/// `v` at most `2^(W-1) - 1` when signed.
pub fn fits_name(width: u32, signed: bool) -> String {
    format!("{}{width}.fits", if signed { "i" } else { "u" })
}

/// The snapshot type of an integer type as its domain and range: the range
/// is the prelude's named predicate (`Kernel.intParts`), which unfolds to
/// [`runtime_model::integer_snapshot`]'s, so that a proof does not restate
/// it at every projection.
pub fn int_parts(width: u32, signed: bool) -> Result<(Term, Term), String> {
    let domain = kc(runtime_model::integer_domain(width, signed)?, &[]);
    Ok((domain, kc(&fits_name(width, signed), &[])))
}

/// The snapshot type of an integer type, as a term.
pub fn int_ty(st: &mut Store, width: u32, signed: bool) -> Tm {
    let domain = match runtime_model::integer_domain(width, signed) {
        Ok(name) => name,
        Err(why) => return mk::unrepresented(st, &why),
    };
    let sigma = c(st, "PSigma", &[1, 0]);
    let ty = c(st, domain, &[]);
    let range = c(st, &fits_name(width, signed), &[]);
    apps(st, sigma, [ty, range])
}

/// `value <= max` for two numerals, decided by computation.
pub(super) fn numeral_le(value: u128, max: u128) -> Term {
    let yes = kapps(kc("Eq.refl", &[1]), [kc("Bool", &[]), kc("Bool.true", &[])]);
    kapps(kc("Nat.ble.sound", &[]), [knat(value), knat(max), yes])
}

/// The snapshot of an integer constant. A value out of range gives a term the
/// kernel rejects.
pub fn int_const(st: &mut Store, value: Integer, width: u32, signed: bool) -> Tm {
    super::tree::id(st, &super::tree::int_const(value, width, signed))
}

// ---------------------------------------------------------------------------
// The obligation of a proved primitive (`Kernel.primBound`)

/// The model of an integer operand `x` (`ops.by.prop`): the value of its
/// snapshot, a `Nat` when unsigned and an `Int` when signed.
pub fn int_model(st: &mut Store, width: u32, signed: bool, x: &str) -> Tm {
    let v = mk::var(st, x);
    int_model_of(st, width, signed, v)
}

/// The model of an integer snapshot `t`: its value.
pub fn int_model_of(st: &mut Store, width: u32, signed: bool, t: Tm) -> Tm {
    match int_parts(width, signed) {
        Ok((domain, range)) => {
            let f = c(st, "PSigma.fst", &[1, 0]);
            let (d, r) = (embed(st, &domain), embed(st, &range));
            apps(st, f, [d, r, t])
        }
        Err(e) => mk::unrepresented(st, &e),
    }
}

// Array and slice contents (RFC 0031, `Kernel.listTy` ..).

/// The elements of a list, an array or a slice: their snapshot type `E`, in
/// `Sort level`. The list is at that level too ([`Kernel::elems`]).
#[derive(Clone, Copy, Debug)]
pub struct Elems {
    pub ty: Tm,
    pub level: u32,
}

impl Elems {
    /// Elements of a type in `Type`, as all but those that hold a record of
    /// typed memory are.
    pub fn ordinary(ty: Tm) -> Elems {
        Elems { ty, level: 1 }
    }

    /// The elements one binder further in.
    fn under(self, st: &mut Store) -> Elems {
        let ty = super::terms::shift(st, self.ty, 1);
        Elems { ty, ..self }
    }
}

/// `List E`.
pub fn list_ty(st: &mut Store, e: Elems) -> Tm {
    let l = c(st, "List", &[e.level]);
    app(st, l, e.ty)
}

/// `len E xs`.
pub fn list_len(st: &mut Store, e: Elems, xs: Tm) -> Tm {
    let f = c(st, "List.length", &[e.level]);
    apps(st, f, [e.ty, xs])
}

/// What an array's snapshot proves of its list: `fun l => len E l = n`.
pub fn array_range(st: &mut Store, e: Elems, n: Tm) -> Tm {
    let domain = list_ty(st, e);
    let (nat, b0) = (c(st, "Nat", &[]), mk::bound(st, 0));
    let (e, n) = (e.under(st), super::terms::shift(st, n, 1));
    let len = list_len(st, e, b0);
    let body = eq(st, nat, len, n);
    mk::lam(st, domain, body)
}

/// A sequence's snapshot type: its list of elements of snapshot type `E`
/// with the proof that `R` holds of it, as an integer's snapshot is its
/// value with the proof of its range (`Kernel.seqTy`).
pub fn seq_ty(st: &mut Store, e: Elems, r: Tm) -> Tm {
    let f = c(st, "PSigma", &[e.level, 0]);
    let l = list_ty(st, e);
    apps(st, f, [l, r])
}

/// The two parts of a sequence's snapshot written as a pair.
fn seq_pair(st: &Store, x: Tm) -> Option<(Tm, Tm)> {
    let [_, _, l, h] = mk::args_of(st, x, "PSigma.mk")?;
    Some((l, h))
}

/// The list of a sequence's snapshot `x`: of a pair its first part, so that
/// the content of a place written over and over holds each earlier one once
/// and not once for every projection of it.
pub fn seq_list(st: &mut Store, e: Elems, r: Tm, x: Tm) -> Tm {
    if let Some((l, _)) = seq_pair(st, x) {
        return l;
    }
    let f = c(st, "PSigma.fst", &[e.level, 0]);
    let l = list_ty(st, e);
    apps(st, f, [l, r, x])
}

/// The proof a sequence's snapshot `x` carries, of `R` at its list.
pub fn seq_proof(st: &mut Store, e: Elems, r: Tm, x: Tm) -> Tm {
    if let Some((_, h)) = seq_pair(st, x) {
        return h;
    }
    let f = c(st, "PSigma.snd", &[e.level, 0]);
    let l = list_ty(st, e);
    apps(st, f, [l, r, x])
}

/// A sequence's snapshot from its list `l` and a proof `h` of `R l`.
pub fn seq_mk(st: &mut Store, e: Elems, r: Tm, l: Tm, h: Tm) -> Tm {
    let f = c(st, "PSigma.mk", &[e.level, 0]);
    let lt = list_ty(st, e);
    apps(st, f, [lt, r, l, h])
}

/// The snapshot type of an array of `n` elements of snapshot type `E`: its
/// list with the proof of its length.
pub fn array_ty(st: &mut Store, e: Elems, n: Tm) -> Tm {
    let r = array_range(st, e, n);
    seq_ty(st, e, r)
}

/// The list of an array's snapshot `x`.
pub fn array_list(st: &mut Store, e: Elems, n: Tm, x: Tm) -> Tm {
    let r = array_range(st, e, n);
    seq_list(st, e, r, x)
}

/// What a slice's snapshot proves of its list: its length fits `usize`
/// (`core.check.len`), so that `len(&p)` has a `usize` content.
pub fn slice_range(st: &mut Store, width: u32, e: Elems) -> Tm {
    let domain = list_ty(st, e);
    let fits = c(st, &fits_name(width, false), &[]);
    let b0 = mk::bound(st, 0);
    let e = e.under(st);
    let len = list_len(st, e, b0);
    let body = app(st, fits, len);
    mk::lam(st, domain, body)
}

/// The proof for text includes the result of reading the UTF-8 sequence.
pub fn text_range(st: &mut Store, width: u32) -> Tm {
    super::tree::id(st, &super::tree::text_range(width))
}

fn text_valid(st: &mut Store, xs: Tm) -> Tm {
    let zero = mk::nat(st, 0);
    let f = c(st, "Bytes.remaining", &[]);
    apps(st, f, [xs, zero])
}

/// An index model as written: of a constant's, `PSigma.fst (PSigma.mk n _)`,
/// the numeral `n` (`indexNumeral`).
fn index_numeral(st: &Store, t: Tm) -> Tm {
    let pair = mk::args_of(st, t, "PSigma.fst");
    let value = pair.and_then(|[_, _, pair]| seq_pair(st, pair));
    value.map_or(t, |(n, _)| n)
}

/// The range `lo..hi` covers an array of length `n` (`rangeCovers`,
/// `core.check.element`): `lo` is the numeral 0 and `hi` is `n`, by their
/// form.
pub fn covers(st: &mut Store, lo: Tm, hi: Tm, n: Tm) -> bool {
    index_numeral(st, lo) == mk::nat(st, 0) && index_numeral(st, hi) == index_numeral(st, n)
}

/// `fits (len xs)` from `had : len xs = n` and `f : fits n`, by the
/// prelude's lemmas, so that the proof holds `xs` only in its length.
fn whole_fits(st: &mut Store, max: Tm, e: Elems, xs: Tm, n: Tm, had: Tm, f: Tm) -> Tm {
    let len = list_len(st, e, xs);
    let of_eq = c(st, "Nat.le_of_eq'", &[]);
    let le = apps(st, of_eq, [len, n, had]);
    let trans = c(st, "Nat.le_trans", &[]);
    apps(st, trans, [len, n, max, le, f])
}

/// The snapshot type of a slice of elements of snapshot type `E`.
pub fn slice_ty(st: &mut Store, width: u32, e: Elems) -> Tm {
    let r = slice_range(st, width, e);
    seq_ty(st, e, r)
}

/// `f` applied to each element of `xs : List E`, a `List M`, by the list's
/// recursor. `E`, `M` and `f` are closed under the binders it adds.
pub fn list_map(st: &mut Store, e: Elems, m: Elems, f: Tm, xs: Tm) -> Tm {
    list_map_at(st, [e.level, m.level], e.ty, m.ty, f, xs)
}

/// Map from `List.{u} E` to `List.{v} M`, with independent element levels.
pub fn list_map_at(st: &mut Store, [u, v]: [u32; 2], e: Tm, m: Tm, f: Tm, xs: Tm) -> Tm {
    let list_e = c(st, "List", &[u]);
    let list_m = c(st, "List", &[v]);
    let (le, lm) = (app(st, list_e, e), app(st, list_m, m));
    let motive = mk::lam(st, le, lm);
    let nil = c(st, "List.Nil", &[v]);
    let nil = app(st, nil, m);
    let cons = c(st, "List.Cons", &[v]);
    let (b2, b0) = (mk::bound(st, 2), mk::bound(st, 0));
    let fx = app(st, f, b2);
    let step = apps(st, cons, [m, fx, b0]);
    let step = mk::lam(st, lm, step);
    let step = mk::lam(st, le, step);
    let step = mk::lam(st, e, step);
    let rec = c(st, "List.rec", &[u, v]);
    apps(st, rec, [e, motive, nil, step, xs])
}

/// The numeral `2^n`, for `n <= 128`.
pub fn pow2(st: &mut Store, n: u32) -> Tm {
    let n = match 1u128.checked_shl(n) {
        Some(v) => v.to_string(),
        None => "340282366920938463463374607431768211456".to_string(),
    };
    mk::nat(st, n)
}

pub fn nat(st: &mut Store, n: u128) -> Tm {
    mk::nat(st, n)
}

/// `Eq.refl A a`.
pub fn refl(st: &mut Store, a_ty: Tm, a: Tm) -> Tm {
    let r = c(st, "Eq.refl", &[1]);
    apps(st, r, [a_ty, a])
}

/// `a = b` at `A`, a type in `Type`.
pub fn eq(st: &mut Store, a_ty: Tm, a: Tm, b: Tm) -> Tm {
    let e = c(st, "Eq", &[1]);
    apps(st, e, [a_ty, a, b])
}

/// `a < b` on `Nat`, which is `a + 1 <= b`.
pub fn nat_lt(st: &mut Store, a: Tm, b: Tm) -> Tm {
    let succ = c(st, "Nat.succ", &[]);
    let a1 = app(st, succ, a);
    nat_le(st, a1, b)
}

pub fn nat_le(st: &mut Store, a: Tm, b: Tm) -> Tm {
    let le = c(st, "Nat.le", &[]);
    apps(st, le, [a, b])
}

pub fn nat_op(st: &mut Store, op: &str, a: Tm, b: Tm) -> Tm {
    let f = c(st, op, &[]);
    apps(st, f, [a, b])
}

/// `b + i * k + n`, where a negative `n` counts as `2^64 + n`
/// (`core.asm.mem.at`, `Kernel.sumOf`).
fn sum_of(st: &mut Store, base: Tm, index: Option<(Tm, u64)>, disp: i64) -> Tm {
    let mut sum = base;
    if let Some((i, k)) = index {
        let k = nat(st, k.into());
        let i = nat_op(st, "Nat.mul", i, k);
        sum = nat_op(st, "Nat.add", sum, i);
    }
    if disp != 0 {
        let n = nat(st, (disp as u64).into());
        sum = nat_op(st, "Nat.add", sum, n);
    }
    sum
}

/// The unsigned integer `e` of `w` bits, from `pf : e < 2^w`: a function
/// applied to both, whose body is checked with neither known, so a large
/// constant in `e` is never counted down (`Kernel.fittingAny`).
fn fitting(st: &mut Store, w: u32, e: Tm, pf: Tm) -> Tm {
    let (n, h) = (mk::bound(st, 1), mk::bound(st, 0));
    let (lim, max) = (nat(st, 1 << w), nat(st, (1 << w) - 1));
    let number = c(st, "Nat", &[]);
    let succ = c(st, "Nat.succ", &[]);
    let next = app(st, succ, n);
    let complete = c(st, "Nat.ble.complete", &[]);
    let less = apps(st, complete, [next, lim, h]);
    let sound = c(st, "Nat.ble.sound", &[]);
    let fits = apps(st, sound, [n, max, less]);
    let (domain, range) = int_parts(w, false).expect("the width of an integer type");
    let (domain, range) = (embed(st, &domain), embed(st, &range));
    let pair = c(st, "PSigma.mk", &[1, 0]);
    let value = apps(st, pair, [domain, range, n, fits]);
    let below = nat_lt(st, h, lim);
    let body = mk::lam(st, below, value);
    let f = mk::lam(st, number, body);
    apps(st, f, [e, pf])
}

/// `s mod 2^w`, as an unsigned integer of `w` bits (`Kernel.lowBits`).
fn low_bits(st: &mut Store, w: u32, s: Tm) -> Tm {
    let (one, lim) = (nat(st, 1), nat(st, 1 << w));
    let (refl, bool_, yes) = (
        c(st, "Eq.refl", &[1]),
        c(st, "Bool", &[]),
        c(st, "Bool.true", &[]),
    );
    let decided = apps(st, refl, [bool_, yes]);
    let sound = c(st, "Nat.ble.sound", &[]);
    let positive = apps(st, sound, [one, lim, decided]);
    let e = nat_op(st, "Nat.mod", s, lim);
    let below = c(st, "Nat.mod_lt", &[]);
    let pf = apps(st, below, [s, lim, positive]);
    fitting(st, w, e, pf)
}

/// `a % b = 0` on `Nat`.
fn multiple(st: &mut Store, a: Tm, b: Tm) -> Tm {
    let (rest, zero, number) = (nat_op(st, "Nat.mod", a, b), nat(st, 0), c(st, "Nat", &[]));
    eq(st, number, rest, zero)
}

const U8: Ty = Ty::Int {
    width: 8,
    signed: false,
    size: false,
};

/// The type of the elements of an array or a slice (`Kernel.elementOf`).
fn element_of(t: &Ty) -> Option<Ty> {
    match t {
        Ty::Array { elem, .. } | Ty::Slice { elem } => Some((**elem).clone()),
        Ty::Str => Some(U8),
        _ => None,
    }
}

/// `!p`, which is `p -> False`.
pub fn not_prop(st: &mut Store, p: Tm) -> Tm {
    let f = c(st, "False", &[]);
    mk::pi(st, p, f)
}

pub fn and_prop(st: &mut Store, p: Tm, q: Tm) -> Tm {
    let f = c(st, "And", &[]);
    apps(st, f, [p, q])
}

pub fn or_prop(st: &mut Store, p: Tm, q: Tm) -> Tm {
    let f = c(st, "Or", &[]);
    apps(st, f, [p, q])
}

/// A proposition as a logical type.
fn prop(p: Tm) -> LogicalTy {
    LogicalTy::Ty { r#type: p }
}

/// The `Int` numeral `n`.
pub fn int_lit(st: &mut Store, n: i128) -> Tm {
    if n >= 0 {
        let (f, v) = (c(st, "Int.ofNat", &[]), nat(st, n as u128));
        app(st, f, v)
    } else {
        let (f, v) = (c(st, "Int.negSucc", &[]), nat(st, n.unsigned_abs() - 1));
        app(st, f, v)
    }
}

/// `-2^(w - 1)` as an `Int` numeral, for `w <= 128`.
pub fn int_min(st: &mut Store, width: u32) -> Tm {
    // `Int.negSucc (2^(w-1) - 1)`
    let m = (1u128 << (width - 1)) - 1;
    let (f, v) = (c(st, "Int.negSucc", &[]), nat(st, m));
    app(st, f, v)
}

/// `Int.ofNat n`, an `Int` from a `Nat` term.
pub fn int_of_nat(st: &mut Store, n: Tm) -> Tm {
    let f = c(st, "Int.ofNat", &[]);
    app(st, f, n)
}

/// `pow2 n`, the prelude's `2^n`, which shifts are stated with.
pub fn pow2_of(st: &mut Store, n: Tm) -> Tm {
    let f = c(st, "pow2", &[]);
    app(st, f, n)
}

/// `-2^(W-1) <= r && r < 2^(W-1)`: `r` fits the signed type of width `w`,
/// with the prelude's `Int.le` and `Int.lt` (`CoreSpec.Integers`).
pub fn signed_fits(st: &mut Store, width: u32, r: Tm) -> Tm {
    let (le, lt) = (c(st, "Int.le", &[]), c(st, "Int.lt", &[]));
    let min = int_min(st, width);
    let p = pow2(st, width - 1);
    let hi = int_of_nat(st, p);
    let lo = apps(st, le, [min, r]);
    let hi = apps(st, lt, [r, hi]);
    and_prop(st, lo, hi)
}

// ---------------------------------------------------------------------------
// Substitution

/// A substitution by name as one by symbol.
fn syms(st: &mut Store, s: &[(String, Tm)]) -> Vec<(Sym, TmId)> {
    s.iter().map(|(x, t)| (st.sym(x), *t)).collect()
}

impl TmId {
    /// Replace variables by terms; binders are indices, so nothing is captured.
    pub fn subst(self, st: &mut Store, s: &[(String, Tm)]) -> Tm {
        if s.is_empty() || !st.info(self.0).has_var() {
            return self;
        }
        let ss = syms(st, s);
        super::terms::subst(st, self, &ss)
    }

    /// Read each component of a variable that `s` gives a record as that
    /// record's component ([`super::terms::read_parts`]).
    pub fn read_parts(self, st: &mut Store, s: &[(String, Tm)]) -> Tm {
        if s.is_empty() || !st.info(self.0).has_var() {
            return self;
        }
        let ss = syms(st, s);
        super::terms::read_parts(st, self, &ss)
    }

    pub fn any_var(self, st: &Store, p: &dyn Fn(&str) -> bool) -> bool {
        super::terms::any_var(st, self, p)
    }

    /// Replace each `hole i` and `now i x` whose `i` has an entry in `fs`
    /// (`elab.hole`).
    pub fn fill(self, st: &mut Store, fs: &[(u32, Tm)]) -> Tm {
        self.fill_values(st, &LayeredVec::new(), fs)
    }

    /// [`Self::fill`] where `fs` gives current values, whose structs'
    /// snapshot types are among `snaps`.
    pub fn fill_values(self, st: &mut Store, snaps: &LayeredVec<SnapDecl>, fs: &[(u32, Tm)]) -> Tm {
        super::terms::fill(st, self, snaps, fs)
    }

    /// The holes (`None`) and current values (`Some(x)`) of the term, by
    /// id, in order.
    pub fn holes(self, st: &Store) -> Vec<(u32, Option<String>)> {
        super::terms::holes(st, self)
            .into_iter()
            .map(|(i, x)| (i, x.map(|x| st.name(x).to_string())))
            .collect()
    }
}

impl ShapeId {
    pub fn subst(self, st: &mut Store, s: &[(String, Tm)]) -> Shape {
        ShapeId(TmId(self.0).subst(st, s).0)
    }

    fn fill_by(
        self,
        st: &mut Store,
        snaps: &LayeredVec<SnapDecl>,
        of: &dyn Fn(u32) -> Option<Tm>,
    ) -> Shape {
        ShapeId(super::terms::fill_by(st, TmId(self.0), snaps, of).0)
    }

    fn any_var(self, st: &Store, p: &dyn Fn(&str) -> bool) -> bool {
        TmId(self.0).any_var(st, p)
    }

    /// The snapshot type as a term.
    pub fn as_type(self, st: &mut Store) -> Tm {
        match st.shape_view(self) {
            ShapeView::Scalar { r#type } | ShapeView::Proof { prop: r#type } => r#type,
            _ => mk::shape_ty(st, self),
        }
    }
}

impl LogicalTy {
    /// The shape of a snapshot type, also a defined variable's.
    pub fn shape(&self) -> Option<Shape> {
        match self {
            LogicalTy::Snap { s } => Some(*s),
            LogicalTy::Defined { r#type, .. } => r#type.shape(),
            _ => None,
        }
    }

    fn subst_at(&self, st: &mut Store, s: &[(String, Tm)], levels: &[u32]) -> LogicalTy {
        if let LogicalTy::Ty { r#type } = self
            && let Some(t) = super::levels::instantiate(st, *r#type, levels)
        {
            return LogicalTy::Ty {
                r#type: t.subst(st, s),
            };
        }
        self.subst(st, s)
    }

    pub fn subst(&self, st: &mut Store, s: &[(String, Tm)]) -> LogicalTy {
        match self {
            LogicalTy::Ty { r#type } => LogicalTy::Ty {
                r#type: r#type.subst(st, s),
            },
            LogicalTy::Snap { s: shape } => LogicalTy::Snap {
                s: shape.subst(st, s),
            },
            LogicalTy::None => LogicalTy::None,
            LogicalTy::Defined { r#type, value } => LogicalTy::Defined {
                r#type: std::sync::Arc::new(r#type.subst(st, s)),
                value: value.subst(st, s),
            },
        }
    }

    /// The type with each index free at binder depth `d` replaced by `f`
    /// (`terms::map_free`).
    pub fn map_free(
        &self,
        st: &mut Store,
        d: u32,
        f: &mut dyn FnMut(&mut Store, u32, u32) -> Tm,
    ) -> LogicalTy {
        use super::terms::{map_free, map_free_shape};
        match self {
            LogicalTy::Ty { r#type } => LogicalTy::Ty {
                r#type: map_free(st, *r#type, d, f),
            },
            LogicalTy::Snap { s } => LogicalTy::Snap {
                s: map_free_shape(st, *s, d, f),
            },
            LogicalTy::Defined { r#type, value } => LogicalTy::Defined {
                r#type: std::sync::Arc::new(r#type.map_free(st, d, f)),
                value: map_free(st, *value, d, f),
            },
            LogicalTy::None => self.clone(),
        }
    }

    pub fn any_var(&self, st: &Store, p: &dyn Fn(&str) -> bool) -> bool {
        match self {
            LogicalTy::Ty { r#type } => r#type.any_var(st, p),
            LogicalTy::Snap { s } => s.any_var(st, p),
            LogicalTy::None => false,
            LogicalTy::Defined { r#type, value } => r#type.any_var(st, p) || value.any_var(st, p),
        }
    }

    /// Replace holes and current values by id (`Tm::fill`).
    pub fn fill(&self, st: &mut Store, fs: &[(u32, Tm)]) -> LogicalTy {
        self.fill_values(st, &LayeredVec::new(), fs)
    }

    /// [`Tm::fill_values`] in the type.
    pub fn fill_values(
        &self,
        st: &mut Store,
        snaps: &LayeredVec<SnapDecl>,
        fs: &[(u32, Tm)],
    ) -> LogicalTy {
        self.fill_by(st, snaps, &|i| fs.iter().find(|e| e.0 == i).map(|e| e.1))
    }

    /// [`Self::fill_values`] with what `of` gives for each number.
    pub(super) fn fill_by(
        &self,
        st: &mut Store,
        snaps: &LayeredVec<SnapDecl>,
        of: &dyn Fn(u32) -> Option<Tm>,
    ) -> LogicalTy {
        match self {
            LogicalTy::Ty { r#type } => LogicalTy::Ty {
                r#type: super::terms::fill_by(st, *r#type, snaps, of),
            },
            LogicalTy::Snap { s } => LogicalTy::Snap {
                s: s.fill_by(st, snaps, of),
            },
            LogicalTy::Defined { r#type, value } => LogicalTy::Defined {
                r#type: std::sync::Arc::new(r#type.fill_by(st, snaps, of)),
                value: super::terms::fill_by(st, *value, snaps, of),
            },
            t => t.clone(),
        }
    }

    /// Adds the names of the variables the type mentions.
    pub fn variables(&self, st: &Store, out: &mut BTreeSet<String>) {
        match self {
            LogicalTy::Ty { r#type } => super::terms::variables(st, r#type.0, out),
            LogicalTy::Snap { s } => super::terms::variables(st, s.0, out),
            LogicalTy::None => {}
            LogicalTy::Defined { r#type, value } => {
                r#type.variables(st, out);
                super::terms::variables(st, value.0, out);
            }
        }
    }

    /// The holes and current values of the type (`Tm::holes`).
    pub fn holes(&self, st: &Store) -> Vec<(u32, Option<String>)> {
        match self {
            LogicalTy::Ty { r#type } => r#type.holes(st),
            LogicalTy::Snap { s } => TmId(s.0).holes(st),
            LogicalTy::Defined { r#type, value } => {
                let mut out = r#type.holes(st);
                out.extend(value.holes(st));
                out
            }
            _ => vec![],
        }
    }
}

/// Whether `t` carries evidence, or names an associated type and may:
/// where not, replacing its parameters needs none ([`Kernel::decl_ty_at`]).
fn carries_evidence(t: &Ty) -> bool {
    let any = |ts: &[Ty]| ts.iter().any(carries_evidence);
    match t {
        Ty::Assoc { .. } => true,
        Ty::Ptr { target: t }
        | Ty::Static { target: t }
        | Ty::Slice { elem: t }
        | Ty::Array { elem: t, .. }
        | Ty::Any { body: t, .. } => carries_evidence(t),
        Ty::Tuple { elems, .. } => any(elems),
        Ty::Named { args, evidence, .. } => !evidence.is_empty() || any(args),
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            carries_evidence(ret) || any(params)
        }
        Ty::Logical { form, .. } => form.any(&mut carries_evidence),
        _ => false,
    }
}

impl super::Evidence {
    /// `Ty::map_free` on the types and terms of each piece (`Ev.mapAt`), so
    /// that it stays evidence for the type that carries it.
    fn map_free(
        &self,
        st: &mut Store,
        d: u32,
        f: &mut dyn FnMut(&mut Store, u32, u32) -> Tm,
    ) -> super::Evidence {
        super::Evidence(self.0.iter().map(|e| e.map_free(st, d, f)).collect())
    }
}

impl super::Ev {
    fn map_free(
        &self,
        st: &mut Store,
        d: u32,
        f: &mut dyn FnMut(&mut Store, u32, u32) -> Tm,
    ) -> super::Ev {
        match self {
            super::Ev::Impl {
                name,
                types,
                indices,
                reqs,
            } => super::Ev::Impl {
                name: *name,
                types: types.iter().map(|t| t.map_free(st, d, f)).collect(),
                indices: indices
                    .iter()
                    .map(|t| super::terms::map_free(st, *t, d, f))
                    .collect(),
                reqs: reqs.iter().map(|e| e.map_free(st, d, f)).collect(),
            },
            super::Ev::Bound { recv, k, via } => super::Ev::Bound {
                recv: recv.map_free(st, d, f),
                k: *k,
                via: via.clone(),
            },
        }
    }
}

/// The types whose values a value of `t` holds or points to, where `t` is
/// built in. A pointer to a function holds none of those it takes.
fn held_in(t: &Ty) -> &[Ty] {
    match t {
        Ty::Ptr { target: t }
        | Ty::Slice { elem: t }
        | Ty::Array { elem: t, .. }
        | Ty::Any { body: t, .. } => std::slice::from_ref(t),
        Ty::Tuple { elems, .. } => elems,
        _ => &[],
    }
}

impl Ty {
    /// The tuple of `elems`, none of them a proof.
    pub fn tuple(elems: Vec<Ty>) -> Ty {
        Ty::Tuple {
            elems: elems.into(),
            proofs: List::new(),
        }
    }

    /// The unit type `()`.
    pub fn unit() -> Ty {
        Ty::tuple(vec![])
    }

    /// The type with each index free at binder depth `d` in its terms
    /// replaced by `f` (`terms::map_free`). Element `i` of a tuple is under
    /// the binders of the `i` elements before it.
    pub fn map_free(
        &self,
        st: &mut Store,
        d: u32,
        f: &mut dyn FnMut(&mut Store, u32, u32) -> Tm,
    ) -> Ty {
        let one = |st: &mut Store, t: &Ty, f: &mut dyn FnMut(&mut Store, u32, u32) -> Tm| {
            Box::new(t.map_free(st, d, f))
        };
        match self {
            Ty::Ptr { target } => Ty::Ptr {
                target: one(st, target, f),
            },
            Ty::Static { target } => Ty::Static {
                target: one(st, target, f),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: one(st, elem, f),
                len: len.clone(),
            },
            Ty::Slice { elem } => Ty::Slice {
                elem: one(st, elem, f),
            },
            Ty::Tuple { elems, proofs } => Ty::Tuple {
                elems: elems
                    .iter()
                    .enumerate()
                    .map(|(i, u)| u.map_free(st, d + i as u32, f))
                    .collect(),
                proofs: proofs.clone(),
            },
            Ty::Named {
                name,
                args,
                indices,
                evidence,
            } => Ty::Named {
                name: *name,
                args: args.iter().map(|u| u.map_free(st, d, f)).collect(),
                indices: indices
                    .iter()
                    .map(|t| super::terms::map_free(st, *t, d, f))
                    .collect(),
                evidence: evidence.map_free(st, d, f),
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: params.iter().map(|u| u.map_free(st, d, f)).collect(),
                ret: one(st, ret, f),
            },
            Ty::ExternFn { modes, params, ret } => Ty::ExternFn {
                modes: modes.clone(),
                params: params.iter().map(|u| u.map_free(st, d, f)).collect(),
                ret: one(st, ret, f),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
                evidence,
            } => Ty::Assoc {
                r#trait: *r#trait,
                name: *name,
                args: args.iter().map(|u| u.map_free(st, d, f)).collect(),
                indices: indices
                    .iter()
                    .map(|t| super::terms::map_free(st, *t, d, f))
                    .collect(),
                evidence: evidence.map_free(st, d, f),
            },
            Ty::Logical { ty, form } => Ty::Logical {
                ty: ty.map_free(st, d, f),
                form: form.map(&mut |t| t.map_free(st, d, f)),
            },
            Ty::Any {
                binders,
                logicals,
                body,
            } => Ty::Any {
                binders: binders
                    .iter()
                    .map(|(bounds, b)| {
                        let bounds = bounds
                            .iter()
                            .map(|b| b.map(|u| u.map_free(st, d, f)))
                            .collect();
                        (bounds, *b)
                    })
                    .collect(),
                logicals: logicals.iter().map(|a| a.map_free(st, d, f)).collect(),
                body: one(st, body, f),
            },
            _ => self.clone(),
        }
    }

    /// Element `i` of the tuple `elems`, outside the tuple: each element
    /// before it that it mentions as a bound variable named by its
    /// position, as a struct's field names an earlier one
    /// (`types.tuple.dependent`).
    pub fn tuple_element(st: &mut Store, elems: &[Ty], i: usize) -> Ty {
        Self::tuple_element_named(st, elems, i, &|k| field_name(&k.to_string()))
    }

    /// [`Ty::tuple_element`], with `name` naming the earlier elements.
    pub(super) fn tuple_element_named(
        st: &mut Store,
        elems: &[Ty],
        i: usize,
        name: &dyn Fn(usize) -> String,
    ) -> Ty {
        let n = i as u32;
        elems[i].map_free(st, 0, &mut |st, j, d| {
            if j < n {
                mk::var(st, &name(i - 1 - j as usize))
            } else {
                mk::bound(st, j - n + d)
            }
        })
    }

    /// The type with `f` applied to each piece of evidence it carries, `st`
    /// whatever context `f` works in (the store, or nothing), the `ev` of
    /// `CTy.subst`: a substitution that carries evidence maps the
    /// type's own evidence before its parameters are replaced, so the
    /// evidence of the types replacing them is left as it is
    /// (`core.check.evidence`).
    pub fn map_ev<C: ?Sized>(
        &self,
        st: &mut C,
        f: &mut dyn FnMut(&mut C, &super::Ev) -> super::Ev,
    ) -> Ty {
        let all = |st: &mut C, ts: &[Ty], f: &mut dyn FnMut(&mut C, &super::Ev) -> super::Ev| {
            ts.iter().map(|t| t.map_ev(st, f)).collect::<Vec<_>>()
        };
        let evs = |st: &mut C,
                   es: &super::Evidence,
                   f: &mut dyn FnMut(&mut C, &super::Ev) -> super::Ev| {
            super::Evidence(es.0.iter().map(|e| f(st, e)).collect())
        };
        match self {
            Ty::Ptr { target } => Ty::Ptr {
                target: Box::new(target.map_ev(st, f)),
            },
            Ty::Static { target } => Ty::Static {
                target: Box::new(target.map_ev(st, f)),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: Box::new(elem.map_ev(st, f)),
                len: len.clone(),
            },
            Ty::Slice { elem } => Ty::Slice {
                elem: Box::new(elem.map_ev(st, f)),
            },
            Ty::Tuple { elems, proofs } => Ty::Tuple {
                elems: all(st, elems, f).into(),
                proofs: proofs.clone(),
            },
            Ty::Named {
                name,
                args,
                indices,
                evidence,
            } => Ty::Named {
                name: *name,
                args: all(st, args, f).into(),
                indices: indices.clone(),
                evidence: evs(st, evidence, f),
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(st, params, f).into(),
                ret: Box::new(ret.map_ev(st, f)),
            },
            Ty::ExternFn { modes, params, ret } => Ty::ExternFn {
                modes: modes.clone(),
                params: all(st, params, f).into(),
                ret: Box::new(ret.map_ev(st, f)),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
                evidence,
            } => Ty::Assoc {
                r#trait: *r#trait,
                name: *name,
                args: all(st, args, f).into(),
                indices: indices.clone(),
                evidence: evs(st, evidence, f),
            },
            Ty::Any {
                binders,
                logicals,
                body,
            } => Ty::Any {
                binders: binders
                    .iter()
                    .map(|(bounds, d)| {
                        let bounds = bounds.iter().map(|b| b.map(|t| t.map_ev(st, f))).collect();
                        (bounds, *d)
                    })
                    .collect(),
                logicals: logicals.clone(),
                body: Box::new(body.map_ev(st, f)),
            },
            Ty::Logical { ty, form } => Ty::Logical {
                ty: ty.clone(),
                form: form.map(&mut |t| t.map_ev(st, f)),
            },
            _ => self.clone(),
        }
    }

    /// The type with type and const parameters replaced, its terms as they
    /// are.
    pub fn subst_types(&self, types: &[(Name, Ty)]) -> Ty {
        if types.is_empty() {
            return self.clone();
        }
        let one = |t: &Ty| Box::new(t.subst_types(types));
        let all = |ts: &[Ty]| ts.iter().map(|t| t.subst_types(types)).collect::<Vec<_>>();
        match self {
            Ty::Ptr { target } => Ty::Ptr {
                target: one(target),
            },
            Ty::Static { target } => Ty::Static {
                target: one(target),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: one(elem),
                len: len.subst(types),
            },
            Ty::Const { arg } => Ty::Const {
                arg: arg.subst(types),
            },
            Ty::Slice { elem } => Ty::Slice { elem: one(elem) },
            Ty::Tuple { elems, proofs } => Ty::Tuple {
                elems: all(elems).into(),
                proofs: proofs.clone(),
            },
            Ty::Named {
                name,
                args,
                indices,
                evidence,
            } => Ty::Named {
                name: *name,
                args: all(args).into(),
                indices: indices.clone(),
                evidence: evidence.clone(),
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(params).into(),
                ret: one(ret),
            },
            Ty::ExternFn { modes, params, ret } => Ty::ExternFn {
                modes: modes.clone(),
                params: all(params).into(),
                ret: one(ret),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
                evidence,
            } => Ty::Assoc {
                r#trait: *r#trait,
                name: *name,
                args: all(args).into(),
                indices: indices.clone(),
                evidence: evidence.clone(),
            },
            Ty::Param { name } => lookup(types, name.as_str())
                .cloned()
                .unwrap_or_else(|| self.clone()),
            Ty::Any {
                binders,
                logicals,
                body,
            } => Ty::Any {
                binders: binders
                    .iter()
                    .map(|(bounds, d)| {
                        let bounds = bounds.iter().map(|b| b.map(|t| t.subst_types(types)));
                        (bounds.collect(), *d)
                    })
                    .collect(),
                logicals: logicals.clone(),
                body: one(body),
            },
            Ty::Logical { ty, form } => Ty::Logical {
                ty: ty.clone(),
                form: form.map(&mut |t| t.subst_types(types)),
            },
            _ => self.clone(),
        }
    }

    /// The type with type parameters replaced and the terms in it
    /// substituted. A type put in for a parameter is the caller's own, so
    /// nothing in it is replaced.
    pub fn subst(&self, st: &mut Store, types: &[(Name, Ty)], s: &[(String, Tm)]) -> Ty {
        self.subst_at(st, types, s, &[])
    }

    /// Instantiate a declaration's levels inside logical components of
    /// a result before putting the caller's types and terms in their place.
    pub fn subst_at(
        &self,
        st: &mut Store,
        types: &[(Name, Ty)],
        s: &[(String, Tm)],
        levels: &[u32],
    ) -> Ty {
        if s.is_empty() && levels.is_empty() {
            return self.subst_types(types);
        }
        let one = |st: &mut Store, t: &Ty| Box::new(t.subst_at(st, types, s, levels));
        let all = |st: &mut Store, ts: &[Ty]| {
            ts.iter()
                .map(|t| t.subst_at(st, types, s, levels))
                .collect::<Vec<_>>()
        };
        let terms =
            |st: &mut Store, ts: &[Tm]| ts.iter().map(|t| t.subst(st, s)).collect::<Vec<_>>();
        match self {
            Ty::Ptr { target } => Ty::Ptr {
                target: one(st, target),
            },
            Ty::Static { target } => Ty::Static {
                target: one(st, target),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: one(st, elem),
                len: len.subst(types),
            },
            Ty::Const { arg } => Ty::Const {
                arg: arg.subst(types),
            },
            Ty::Slice { elem } => Ty::Slice {
                elem: one(st, elem),
            },
            Ty::Tuple { elems, proofs } => Ty::Tuple {
                elems: all(st, elems).into(),
                proofs: proofs.clone(),
            },
            Ty::Named {
                name,
                args,
                indices,
                evidence,
            } => Ty::Named {
                name: *name,
                args: all(st, args).into(),
                indices: terms(st, indices).into(),
                evidence: evidence.clone(),
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(st, params).into(),
                ret: one(st, ret),
            },
            Ty::ExternFn { modes, params, ret } => Ty::ExternFn {
                modes: modes.clone(),
                params: all(st, params).into(),
                ret: one(st, ret),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
                evidence,
            } => Ty::Assoc {
                r#trait: *r#trait,
                name: *name,
                args: all(st, args).into(),
                indices: terms(st, indices).into(),
                evidence: evidence.clone(),
            },
            Ty::Param { name } => lookup(types, name.as_str())
                .cloned()
                .unwrap_or_else(|| self.clone()),
            Ty::Logical { ty, form } => Ty::Logical {
                ty: ty.subst_at(st, s, levels),
                form: form.map(&mut |t| t.subst_at(st, types, s, levels)),
            },
            Ty::Any {
                binders,
                logicals,
                body,
            } => Ty::Any {
                binders: binders
                    .iter()
                    .map(|(bounds, d)| {
                        let bounds = bounds
                            .iter()
                            .map(|b| b.map(|t| t.subst(st, types, s)))
                            .collect();
                        (bounds, *d)
                    })
                    .collect(),
                logicals: logicals.iter().map(|a| a.subst_at(st, s, levels)).collect(),
                body: one(st, body),
            },
            _ => self.clone(),
        }
    }

    pub fn unsized_(&self) -> bool {
        matches!(self, Ty::Slice { .. } | Ty::Str)
    }

    /// A value of the type is copied by a read (`core.check.copy`).
    pub fn is_logical(&self) -> bool {
        match self {
            Ty::Logical { .. } => true,
            // a logical trait value type (`core.any.held`)
            Ty::Any { body, .. } => matches!(**body, Ty::Logical { .. }),
            _ => false,
        }
    }
}

// ---------------------------------------------------------------------------
// The program as the logic sees it

/// Distinguish repeated applications before substituting actual types
/// (`Kernel.slotTrait`). Keep the original name for a single application.
pub fn slot_trait(i: &str, n: usize) -> String {
    if n == 0 {
        i.to_owned()
    } else {
        format!("{i}$bound{n}")
    }
}

/// Where a walk stands that asks what a type argument's variables are
/// (`Kernel.varTerms`): its snapshot and model types are those `at` gives,
/// its model function the one composed from `read`.
#[derive(Clone, Copy)]
pub(super) struct Walk<'a> {
    read: &'a Within<'a>,
    at: &'a Within<'a>,
}

impl Walk<'_> {
    /// Outside every type.
    pub(super) const TOP: Walk<'static> = Walk {
        read: &Within::TOP,
        at: &Within::TOP,
    };
}

/// The logical variable for the bound `a: I`.
pub fn dict_name(a: &str, i: &str) -> String {
    // these names are made at every use of a type parameter, so formatting
    // them would show in the time to check std
    [a, "::", i].concat()
}

/// The logical variable for the snapshot type of the associated type
/// `a::N` of the bound `a: I` (`Kernel.assocName`, `core.ty.assoc`).
pub fn assoc_name(a: &str, i: &str, n: &str) -> String {
    [a, "::", i, "::", n].concat()
}

/// The logical variable for the model type of the type variable `a`, a
/// type parameter or an associated type of one (`Kernel.modelName`).
pub fn model_name(a: &str) -> String {
    [a, "::model"].concat()
}

/// The logical variable for the function from `a`'s snapshots to its
/// models (`Kernel.modelFnName`).
pub fn model_fn_name(a: &str) -> String {
    [a, "::model_of"].concat()
}

/// The logical variable for the layout of the type variable `a`
/// ([`Kernel::layout`], `Kernel.layoutName`): what a proof about
/// `size_of<a>()` names, since two types with one snapshot type can differ
/// in size (`mach.value`).
pub fn layout_name(a: &str) -> String {
    [a, "::layout"].concat()
}

/// The observation of the active variant has to be instantiated at
/// the source type, even where two types share their shape or layout.
pub fn storage_name(a: &str) -> String {
    [a, "::common_storage"].concat()
}

/// The variables of a type parameter whose bytes a view may read, after its
/// name: the alignment of its place, the size of a value and which sizes
/// fit one (`Kernel.extentTerms`).
const EXTENT: [&str; 3] = ["place_align", "value_size", "fits_bytes"];

/// `Kernel.storageType`, before interning.
pub fn storage_type(snap: super::TmTree) -> super::TmTree {
    use super::tree as tr;
    let nat = tr::c("Nat", &[]);
    let bytes = tr::list_ty(tr::Elems::ordinary(tr::int_ty(8, false)));
    tr::pi(
        bytes.clone(),
        tr::pi(snap, tr::pi(nat.clone(), tr::pi(nat, bytes))),
    )
}

/// The logical variable for the exact type of the type variable `a`
/// ([`Kernel::exact`], `core.type.exact`, `Kernel.exactName`), a function of
/// the type that holds the parts of the tuple types around `a`.
pub fn exact_name(a: &str) -> String {
    ExactAs::Itself.name(a)
}

/// What an exact type is of, at a type `T` (`Kernel.exactNames`). At a type
/// parameter each is a variable, since what the last three come to depends on
/// what the parameter is ([`form::normal`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum ExactAs {
    /// Of `T`.
    Itself,
    /// Of the form of `Snap<T>`, as an argument of a type.
    Snap,
    /// Of the form of `ModelOf<T>`.
    Model,
    /// Of the form of `T` as an argument of a type of the logic.
    Argument,
}

impl ExactAs {
    pub const ALL: [ExactAs; 4] = [
        ExactAs::Itself,
        ExactAs::Snap,
        ExactAs::Model,
        ExactAs::Argument,
    ];

    /// The logical variable for it that goes with the type variable `a`.
    pub fn name(self, a: &str) -> String {
        let of = match self {
            ExactAs::Itself => "::exact",
            ExactAs::Snap => "::exact_snap",
            ExactAs::Model => "::exact_model",
            ExactAs::Argument => "::exact_self",
        };
        [a, of].concat()
    }
}

/// The logical variable for the proof that the const parameter `n`, a
/// number, fits `usize` (`core.check.const`, `Kernel.fitsVar`).
pub fn fits_var(n: &str) -> String {
    [n, "::fits"].concat()
}

/// `usize`'s largest value at `width` bits.
pub(super) fn usize_max(width: u32) -> u128 {
    (1u128 << width) - 1
}

/// What the const parameter `a` brings into the logical context
/// (`core.check.const`): the number, and the proof that it fits `usize`. The
/// number is a `Nat`, as an array's length and an index of a type are, so
/// that the types of a use are the ones written with its argument
/// (`Kernel.constVarContext`).
fn const_var_context(st: &mut Store, width: u32, a: &str) -> [(String, LogicalTy); 2] {
    let nat = c(st, "Nat", &[]);
    let fits = c(st, &fits_name(width, false), &[]);
    let n = mk::var(st, a);
    let fits = app(st, fits, n);
    [
        (a.to_string(), LogicalTy::Ty { r#type: nat }),
        (fits_var(a), LogicalTy::Ty { r#type: fits }),
    ]
}

/// A const argument's number (`Kernel.lenTm`).
pub fn len_term(st: &mut Store, n: &Len) -> Tm {
    match n {
        Len::Lit { n } => mk::nat(st, n),
        Len::Param { name } => mk::var(st, name),
    }
}

/// The constructor `v` of the inductive type `t`, at `t`'s arguments
/// (`Kernel.ctorOf`).
fn ctor_of(st: &mut Store, t: Tm, v: &str) -> Option<Tm> {
    let (head, args) = mk::spine(st, t);
    let View::Const { name, levels } = st.tm_view(head) else {
        return None;
    };
    let name = format!("{}.{v}", st.name(name));
    let us = st.items(levels).to_vec();
    let ctor = c(st, &name, &us);
    Some(apps(st, ctor, args))
}

/// What a const parameter `a` replaced by the argument `n` puts for the
/// variables of [`const_var_context`] (`Kernel.constVarTerms`).
fn const_var_terms(st: &mut Store, width: u32, a: &str, n: &Len) -> [(String, Tm); 2] {
    let fits = match n {
        Len::Lit { n } => embed(st, &numeral_le(u128::from(*n), usize_max(width))),
        Len::Param { name } => mk::var(st, &fits_var(name)),
    };
    [(a.to_string(), len_term(st, n)), (fits_var(a), fits)]
}

/// The logical variables of the parameters `types` replaces by other type
/// parameters, renamed to theirs, for [`Bound::subst_all`]
/// (`Kernel.paramRenaming`). A parameter replaced by any other type keeps
/// its variables: those sites substitute types alone.
pub(super) fn param_renaming(st: &mut Store, types: &[(Name, Ty)]) -> Vec<(String, Tm)> {
    let mut out: Vec<(String, Tm)> = vec![];
    for (a, t) in types {
        let b = match t {
            Ty::Param { name: b } => b,
            Ty::Const {
                arg: Len::Param { name: b },
            } => {
                out.push((a.to_string(), mk::var(st, b)));
                out.push((fits_var(a), mk::var(st, &fits_var(b))));
                continue;
            }
            _ => continue,
        };
        if a == b {
            continue;
        }
        out.push((a.to_string(), mk::var(st, b)));
        out.push((model_name(a), mk::var(st, &model_name(b))));
        out.push((model_fn_name(a), mk::var(st, &model_fn_name(b))));
        out.push((layout_name(a), mk::var(st, &layout_name(b))));
        out.extend(ExactAs::ALL.map(|x| (x.name(a), mk::var(st, &x.name(b)))));
    }
    out
}

/// Whether `x` is a [`model_fn_name`].
pub fn is_model_fn_name(x: &str) -> bool {
    x.ends_with("::model_of")
}

/// A type variable's snapshot type, model type, model function layout and exact type
/// at the pointer width `w` (`Kernel.typeVarContext`).
fn type_var_context(st: &mut Store, w: u32, v: &str, [u, m]: [u32; 2]) -> [(String, LogicalTy); 8] {
    let sort = mk::sort(st, u);
    let model_sort = mk::sort(st, m);
    let layout = super::tree::id(st, &super::layout::layout_type(w));
    let (dom, body) = (mk::var(st, v), mk::var(st, &model_name(v)));
    let f = mk::pi(st, dom, body);
    let exact = super::exact::exact_var_type(st);
    let [e, snap, model, argument] =
        ExactAs::ALL.map(|x| (x.name(v), LogicalTy::Ty { r#type: exact }));
    [
        (v.to_string(), LogicalTy::Ty { r#type: sort }),
        (model_name(v), LogicalTy::Ty { r#type: model_sort }),
        (model_fn_name(v), LogicalTy::Ty { r#type: f }),
        (layout_name(v), LogicalTy::Ty { r#type: layout }),
        e,
        snap,
        model,
        argument,
    ]
}

/// The variables of an associated type of a type variable that takes
/// logical parameters of types `As` (`gen.assoc`): each a function of the
/// indices, the model function taking them before the snapshot
/// (`Kernel.indexedVarContext`).
fn indexed_var_context(
    st: &mut Store,
    w: u32,
    v: &str,
    as_: &[Tm],
    [u, m]: [u32; 2],
) -> [(String, LogicalTy); 8] {
    let n = as_.len() as u32;
    let pis = |st: &mut Store, body: Tm| as_.iter().rev().fold(body, |b, a| mk::pi(st, *a, b));
    let args = |st: &mut Store, lift: u32| -> Vec<Tm> {
        (0..n).rev().map(|j| mk::bound(st, j + lift)).collect()
    };
    let sort = mk::sort(st, u);
    let ty = pis(st, sort);
    let model_sort = mk::sort(st, m);
    let model_ty = pis(st, model_sort);
    let layout = super::tree::id(st, &super::layout::layout_type(w));
    let layout = pis(st, layout);
    let exact = super::exact::exact_var_type(st);
    let exact = pis(st, exact);
    let [e, snap, model, argument] =
        ExactAs::ALL.map(|x| (x.name(v), LogicalTy::Ty { r#type: exact }));
    let (fv, fm) = (mk::var(st, v), mk::var(st, &model_name(v)));
    let (a0, a1) = (args(st, 0), args(st, 1));
    let dom = mk::apps(st, fv, a0);
    let cod = mk::apps(st, fm, a1);
    let f = mk::pi(st, dom, cod);
    let f = pis(st, f);
    [
        (v.to_string(), LogicalTy::Ty { r#type: ty }),
        (model_name(v), LogicalTy::Ty { r#type: model_ty }),
        (model_fn_name(v), LogicalTy::Ty { r#type: f }),
        (layout_name(v), LogicalTy::Ty { r#type: layout }),
        e,
        snap,
        model,
        argument,
    ]
}

/// The `n` innermost binders, outermost first (`Kernel.boundIndices`).
fn bound_indices(st: &mut Store, n: usize) -> Vec<Tm> {
    (0..n as u32).rev().map(|j| mk::bound(st, j)).collect()
}

const FUEL: u32 = 64;

/// No element of a tuple type names another.
pub(super) fn apart(st: &Store, elems: &[Ty], proofs: &[usize]) -> bool {
    proofs.is_empty() && !elems.iter().any(|t| t.names_element(st))
}

/// Where a walk from a type into the types of its fields stands
/// (`Within`): how much deeper it may go, and the structs and enums whose
/// fields it is in. A type met again in its own fields has no snapshot type,
/// nor has one met there at other arguments when its declaration mentions
/// itself: `struct P<T> { next: Option<Box<P<(T, T)>>> }` never comes back
/// to the same type.
struct Within<'a> {
    fuel: u32,
    /// The number of `inside` ([`Places::within`]), 0 outside every type.
    place: u32,
    inside: Option<(&'a Ty, &'a Within<'a>)>,
}

/// The fuel and the number of the types entered.
type Stands = (u32, u32);

impl<'a> Within<'a> {
    const TOP: Within<'static> = Within {
        fuel: FUEL,
        place: 0,
        inside: None,
    };

    /// All that an answer found here depends on.
    fn stands(&self) -> Stands {
        (self.fuel, self.place)
    }

    /// One level further, in the same declaration.
    fn deeper(&self) -> Within<'a> {
        Within {
            fuel: self.fuel.saturating_sub(1),
            place: self.place,
            inside: self.inside,
        }
    }

    /// Into the fields of the struct or enum `t` named `name`, unless the
    /// walk is in them already; `recursive` is whether its declaration
    /// mentions itself.
    fn fields_of(
        &'a self,
        t: &'a Ty,
        name: &str,
        places: &Places,
        recursive: impl Fn() -> bool,
    ) -> Option<Within<'a>> {
        let mut at = self.inside;
        while let Some((u, outer)) = at {
            if matches!(u, Ty::Named { name: n, .. } if n == name) && (u == t || recursive()) {
                return None;
            }
            at = outer.inside;
        }
        Some(Within {
            inside: Some((t, self)),
            place: places.within(self.place, t),
            ..self.deeper()
        })
    }
}

/// Why a program's logical declarations are not admitted: the definition
/// that is not, when it is one (empty for the inductive types), and why.
#[derive(Clone, Debug)]
pub struct Unadmitted {
    pub decl: String,
    pub why: String,
    pub binding: Option<crate::proof_kernel::FailedBinding>,
}

impl Unadmitted {
    fn definition(
        name: &str,
        why: String,
        binding: Option<crate::proof_kernel::FailedBinding>,
    ) -> Self {
        Self {
            decl: name.into(),
            why: format!("`{name}` is not admitted: {why}"),
            binding,
        }
    }

    /// A snapshot type's definitions, which its declaration alone decides.
    pub fn snapshot(name: &str, why: String) -> Self {
        Self::definition(name, why, None)
    }

    /// An inductive declaration: a logical type or a declared proposition.
    fn inductive(why: String) -> Self {
        Self {
            decl: String::new(),
            why: format!("the logical types are not admitted: {why}"),
            binding: None,
        }
    }
}

fn admit_definition(
    env: &mut CheckedLogicEnv,
    d: &crate::proof_kernel::Definition,
) -> Result<(), Unadmitted> {
    let mut binding = None;
    let result = env.admit_located(d.clone(), &mut binding);
    result.map_err(|e| Unadmitted::definition(&d.name, e, binding))?;
    env.admit_following().map_err(Unadmitted::inductive)
}

/// Called only inside the initializer of `CHECKED`, which is set after this
/// returns, so the prelude's own admission always checks every body.
pub(super) fn check_prelude(st: &mut Store, program: &Program) -> Result<(), Unadmitted> {
    admit(st, program).map(drop)
}

/// The exact layer checked when the prelude was read. A change to a
/// definition (even just its opaque body) or an inductive detaches the
/// layer. Never use this across reservations or with types withheld.
fn checked_prelude(program: &Program, waiting: &BTreeSet<String>) -> usize {
    if super::CHECKED.get().is_none() {
        return 0;
    }
    let (base, _) = super::read_prelude();
    if waiting.is_empty()
        && program.reserved == base.reserved
        && program.inductives.shared_prefix_len(&base.inductives) == base.inductives.len()
    {
        program.definitions.shared_prefix_len(&base.definitions)
    } else {
        0
    }
}

fn replay_definition(
    env: &mut CheckedLogicEnv,
    d: &std::sync::Arc<Definition>,
) -> Result<(), Unadmitted> {
    env.replay(d)
        .map_err(|e| Unadmitted::definition(&d.name, e, None))?;
    env.admit_following().map_err(Unadmitted::inductive)
}

/// The kernel environment of a program's inductive types and definitions,
/// in order; an error names the first declaration not admitted.
fn admit(st: &mut Store, program: &Program) -> Result<CheckedLogicEnv, Unadmitted> {
    admit_after(st, program, 0)
}

/// Check that the program's first `count` definitions are admitted.
pub(super) fn admit_prefix(
    st: &mut Store,
    program: &Program,
    count: usize,
) -> Result<(), Unadmitted> {
    let checked = checked_prelude(program, &BTreeSet::new());
    let mut env = declared_types(st, program, &BTreeSet::new())?;
    env.with_store(st, |env| {
        for (index, d) in program.definitions.0.iter().take(count).enumerate() {
            if index < checked {
                replay_definition(env, d)?;
            } else {
                admit_definition(env, d)?;
            }
        }
        Ok(())
    })
}

/// The environment of a program's inductive types but the `waiting` ones,
/// with no definitions.
fn declared_types(
    st: &mut Store,
    program: &Program,
    waiting: &BTreeSet<String>,
) -> Result<CheckedLogicEnv, Unadmitted> {
    let inductives = program
        .inductives
        .iter()
        .filter(|i| !waiting.contains(&i.name));
    let mut env = CheckedLogicEnv::with_inductives_in(st, inductives, vec![])
        .map_err(Unadmitted::inductive)?;
    env.reserve(program.reserved.iter());
    Ok(env)
}

/// The environment of a stored library, which was checked when it was
/// built: neither its definitions nor its types' universes are checked
/// again.
fn admit_stored(st: &mut Store, library: &Program) -> Result<CheckedLogicEnv, Unadmitted> {
    let mut env = CheckedLogicEnv::with_stored_inductives_in(st, library.inductives.iter())
        .map_err(Unadmitted::inductive)?;
    env.reserve(library.reserved.iter());
    env.with_store(st, |env| {
        for d in &library.definitions.0 {
            env.admit_checked_shared(d.clone())
                .map_err(|e| Unadmitted::definition(&d.name, e, None))?;
            env.admit_following().map_err(Unadmitted::inductive)?;
        }
        Ok::<(), Unadmitted>(())
    })?;
    env.all_inductives_admitted()
        .map_err(Unadmitted::inductive)?;
    env.end_stored();
    Ok(env)
}

/// Admit all definitions after the checked prefix.
fn admit_after(
    st: &mut Store,
    program: &Program,
    prefix_len: usize,
) -> Result<CheckedLogicEnv, Unadmitted> {
    admit_except(st, program, prefix_len, &BTreeSet::new())
}

/// [`admit_after`] without the inductive types `waiting` names, for
/// elaboration's search: each waits for definitions the program does not
/// have yet ([`Admission::admit_inductive`]).
fn admit_except(
    st: &mut Store,
    program: &Program,
    prefix_len: usize,
    waiting: &BTreeSet<String>,
) -> Result<CheckedLogicEnv, Unadmitted> {
    let checked = checked_prelude(program, waiting);
    let mut env = declared_types(st, program, waiting)?;
    env.with_store(st, |env| {
        for (index, d) in program.definitions.0.iter().enumerate() {
            if index < prefix_len {
                env.admit_checked_shared(d.clone())
                    .map_err(|e| Unadmitted::definition(&d.name, e, None))?;
                env.admit_following().map_err(Unadmitted::inductive)?;
            } else if index < checked {
                replay_definition(env, d)?;
            } else {
                admit_definition(env, d)?;
            }
        }
        Ok::<(), Unadmitted>(())
    })?;
    env.all_inductives_admitted()
        .map_err(Unadmitted::inductive)?;
    Ok(env)
}

/// The kernel's constant for the key of the `static mut` named `x`
/// (`Kernel.staticKey`).
fn static_key(x: &str) -> String {
    format!("Static#{x}")
}

/// Which static `x` is, a number of which nothing is known
/// (`static.mut.handle`): a definition whose body the kernel does not
/// unfold. So no proof shows that two statics are one, or that they are not
/// (`Kernel.staticKeyDefinition`).
pub(super) fn static_key_definition(x: &str, i: usize) -> Definition {
    Definition {
        level_params: 0,
        name: static_key(x),
        r#type: Term::Constant {
            name: "Nat".into(),
            levels: vec![],
        }
        .into(),
        value: Term::Nat {
            value: i.to_string(),
        }
        .into(),
        opaque_body: true,
    }
}

/// The value of the `static mut` named `x` at `s`, the shape of its type: its
/// key, a storage and a mark of which the value says that they are
/// unwritten. Any bytes are such a union, so the value stays true whatever is
/// written there, and no read of the place gives what they are
/// (`Kernel.staticMutValue`). `fields` has the shape of each field, and the
/// first variant of one that is a union.
pub fn static_mut_value(
    s: super::ShapeTree,
    fields: impl IntoIterator<Item = (super::ShapeTree, Option<String>)>,
    x: &str,
) -> super::TmTree {
    use super::TmTree;
    let values = fields
        .into_iter()
        .map(|(s, unwritten)| match unwritten {
            Some(v) => TmTree::Variant {
                s: std::sync::Arc::new(s),
                v,
                values: vec![],
            },
            None => super::tree::c(&static_key(x), &[]),
        })
        .collect();
    TmTree::Record {
        s: std::sync::Arc::new(s),
        values,
    }
}

/// A checked library image and its admitted environment. The image is
/// trusted by the toolchain. Reuse requires the same declarations and
/// the same term ids, including in bodies and implementation witnesses.
pub struct LibraryKernel {
    founded: std::sync::OnceLock<super::check::Chk<super::founded::Graph>>,
    body_types: std::sync::OnceLock<super::any::BodyTypes>,
    env: CheckedLogicEnv,
    prefix: Program,
    lineage: Vec<proverb_store::terms::Layer>,
}

/// A checked program that others are elaborated after, and what it was
/// admitted to where that was kept.
#[derive(Clone, Copy)]
pub struct Base<'b> {
    pub program: &'b Program,
    pub kernel: Option<&'b LibraryKernel>,
}

impl<'b> From<&'b Program> for Base<'b> {
    fn from(program: &'b Program) -> Self {
        Self {
            program,
            kernel: None,
        }
    }
}

impl LibraryKernel {
    /// Load an already checked library. Its proofs may have been stripped.
    /// This is the trust boundary for library images, not a program check.
    pub fn admit(st: &mut Store, library: &Program) -> Result<LibraryKernel, Unadmitted> {
        Ok(LibraryKernel {
            founded: Default::default(),
            body_types: Default::default(),
            env: {
                let mut env = admit_stored(st, library)?;
                env.share();
                env
            },
            prefix: library.clone(),
            lineage: st.lineage(),
        })
    }

    /// How many places of the store hold the library's nodes.
    pub(super) fn places(&self) -> u32 {
        self.lineage.last().map_or(0, |layer| layer.counts.places)
    }

    /// Return the library declarations only for an exact extension in
    /// the same store lineage. This does not check client declarations.
    pub fn prefix(&self, st: &Store, program: &Program) -> Option<&Program> {
        (self.made_in(st) && program.extends_library(&self.prefix)).then_some(&self.prefix)
    }

    /// Whether `st` is the store the library was admitted in, or over it.
    fn made_in(&self, st: &Store) -> bool {
        st.lineage()
            .iter()
            .map(|l| l.serial)
            .take(self.lineage.len())
            .eq(self.lineage.iter().map(|l| l.serial))
    }

    /// How many of a program's ordinary functions come from the library.
    pub(super) fn functions(&self) -> usize {
        self.prefix.fns.len()
    }

    /// How many of a program's structs, enums, statics and erased
    /// functions, each the first in its table, come from the library.
    pub(super) fn types(&self) -> (usize, usize, usize, usize) {
        let p = &self.prefix;
        let types = (p.structs.len(), p.enums.len(), p.statics.len());
        (types.0, types.1, types.2, p.erased_fns.len())
    }

    pub(super) fn founded_ok(&self, st: &Store, client: &Program) -> super::check::Chk<()> {
        let base = &self.prefix;
        if !client.impls.starts_with(&base.impls)
            || !client.traits.starts_with(&base.traits)
            || base.scope_trait != client.scope_trait
            || base.scope_trait_mut != client.scope_trait_mut
            || drop_trait(base).map(|t| &t.name) != drop_trait(client).map(|t| &t.name)
        {
            return super::founded::founded_ok(st, client);
        }
        let graph = self
            .founded
            .get_or_init(|| {
                let mut graph = super::founded::Graph::default();
                graph.extend(st, base, 0, 0)?;
                Ok(graph)
            })
            .as_ref()
            .map_err(Clone::clone)?;
        if client.impls.len() == base.impls.len() && client.traits.len() == base.traits.len() {
            return Ok(());
        }
        graph
            .clone()
            .extend(st, client, base.traits.len(), base.impls.len())
    }

    /// Only for an extension accepted by `prefix`. The index is derived
    /// from the immutable library in memory, never from a client verdict.
    pub(super) fn body_types(&self) -> &super::any::BodyTypes {
        self.body_types
            .get_or_init(|| super::any::BodyTypes::index(&self.prefix))
    }

    /// The environment of `program`, whose prefix was validated before,
    /// without the inductive types `waiting` names ([`admit_except`]). The
    /// library's declarations are not read in again. Fresh admission takes
    /// the client's inductive types before or between the library's
    /// definitions, and says which of two declarations is refused. So a
    /// program that adds one which is refused here, or that reserves more
    /// names, is admitted afresh.
    pub(super) fn extended(
        &self,
        st: &mut Store,
        program: &Program,
        waiting: &BTreeSet<String>,
    ) -> Result<CheckedLogicEnv, Unadmitted> {
        let nd = self.prefix.definitions.len();
        let ni = self.prefix.inductives.len();
        if program.reserved.len() != self.prefix.reserved.len() {
            return admit_except(st, program, nd, waiting);
        }
        let mut env = self.env.fork();
        let mut added = (program.inductives.iter().skip(ni))
            .filter(|i| !waiting.contains(&i.name))
            .cloned()
            .peekable();
        if added.peek().is_some() && env.with_store(st, |env| env.declare(added)).is_err() {
            return admit_except(st, program, nd, waiting);
        }
        env.with_store(st, |env| {
            for d in program.definitions.iter_after(nd) {
                admit_definition(env, d)?;
            }
            env.all_inductives_admitted().map_err(Unadmitted::inductive)
        })?;
        Ok(env)
    }
}

use super::functions::{Functions, is_scope_trait};

/// The rows of one table that a check looked up by name.
#[derive(Default)]
pub(super) struct Lookups {
    /// Their positions in this program.
    pub found: Vec<usize>,
    /// Whether a name was looked up that no row has. A row added later can
    /// give such a lookup an answer.
    pub missed: bool,
}

impl Lookups {
    pub fn is_empty(&self) -> bool {
        self.found.is_empty() && !self.missed
    }
}

/// What a checking worker read of the environment since it was last asked.
#[derive(Default)]
struct ReadLog {
    signatures: RefCell<Lookups>,
    bodies: RefCell<std::collections::BTreeSet<String>>,
}

/// A program with its admitted kernel environment and the type parameters
/// of the function being checked.
pub struct Kernel<'p> {
    // A proof search may use the admitted logic, but observing an
    // initializer must pass through SearchContext's dependency recorder.
    pub(super) program: &'p Program,
    functions: std::sync::Arc<Functions<'p>>,
    // Local to a checking worker, shared with scoped views used by search.
    reads: Option<Rc<ReadLog>>,
    /// Shared by the kernels [`Kernel::scoped`] makes: the program's
    /// definitions are admitted once.
    env: Rc<RefCell<Result<CheckedLogicEnv, Unadmitted>>>,
    /// Which parameters each struct and enum holds inline, found when a
    /// trait value type first asks (`core.any.type`).
    held: Rc<std::cell::OnceCell<super::founded::Held>>,
    /// Whether each struct or enum a walk met inside itself mentions itself
    /// in its declaration ([`Within::fields_of`]).
    recursive: Rc<RefCell<std::collections::HashMap<String, bool>>>,
    /// Whether each struct or enum asked about has its own model or holds a
    /// value that does ([`Kernel::declares_own`]).
    own_inside: Rc<RefCell<std::collections::HashMap<String, bool>>>,
    /// What each struct and enum asked about reaches ([`Kernel::reached`]).
    pub(super) reached: Rc<RefCell<super::send::ReachTable>>,
    /// The relations whose laws the proof search reads, by the definition
    /// of each (`logic.hole.laws`): the search finds them when it first
    /// meets one. The kernel trusts none of it.
    relations: Rc<std::cell::OnceCell<std::sync::Arc<Relations>>>,
    /// The names of the program's `open` logic fns ([`Kernel::is_open`]).
    open: Rc<std::cell::OnceCell<std::collections::HashSet<String>>>,
    /// The context of the last judgement, lowered, which `env` keeps
    /// checked: shared with `env`.
    tele: Rc<RefCell<Telescope>>,
    /// The list of facts that judgements are made in at the moment.
    current: Rc<Current>,
    /// The scalar constants built so far, shared as `tele` is.
    constants: Rc<RefCell<Constants>>,
    /// What the proof search found for the hole it is at, `None` between
    /// holes ([`Kernel::keeping_found`]). No judgement reads it.
    found: RefCell<Option<Found>>,
    /// What the proof search keeps from one goal to the next
    /// ([`Kernel::keeping`]). No judgement reads it.
    kept: RefCell<Kept>,
    /// What the types met so far are in the logic.
    types: Known,
    /// Universe parameters of the pending definition during proof search.
    definition_levels: u32,
    /// The type and const parameters this kernel is under.
    pub(super) scope: Vec<TyParam>,
    /// [`Self::scope_context`] of `scope`, once asked for.
    context: RefCell<Option<ScopeContext>>,
}

type ScopeVariables = Rc<[(String, LogicalTy)]>;

/// The logical variables of a kernel's `scope`, and the store that their
/// types were made in.
struct ScopeContext {
    /// Snapshot and model binders of the same bounds as the variables.
    level_params: u32,
    lineage: Vec<proverb_store::terms::Layer>,
    variables: ScopeVariables,
}

/// Answers by the hash of their question, so that asking again does not
/// copy it.
struct Answers<Q, A>(crate::intern::FxMap<u64, Vec<(Q, A)>>);

impl<Q, A> Default for Answers<Q, A> {
    fn default() -> Self {
        Self(Default::default())
    }
}

impl<Q, A> Answers<Q, A> {
    fn get(&self, hash: u64, same: impl Fn(&Q) -> bool) -> Option<&A> {
        let rows = self.0.get(&hash)?;
        rows.iter().find(|(q, _)| same(q)).map(|(_, a)| a)
    }
    fn get_mut(&mut self, hash: u64, same: impl Fn(&Q) -> bool) -> Option<&mut A> {
        let rows = self.0.get_mut(&hash)?;
        rows.iter_mut().find(|(q, _)| same(q)).map(|(_, a)| a)
    }
    fn put(&mut self, hash: u64, question: Q, answer: A) {
        // Most hashes have just one answer. A question can own a
        // complete type, so avoid reserving extra slots for collisions.
        self.0
            .entry(hash)
            .or_insert_with(|| Vec::with_capacity(1))
            .push((question, answer));
    }
}

/// The variables of what a substitution goes into. A type argument stands
/// for a dozen logical variables, each with a term that takes work to find,
/// and most signatures name one or two of them.
#[derive(Default)]
pub(super) struct Asked {
    names: RefCell<Vec<String>>,
}

impl Asked {
    /// Those that `walk` tells the function it is given.
    pub(super) fn by(walk: impl FnOnce(&dyn Fn(&str) -> bool)) -> Self {
        let asked = Self::default();
        walk(&|x| {
            let mut names = asked.names.borrow_mut();
            if !names.iter().any(|y| y == x) {
                names.push(x.to_owned());
            }
            false
        });
        asked
    }
    fn has(&self, x: &str) -> bool {
        self.names.borrow().iter().any(|y| y == x)
    }
    /// Whether one of them can stand for something of the type parameter
    /// `a`: it is spelled `a`, or `a::` and more.
    fn of(&self, a: &str) -> bool {
        self.names.borrow().iter().any(|y| is_of(y, a))
    }
}

/// Whether `x` names the type parameter `a` or one of its logical variables
/// ([`model_name`], [`dict_name`], [`assoc_name`]).
fn is_of(x: &str, a: &str) -> bool {
    x.strip_prefix(a)
        .is_some_and(|r| r.is_empty() || r.starts_with("::"))
}

/// Answers about a type, by where the walk that asks stands
/// ([`Within::stands`]).
type OfType<W, A> = Answers<(W, Ty), A>;

type Routes = Answers<(Option<String>, bool, Ty, Ty), super::coerce::Step>;

/// The types met so far as the logic sees them, in the store numbered
/// `store`. A call puts the same arguments into each type and term of a
/// signature, and a body uses few types many times.
#[derive(Default)]
struct KnownTypes {
    store: u64,
    /// Positive, fact-free library suggestions, separate from proof search.
    routes: Routes,
    /// [`Kernel::shape_within`].
    shapes: OfType<Stands, Option<Shape>>,
    /// [`Kernel::model_within`].
    models: OfType<Stands, Option<Tm>>,
    /// [`Kernel::model_fn_within`].
    model_fns: OfType<(Stands, Stands), Tm>,
    /// Ordinary layout arguments. Associated bindings have a
    /// different normal form and must still take their own path.
    layouts: OfType<(), Tm>,
    /// [`Kernel::exact_terms`].
    exacts: OfType<(), [Tm; 4]>,
    /// The projections replaced by what implementations give
    /// ([`Impls::norm_ty`]).
    norms: Answers<Ty, Ty>,
    /// The terms of the logical variables of type parameters at types, of
    /// those asked for so far, `None` for a name that is none of theirs
    /// ([`Kernel::type_terms_ev`]).
    args: Answers<TypeArgs, Vec<(String, Option<Tm>)>>,
    /// Common domain and body of the default storage observation.
    opaque_storage: Option<(Tm, Tm)>,
}
/// What type parameters stand for, the parameters, and the evidence for
/// their bounds.
type TypeArgs = (Vec<(Name, Ty)>, Vec<TyParam>, Vec<(Name, Vec<Ev>)>);

impl KnownTypes {
    /// The table for the store `st`, empty if it was for another one.
    fn within(&mut self, st: &Store) -> &mut Self {
        if self.store != st.serial() {
            *self = Self {
                store: st.serial(),
                ..Self::default()
            };
        }
        self
    }
}

/// The number of each list of types that a walk has entered, by the number
/// of the list without its innermost type. A number stays the list's own, as
/// the answers that name it are kept.
#[derive(Default)]
struct Places(RefCell<crate::intern::FxMap<(u32, Ty), u32>>);

impl Places {
    /// The number of the types entered to stand in the fields of `t`, from
    /// `outer`: equal types have one number.
    fn within(&self, outer: u32, t: &Ty) -> u32 {
        let mut places = self.0.borrow_mut();
        let next = places.len() as u32 + 1;
        *places.entry((outer, t.clone())).or_insert(next)
    }
}

/// The types met by a kernel and the kernels that [`Kernel::scoped`]
/// makes of it.
#[derive(Default)]
struct Known {
    places: Rc<Places>,
    /// A parallel worker discards its local term store after each body.
    /// Only keys containing neither parameters nor store IDs may survive.
    worker_routes: Rc<RefCell<Routes>>,
    /// Only literal arguments and constructor names cross store boundaries.
    suggestions: Rc<RefCell<crate::intern::FxMap<String, Rc<[String]>>>>,
    /// Checked against this exact program, shared only by its scopes.
    parts_contract: Rc<std::cell::OnceCell<bool>>,
    /// Those that mention no type parameter. The program alone says what
    /// they are, so all scopes share them.
    closed: Rc<RefCell<KnownTypes>>,
    /// Those that depend on the type parameters in scope.
    scoped: RefCell<KnownTypes>,
}

impl Known {
    fn about(&self, closed: bool) -> &RefCell<KnownTypes> {
        if closed { &self.closed } else { &self.scoped }
    }
    fn rescoped(&self) -> Self {
        Self {
            places: Rc::clone(&self.places),
            worker_routes: Rc::clone(&self.worker_routes),
            suggestions: Rc::clone(&self.suggestions),
            parts_contract: Rc::clone(&self.parts_contract),
            closed: Rc::clone(&self.closed),
            scoped: RefCell::default(),
        }
    }
}

/// The definitions that give a relation, an implementation's `==`, its laws:
/// each takes the generic arguments the relation takes, and the evidence
/// its own implementation asks for besides.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Relation {
    /// How many generic arguments the relation takes before the two values.
    pub generics: usize,
    /// Each law, by the trait member it is, and its definition.
    pub laws: Vec<(&'static str, String)>,
}

/// [`Relation`]s by the name of the relation's definition.
pub type Relations = crate::intern::FxMap<String, Relation>;

/// An enum type with the shape of its snapshots, if it has one, which names
/// the types of all its variants: a `case` builds it once for its arms.
#[derive(Clone, Copy)]
pub struct EnumAt<'t> {
    ty: &'t Ty,
    shape: Option<Shape>,
}

/// A goal's proof, or that it has none.
type ProofOf = crate::intern::FxMap<Tm, Option<Tm>>;

/// What a proof search found, and how much further it goes.
struct Found {
    /// The goals it asked for, by the scope it asked in.
    proofs: crate::intern::FxMap<Rc<[(String, LogicalTy)]>, ProofOf>,
    /// How many more goals it may ask for.
    left: usize,
}

/// What a proof search keeps between goals, as the type it chose, and the
/// type parameters that the goals were under.
#[derive(Default)]
struct Kept {
    scope: Vec<TyParam>,
    by_search: Option<Box<dyn std::any::Any>>,
}

/// The snapshots of the scalar constants met so far, each built once in the
/// store numbered `store`. An integer or a `char` carries the proof that it
/// is in range, which is large next to the constant it is for, and the same
/// few constants stand in most bodies.
#[derive(Default)]
struct Constants {
    store: u64,
    ids: crate::intern::FxMap<Scalar, Tm>,
    /// The type of a `char`'s snapshot.
    char_ty: Option<Tm>,
    /// The value that the logic states for the result of a primitive
    /// operation, by the operation's name and the result's type.
    results: crate::intern::FxMap<String, Vec<(Ty, Option<Tm>)>>,
}

impl Constants {
    /// Those of the store `st`, which none of another store is good for.
    fn of(&mut self, st: &Store) -> &mut Constants {
        if self.store != st.serial() {
            *self = Constants {
                store: st.serial(),
                ..Constants::default()
            };
        }
        self
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Scalar {
    Int {
        value: Integer,
        width: u32,
        signed: bool,
    },
    Char(u32),
}

/// A kernel whose workers are about to start ([`Kernel::shared`]).
pub struct Shared<'k, 'p> {
    program: &'p Program,
    functions: std::sync::Arc<Functions<'p>>,
    relations: Option<std::sync::Arc<Relations>>,
    logic: Ref<'k, CheckedLogicEnv>,
}

impl<'p> Shared<'_, 'p> {
    /// Makes one worker's kernel, on that worker: the caches it starts
    /// with are large, so the workers copy them side by side. The
    /// telescope and the scoped views stay with the worker that owns them.
    pub fn worker(&self) -> impl FnOnce() -> Kernel<'p> + Send + use<'_, 'p> {
        let logic: &CheckedLogicEnv = &self.logic;
        let functions = self.functions.clone();
        let relations = self.relations.clone();
        let program = self.program;
        move || Kernel {
            program,
            functions,
            env: Rc::new(RefCell::new(Ok(logic.fork()))),
            reads: None,
            held: Rc::default(),
            recursive: Rc::default(),
            own_inside: Rc::default(),
            reached: Rc::default(),
            relations: Rc::new(relations.map_or_else(Default::default, Into::into)),
            open: Rc::default(),
            tele: Rc::default(),
            current: Rc::default(),
            constants: Rc::default(),
            found: RefCell::default(),
            kept: RefCell::default(),
            types: Known::default(),
            context: RefCell::default(),
            definition_levels: 0,
            scope: vec![],
        }
    }

    /// The same as [`Self::worker`], for a worker that admits definitions.
    pub fn admission(&self) -> impl FnOnce() -> Admission<'p> + Send + use<'_, 'p> {
        let worker = self.worker();
        move || Admission(worker())
    }
}

/// The logical context of the last judgement the kernel checked, lowered:
/// the proof kernel keeps its entries checked
/// ([`CheckedLogicEnv::set_telescope`]), and a judgement under a context
/// sharing a prefix with it lowers and checks only the rest. The checker
/// and the search check many judgements in one context that grows a
/// variable at a time (each primitive result defined there); without this,
/// each judgement lowered and checked every definition before it.
#[derive(Default)]
struct Telescope {
    /// The context, entry by entry: first those that the type parameters
    /// bring.
    full: Followed,
    /// How many entries of `full` have each name.
    placed: proverb_store::fx::FxMap<String, u32>,
    /// The names of the entries whose types the kernel represents: those
    /// it binds, outermost first.
    names: Vec<String>,
    /// For each entry of `full`, how many of `names` come before it.
    before: Vec<usize>,
    /// The kernel's variable for each of `names`.
    vars: Vec<Id>,
    /// Terms lowered and interned ([`Kernel::same`],
    /// [`Kernel::first_same`]): a search compares one term many times, in a
    /// context that grows, and comes back to a shorter one after each step
    /// it tries. A term keeps its lowered form as the context grows, up to an
    /// entry that can change what an earlier name means
    /// ([`changes_meaning`]): the tables start anew there. Each comes with
    /// the length of `full` it starts at.
    ids: Vec<(usize, Ids)>,
    /// The store all of these name terms of: they go when it does.
    lineage: Vec<proverb_store::terms::Layer>,
}

impl Telescope {
    /// Cut the context back to its first `n` entries, of which the kernel
    /// binds `bound`.
    fn cut(&mut self, n: usize, bound: usize) {
        for (x, _) in &self.full.entries()[n..] {
            let placed = self.placed.get_mut(x).expect("a name of an entry");
            *placed -= 1;
            if *placed == 0 {
                self.placed.remove(x);
            }
        }
        self.full.truncate(n);
        self.before.truncate(n);
        self.names.truncate(bound);
        self.vars.truncate(bound);
        while self.ids.pop_if(|(from, _)| *from > n).is_some() {}
        if let Some((_, ids)) = self.ids.last_mut() {
            ids.cut(n);
        }
    }

    /// The scope as it is now, and the tables for it.
    fn scope<'a>(&'a mut self, types: TypeDecls<'a>) -> (Scope<'a>, &'a mut Ids) {
        if self.ids.is_empty() {
            self.ids.push(Default::default());
        }
        let (_, ids) = self.ids.last_mut().expect("just made");
        ids.at_length(self.full.entries().len());
        let scope = Scope {
            types,
            l: self.full.entries(),
            names: &self.names,
            vars: Some(&self.vars),
        };
        (scope, ids)
    }

    /// Add an entry, which the kernel is to bind next if at all.
    fn push(&mut self, x: &String, a: &LogicalTy, mark: u64) {
        if changes_meaning(self.placed.contains_key(x), x) {
            // what closed terms were lowered to stays
            let memo = self.ids.last().map(|(_, ids)| ids.memo.beside());
            let ids = Ids {
                memo: memo.unwrap_or_default(),
                ..Ids::default()
            };
            self.ids.push((self.full.entries().len() + 1, ids));
        }
        self.before.push(self.names.len());
        *self.placed.entry(x.clone()).or_default() += 1;
        self.full.push((x.clone(), a.clone()), mark);
    }
}

/// What deciding a type's classes needs: the declarations, the type
/// parameters in scope, and a normalizer that replaces associated types
/// where it can.
#[derive(Clone, Copy)]
pub struct Classes<'a> {
    pub structs: &'a LayeredVec<StructDecl>,
    pub enums: &'a LayeredVec<EnumDecl>,
    /// Which associated types are declared `Copy` (`gen.assoc.copy`).
    pub traits: &'a dyn CopyAssocs,
    pub scope: &'a [TyParam],
    pub norm: &'a dyn Fn(&Ty) -> Ty,
    pub part: Part<'a>,
}

/// The type a declaration writes over its parameters, at an instance's
/// types and evidence (`Kernel.Program.partTyAt`).
pub type Part<'a> = &'a dyn Fn(&[TyParam], &[(Name, Ty)], &[super::Ev], &Ty) -> Ty;

/// Which associated types their trait declares `Copy`: Core's trait
/// declarations, or elaboration's table of them by trait name.
pub trait CopyAssocs {
    /// The associated type `name` of the trait `r#trait` is declared `Copy`.
    fn copy_assoc(&self, r#trait: &str, name: &str) -> bool;
}

impl CopyAssocs for LayeredVec<super::TraitDecl> {
    fn copy_assoc(&self, r#trait: &str, name: &str) -> bool {
        self.iter()
            .find(|tr| tr.name == r#trait)
            .is_some_and(|tr| tr.copy_assocs.iter().any(|a| a == name))
    }
}

impl CopyAssocs for crate::layered::LayeredMap<String, Vec<String>> {
    fn copy_assoc(&self, r#trait: &str, name: &str) -> bool {
        self.get(r#trait)
            .is_some_and(|ns| ns.iter().any(|a| a == name))
    }
}

impl Classes<'_> {
    /// *Plain* (chapter 13): a primitive, a pointer, a function pointer, a
    /// type parameter bounded `Copy`, an associated type declared `Copy`
    /// (`gen.assoc.copy`), or a struct, enum, tuple or array of
    /// plain types declared with no cleanup and holding no permission
    /// (`Kernel.isPlain`).
    pub fn plain(&self, t: &Ty) -> bool {
        plain_fuel(self, 64, t)
    }

    /// *Copy* (`core.check.copy`): a primitive, a pointer or a function
    /// pointer; a tuple or array of Copy types; a type parameter bounded
    /// `Copy`; or a struct or enum declared `Copy` whose fields or payloads,
    /// at its arguments, are Copy (`Kernel.isCopy`).
    pub fn copy(&self, t: &Ty) -> bool {
        copy_fuel(self, 64, t)
    }

    fn param_copy(&self, name: &str) -> bool {
        self.scope.iter().any(|q| q.name == name && q.copy)
    }

    /// *Phantom* (`types.class.phantom`): no runtime representation. The
    /// unit, `!`, a logical type, a tuple or an array of Phantom types, a
    /// type parameter bounded `Phantom`, or a struct or enum declared
    /// `Phantom` whose fields or payloads, at its arguments, are Phantom.
    pub fn phantom(&self, t: &Ty) -> bool {
        phantom_fuel(self, 64, t)
    }

    fn param_phantom(&self, name: &str) -> bool {
        self.scope.iter().any(|q| q.name == name && q.phantom)
    }

    /// Whether the struct or enum `name` is declared `Phantom`.
    fn declared_phantom(&self, name: &str) -> bool {
        match declared(self.structs, name) {
            Some(d) => d.phantom,
            // a tag at run time, or a union's, is no Phantom value
            None => declared(self.enums, name)
                .is_some_and(|d| d.phantom && !d.union && d.variants.len() <= 1),
        }
    }

    /// The fields of a struct, or the payloads of an enum, at `args` and
    /// the evidence `es`, with whether it is declared plain and Copy.
    fn parts(&self, name: &str, args: &[Ty], es: &[super::Ev]) -> Option<(Vec<Ty>, bool, bool)> {
        let at = |ps: &[TyParam], ts: &mut dyn Iterator<Item = &Ty>| {
            let sigma: Vec<_> = ps
                .iter()
                .map(|q| q.name)
                .zip(args.iter().cloned())
                .collect();
            ts.map(|t| match carries_evidence(t) {
                true => (self.part)(ps, &sigma, es, t),
                false => t.subst_types(&sigma),
            })
            .collect()
        };
        if let Some(d) = declared(self.structs, name) {
            let us = at(&d.type_params, &mut d.parts());
            Some((us, d.plain, d.copy))
        } else if let Some(d) = declared(self.enums, name) {
            let us = at(&d.type_params, &mut d.variants.iter().flat_map(|v| &v.1));
            Some((us, d.plain, d.copy))
        } else {
            None
        }
    }
}

/// Components whose class is determined structurally, without expanding a declaration.
fn class_components(t: &Ty) -> Option<&[Ty]> {
    match t {
        Ty::Array { elem, .. } => Some(std::slice::from_ref(elem.as_ref())),
        Ty::Tuple { elems, .. } => Some(elems),
        _ => None,
    }
}

fn copy_fuel(c: &Classes, fuel: u32, t: &Ty) -> bool {
    let Some(n) = fuel.checked_sub(1) else {
        return false;
    };
    if let Some(parts) = class_components(t) {
        return parts.iter().all(|part| copy_fuel(c, fuel, part));
    }
    let copy = |u: &Ty| copy_fuel(c, n, u);
    match (c.norm)(t) {
        Ty::Bool
        | Ty::Int { .. }
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Ptr { .. }
        | Ty::Static { .. }
        | Ty::FnPtr { .. }
        | Ty::ExternFn { .. } => true,
        Ty::Tuple { elems, .. } => elems.iter().all(copy),
        Ty::Array { elem, .. } => copy(&elem),
        Ty::Logical { .. } => true,
        Ty::Param { name } => c.param_copy(&name),
        // an abstract associated type, by its declaration (`gen.assoc.copy`)
        Ty::Assoc { r#trait, name, .. } => c.traits.copy_assoc(&r#trait, &name),
        Ty::Any { binders, body, .. } => {
            let scope = super::any::in_any(c.scope, &binders);
            copy_fuel(
                &Classes {
                    scope: &scope,
                    ..*c
                },
                n,
                &body,
            )
        }
        Ty::Named {
            name,
            args,
            evidence,
            ..
        } => c
            .parts(&name, &args, &evidence.0)
            .is_some_and(|(us, _, declared)| declared && us.iter().all(copy)),
        _ => false,
    }
}

fn phantom_fuel(c: &Classes, fuel: u32, t: &Ty) -> bool {
    let Some(n) = fuel.checked_sub(1) else {
        return false;
    };
    let phantom = |u: &Ty| phantom_fuel(c, n, u);
    match (c.norm)(t) {
        Ty::Never | Ty::Logical { .. } => true,
        Ty::Tuple { elems, .. } => elems.iter().all(phantom),
        Ty::Array { elem, .. } => phantom(&elem),
        Ty::Param { name } => c.param_phantom(&name),
        Ty::Any { .. } => t.is_logical(),
        Ty::Named {
            name,
            args,
            evidence,
            ..
        } => {
            c.declared_phantom(&name)
                && c.parts(&name, &args, &evidence.0)
                    .is_some_and(|(us, _, _)| us.iter().all(phantom))
        }
        _ => false,
    }
}

fn plain_fuel(c: &Classes, fuel: u32, t: &Ty) -> bool {
    let Some(n) = fuel.checked_sub(1) else {
        return false;
    };
    if let Some(parts) = class_components(t) {
        return parts.iter().all(|part| plain_fuel(c, fuel, part));
    }
    let plain = |u: &Ty| plain_fuel(c, n, u);
    match (c.norm)(t) {
        Ty::Bool
        | Ty::Int { .. }
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Ptr { .. }
        | Ty::Static { .. }
        | Ty::FnPtr { .. }
        | Ty::ExternFn { .. }
        | Ty::Never => true,
        Ty::Tuple { elems, .. } => elems.iter().all(plain),
        Ty::Array { elem, .. } => plain(&elem),
        Ty::Logical { .. } => true,
        Ty::Param { name } => c.param_copy(&name),
        Ty::Assoc { r#trait, name, .. } => c.traits.copy_assoc(&r#trait, &name),
        Ty::Any { binders, body, .. } => {
            let scope = super::any::in_any(c.scope, &binders);
            plain_fuel(
                &Classes {
                    scope: &scope,
                    ..*c
                },
                n,
                &body,
            )
        }
        Ty::Named {
            name,
            args,
            evidence,
            ..
        } => c
            .parts(&name, &args, &evidence.0)
            .is_some_and(|(us, declared, _)| declared && us.iter().all(plain)),
        _ => false,
    }
}

/// `t` is the pattern `p` with each of `vars` replaced, extending `s`
/// (`Kernel.matchTy`, first-order matching). A const parameter stands for a
/// const argument as a type parameter stands for a type (`gen.impl.const`).
pub fn match_ty(vars: &[&str], s: &mut Vec<(Name, Ty)>, p: &Ty, t: &Ty) -> Option<()> {
    match (p, t) {
        (Ty::Param { name: a }, _)
        | (
            Ty::Const {
                arg: Len::Param { name: a },
            },
            Ty::Const { .. },
        ) if vars.contains(&a.as_str()) => match lookup(&*s, a.as_str()) {
            Some(u) => (u == t).then_some(()),
            None => {
                s.push((*a, t.clone()));
                Some(())
            }
        },
        (Ty::Ptr { target: p }, Ty::Ptr { target: t })
        | (Ty::Static { target: p }, Ty::Static { target: t }) => match_ty(vars, s, p, t),
        (Ty::Slice { elem: p }, Ty::Slice { elem: t }) => match_ty(vars, s, p, t),
        (Ty::Array { elem: p, len: n }, Ty::Array { elem: t, len: m }) => {
            match_ty(vars, s, &const_arg(n), &const_arg(m))?;
            match_ty(vars, s, p, t)
        }
        (Ty::Tuple { elems: ps, .. }, Ty::Tuple { elems: ts, .. }) => match_tys(vars, s, ps, ts),
        // indices are disregarded: an implementation is selected by types
        // alone (`gen.impl.coherence`), its index constraints checked after
        (
            Ty::Named {
                name: n, args: ps, ..
            },
            Ty::Named {
                name: m, args: ts, ..
            },
        ) if n == m => match_tys(vars, s, ps, ts),
        (
            Ty::FnPtr {
                modes: ms,
                params: ps,
                ret: r,
            },
            Ty::FnPtr {
                modes: ns,
                params: ts,
                ret: q,
            },
        ) if ms == ns => {
            match_ty(vars, s, r, q)?;
            match_tys(vars, s, ps, ts)
        }
        (
            Ty::ExternFn {
                modes: ms,
                params: ps,
                ret: r,
            },
            Ty::ExternFn {
                modes: ns,
                params: ts,
                ret: q,
            },
        ) if ms == ns => {
            match_ty(vars, s, r, q)?;
            match_tys(vars, s, ps, ts)
        }
        _ => (p == t).then_some(()),
    }
}

pub fn match_tys(vars: &[&str], s: &mut Vec<(Name, Ty)>, ps: &[Ty], ts: &[Ty]) -> Option<()> {
    if ps.len() != ts.len() {
        return None;
    }
    for (p, t) in ps.iter().zip(ts) {
        match_ty(vars, s, p, t)?;
    }
    Some(())
}

impl Ty {
    /// The type mentions no type parameter, nor binds one, and so does the
    /// evidence it carries.
    pub fn is_closed(&self) -> bool {
        match self {
            Ty::Param { .. } | Ty::Any { .. } => false,
            Ty::Const { arg } | Ty::Array { len: arg, .. } if arg.param().is_some() => false,
            Ty::Ptr { target: t }
            | Ty::Static { target: t }
            | Ty::Slice { elem: t }
            | Ty::Array { elem: t, .. } => t.is_closed(),
            Ty::Tuple { elems, .. } => elems.iter().all(Ty::is_closed),
            Ty::Named { args, evidence, .. } | Ty::Assoc { args, evidence, .. } => {
                args.iter().all(Ty::is_closed) && evidence.0.iter().all(Ev::is_closed)
            }
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                ret.is_closed() && params.iter().all(Ty::is_closed)
            }
            Ty::Logical { form, .. } => !form.any(&mut |t| !t.is_closed()),
            _ => true,
        }
    }
}

impl Ev {
    /// The evidence is no bound in scope, nor is any that it is made of.
    fn is_closed(&self) -> bool {
        match self {
            Ev::Impl { types, reqs, .. } => {
                types.iter().all(Ty::is_closed) && reqs.iter().all(Ev::is_closed)
            }
            Ev::Bound { .. } => false,
        }
    }
}

/// `n` as an argument.
fn const_arg(n: &Len) -> Ty {
    Ty::Const { arg: n.clone() }
}

/// The const parameters a type mentions, as an argument or as the length of
/// an array (`Kernel.constParamsOf`).
pub fn const_params_of(t: &Ty, out: &mut Vec<Name>) {
    match t {
        Ty::Const { arg } => out.extend(arg.param().map(Name::new)),
        Ty::Array { elem, len } => {
            out.extend(len.param().map(Name::new));
            const_params_of(elem, out)
        }
        Ty::Ptr { target: t } | Ty::Static { target: t } | Ty::Slice { elem: t } => {
            const_params_of(t, out)
        }
        Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            ts.iter().for_each(|t| const_params_of(t, out))
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            const_params_of(ret, out);
            params.iter().for_each(|t| const_params_of(t, out))
        }
        _ => {}
    }
}

impl Ty {
    /// A type parameter or an associated type of one, for which no evidence is
    /// an implementation (`core.check.evidence`): an associated type of it
    /// stays as it is written (`Kernel.isAbstract`).
    pub(super) fn is_abstract(&self) -> bool {
        match self {
            Ty::Param { .. } => true,
            Ty::Assoc { args, .. } => matches!(args.first(), Some(Ty::Param { .. })),
            _ => false,
        }
    }
}

/// The type parameters a type mentions (`Kernel.tyParamsOf`).
pub fn ty_params_of(t: &Ty, out: &mut Vec<Name>) {
    match t {
        Ty::Param { name } => out.push(*name),
        Ty::Ptr { target: t }
        | Ty::Static { target: t }
        | Ty::Slice { elem: t }
        | Ty::Array { elem: t, .. } => ty_params_of(t, out),
        Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            ts.iter().for_each(|t| ty_params_of(t, out))
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            ty_params_of(ret, out);
            params.iter().for_each(|t| ty_params_of(t, out))
        }
        _ => {}
    }
}

/// The parameters among `vars` a type mentions, once per occurrence, as
/// [`ty_params_of`] does, and also in a logical type ([`logical_names`],
/// `Kernel.tyParamsIn`, `core.check.impl.founded`).
pub fn ty_params_in(st: &Store, vars: &[Name], t: &Ty, out: &mut Vec<Name>) {
    match t {
        Ty::Param { name } => out.push(*name),
        Ty::Ptr { target: t }
        | Ty::Static { target: t }
        | Ty::Slice { elem: t }
        | Ty::Array { elem: t, .. } => ty_params_in(st, vars, t, out),
        Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            ts.iter().for_each(|t| ty_params_in(st, vars, t, out))
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            ty_params_in(st, vars, ret, out);
            params.iter().for_each(|t| ty_params_in(st, vars, t, out))
        }
        Ty::Logical { ty, .. } => {
            let mut found = vec![];
            logical_names(st, vars.iter().map(|x| &**x), ty, &mut found);
            out.extend(found.into_iter().map(Name::new))
        }
        _ => {}
    }
}

/// The parameters among `vars` that a logical type's term names, added to
/// `out` once per occurrence, and the number of constants it writes, each
/// occurrence counted. A parameter `a` stands there as its snapshot type
/// `a`, its model type `a::model` or its model function `a::model_of`
/// (`Kernel.logicalNamesIn`).
pub(super) fn logical_names<'v>(
    st: &Store,
    vars: impl Iterator<Item = &'v str> + Clone,
    ty: &LogicalTy,
    out: &mut Vec<&'v str>,
) -> usize {
    let term = match ty {
        LogicalTy::Ty { r#type } => *r#type,
        LogicalTy::Snap { s } => TmId(s.0),
        LogicalTy::None | LogicalTy::Defined { .. } => return 0,
    };
    let mut names = vec![];
    let constants = super::terms::name_occurrences(st, term, &mut names);
    out.extend(names.iter().filter_map(|x| {
        let is = |a: &&str| x == a || *x == model_name(a) || *x == model_fn_name(a);
        vars.clone().find(is)
    }));
    constants
}

/// Types for type parameters.
pub type TySubst = Vec<(Name, Ty)>;
/// Terms for logical variables.
pub type TmSubst = Vec<(String, Tm)>;
/// The type and logical parameters of a declaration.
pub type LogicalParams<'p> = (&'p [TyParam], &'p [(String, LogicalTy)]);

/// A trait's index names paired with the terms a use gives them.
pub fn index_names(indices: &[(String, LogicalTy)], terms: &[Tm]) -> Vec<(String, Tm)> {
    indices
        .iter()
        .map(|(x, _)| x.clone())
        .zip(terms.iter().cloned())
        .collect()
}

/// The index positions of a pattern type against a type of the same
/// structure, pairwise: each index of a struct, enum or union in `p` with
/// the one at the same place in `t` (`Kernel.indexPairs`).
pub fn index_pairs(p: &Ty, t: &Ty, out: &mut Vec<(Tm, Tm)>) {
    match (p, t) {
        (Ty::Ptr { target: p }, Ty::Ptr { target: t })
        | (Ty::Static { target: p }, Ty::Static { target: t })
        | (Ty::Slice { elem: p }, Ty::Slice { elem: t })
        | (Ty::Array { elem: p, .. }, Ty::Array { elem: t, .. }) => index_pairs(p, t, out),
        (Ty::Tuple { elems: ps, .. }, Ty::Tuple { elems: ts, .. }) => {
            ps.iter().zip(ts).for_each(|(p, t)| index_pairs(p, t, out))
        }
        (
            Ty::Named {
                args: ps,
                indices: is,
                ..
            },
            Ty::Named {
                args: ts,
                indices: js,
                ..
            },
        ) => {
            out.extend(is.iter().cloned().zip(js.iter().cloned()));
            ps.iter().zip(ts).for_each(|(p, t)| index_pairs(p, t, out))
        }
        (
            Ty::FnPtr {
                params: ps, ret: r, ..
            },
            Ty::FnPtr {
                params: ts, ret: q, ..
            },
        )
        | (
            Ty::ExternFn {
                params: ps, ret: r, ..
            },
            Ty::ExternFn {
                params: ts, ret: q, ..
            },
        ) => {
            index_pairs(r, q, out);
            ps.iter().zip(ts).for_each(|(p, t)| index_pairs(p, t, out))
        }
        _ => {}
    }
}

/// The terms an implementation's indices take where its head stands at the
/// types `ts` and, when known, the trait's indices `idx`
/// (`Kernel.implIndices`, `core.check.trait`): an index standing alone at
/// a position takes the term there; every index must take one, and every
/// other position must then be the same term (`gen.impl.coherence`:
/// indices take no part in selecting it). Without `idx` only the positions
/// in `ts` are read and none is required to agree. `consts` are the terms of
/// the implementation's const parameters, which an index may name.
pub fn impl_indices(
    st: &mut Store,
    m: &super::Impl,
    ts: &[Ty],
    idx: Option<&[Tm]>,
    consts: &[(String, Tm)],
) -> Option<Vec<(String, Tm)>> {
    let mut pairs = vec![];
    for (p, t) in std::iter::once(&m.ty).chain(&m.args).zip(ts) {
        index_pairs(p, t, &mut pairs);
    }
    if let Some(js) = idx {
        pairs.extend(m.trait_indices.iter().cloned().zip(js.iter().cloned()));
    }
    let mut s: Vec<(String, Tm)> = vec![];
    for (p, t) in &pairs {
        if let Some(x) = mk::as_var(st, *p)
            && m.indices.iter().any(|(v, _)| v == x)
            && lookup(&s, x).is_none()
        {
            s.push((x.to_string(), *t));
        }
    }
    if idx.is_some() {
        let all = m
            .indices
            .iter()
            .all(|(v, _)| lookup(&s, v.as_str()).is_some());
        let at: Vec<(String, Tm)> = consts.iter().chain(&s).cloned().collect();
        if !all || !pairs.iter().all(|(p, t)| p.subst(st, &at) == *t) {
            return None;
        }
    }
    Some(s)
}

/// Which implementation a trait at a type uses: the program's
/// implementations and the type parameters in scope, with no logic
/// environment, so erasure resolves members exactly as the checker does.
#[derive(Clone, Copy)]
pub struct Impls<'p, 's> {
    program: &'p Program,
    scope: &'s [TyParam],
    known: Option<&'s Known>,
    /// The functions by name, when there is a table of them.
    functions: Option<&'s Functions<'p>>,
}

impl<'p, 's> Impls<'p, 's> {
    /// Resolution that keeps no answers.
    pub fn new(program: &'p Program, scope: &'s [TyParam]) -> Self {
        Self {
            program,
            scope,
            known: None,
            functions: None,
        }
    }
}

/// How a supertrait is read at the types its trait's parameters take: with
/// terms by the checker, whose store they are in ([`Bound::subst_all`]), and
/// by types alone in erasure, which makes no term.
pub trait Supertraits {
    fn supertrait(&mut self, s: &Bound, types: &[(Name, Ty)]) -> Bound;
}

impl Supertraits for Store {
    fn supertrait(&mut self, s: &Bound, types: &[(Name, Ty)]) -> Bound {
        if s.args.is_empty() && s.bindings.is_empty() {
            return s.clone();
        }
        // an argument or a binding may name the receiver's logical
        // variables, as its snapshot type (`core.ty.assoc`)
        let renaming = param_renaming(self, types);
        s.subst_all(self, types, &renaming)
    }
}

/// Supertraits by types alone.
pub struct TypesOnly;

impl Supertraits for TypesOnly {
    fn supertrait(&mut self, s: &Bound, types: &[(Name, Ty)]) -> Bound {
        s.subst(types)
    }
}

impl<'p> Impls<'p, '_> {
    /// The same implementations under a declaration's own type parameters.
    pub(super) fn under<'t>(&'t self, scope: &'t [TyParam]) -> Impls<'p, 't> {
        Impls {
            program: self.program,
            scope,
            known: None,
            functions: self.functions,
        }
    }

    /// A search for the evidence that `t` implements `i<args..>`: for the
    /// dictionaries elaboration's law search reads a logical type by
    /// (`logic.hole.laws`), and for a member table's entry, whose default
    /// may ask more of its receiver than any call names evidence for
    /// (erasure's `thunk_evidence`): a type parameter by the first of its bounds
    /// in scope that brings the trait, along the first path of supertraits;
    /// any other type by the one implementation whose head matches by
    /// types and whose bounds are met in turn, at no indices. The checker
    /// never calls it: Core checks the evidence a program gives and looks
    /// for none (`core.check.evidence`).
    pub fn search_evidence<C: Supertraits>(
        &self,
        cx: &mut C,
        t: &Ty,
        i: &str,
        args: &[Ty],
    ) -> Option<super::Ev> {
        if let Ty::Param { name } = t {
            let q = self.scope.iter().find(|q| &q.name == name)?;
            let (k, via) = self.path_to(cx, t, &q.bounds, &mut |_, b| {
                b.r#trait == i && b.args == args
            })?;
            return Some(super::Ev::Bound {
                recv: t.clone(),
                k,
                via: via.into(),
            });
        }
        // `Typed` holds by the type's structure (`logic.typeid`)
        if i == super::typeid::TYPED {
            let typed = super::typeid::typed_by(&|_| true, t)
                && super::typeid::params_of(t).into_iter().all(|name| {
                    let a = Ty::Param { name };
                    self.search_evidence(cx, &a, i, args).is_some()
                });
            return typed.then(|| super::typeid::structure(t));
        }
        // the built-in implementation for tuples of scopes
        if let Ty::Tuple { elems, .. } = t
            && self.program.scope_trait.as_deref() == Some(i)
            && elems.len() >= 2
        {
            return Some(super::Ev::Impl {
                name: tuple_scope_impl_name(elems.len()).into(),
                types: elems.clone(),
                indices: List::new(),
                reqs: elems
                    .iter()
                    .map(|u| self.search_evidence(cx, u, i, &[]))
                    .collect::<Option<_>>()?,
            });
        }
        let ts: Vec<Ty> = std::iter::once(t.clone())
            .chain(args.iter().cloned())
            .collect();
        let mut found = (self.program.implementations(i, t))
            .filter(|m| m.indices.is_empty())
            .filter_map(|m| {
                let vars: Vec<&str> = m.type_params.iter().map(|q| q.name.as_str()).collect();
                let head: Vec<Ty> = std::iter::once(m.ty.clone())
                    .chain(m.args.iter().cloned())
                    .collect();
                let mut s = vec![];
                match_tys(&vars, &mut s, &head, &ts)?;
                let types = m
                    .type_params
                    .iter()
                    .map(|q| lookup(&s, q.name.as_str()).cloned())
                    .collect::<Option<Vec<Ty>>>()?;
                let mut reqs = vec![];
                for (q, u) in m.type_params.iter().zip(&types) {
                    for b in &q.bounds {
                        let b = b.subst(&s);
                        reqs.push(self.search_evidence(cx, u, &b.r#trait, &b.args)?);
                    }
                }
                Some(super::Ev::Impl {
                    name: m.name.clone().into(),
                    types: types.into(),
                    indices: List::new(),
                    reqs: reqs.into(),
                })
            });
        match (found.next(), found.next()) {
            (Some(e), None) => Some(e),
            _ => None,
        }
    }

    /// `T` implements `I<args..>`, its indices not asked about
    /// ([`Impls::implements_at`]).
    pub fn implements(&self, st: &mut Store, t: &Ty, i: &str, args: &[Ty]) -> bool {
        self.implements_at(st, t, i, args, None)
    }

    /// `T` implements `I<args..; idx..>` by the bounds in scope
    /// (`Kernel.implementsTy`): a type parameter by a declared bound or one
    /// it brings, an associated type of one by a bound its trait declares
    /// on it, at the same indices. Without `idx` the indices are not asked
    /// about.
    pub fn implements_at(
        &self,
        st: &mut Store,
        t: &Ty,
        i: &str,
        args: &[Ty],
        idx: Option<&[Tm]>,
    ) -> bool {
        // a use gives every index of the trait
        let given = idx.is_none_or(|js| {
            declared(&self.program.traits, i).is_none_or(|tr| tr.indices.len() == js.len())
        });
        given
            && match t {
                Ty::Param { name } => self.scope.iter().any(|q| {
                    &q.name == name
                        && q.bounds.iter().any(|b| {
                            self.closure_at(st, t, b).iter().any(|c| {
                                c.r#trait == i
                                    && c.args == args
                                    && idx.is_none_or(|idx| c.indices == idx)
                            })
                        })
                }),
                Ty::Assoc {
                    r#trait,
                    name,
                    args: ts,
                    indices,
                    ..
                } if matches!(ts.first(), Some(Ty::Param { .. })) => {
                    let recv = &ts[0];
                    let js = &ts[1..];
                    declared(&self.program.traits, r#trait).is_some_and(|tr| {
                        tr.indices.is_empty()
                            && tr.params.len() == js.len()
                            && self.implements_at(st, recv, r#trait, js, Some(&[]))
                            && self
                                .assoc_requirements(st, tr, name, recv, js, &[], indices)
                                .iter()
                                .any(|b| {
                                    self.closure_at(st, t, b).iter().any(|c| {
                                        c.r#trait == i
                                            && c.args == args
                                            && idx.is_none_or(|idx| c.indices == idx)
                                    })
                                })
                    })
                }
                // no implementation is looked for: a concrete type
                // implements a trait only by the evidence a program gives
                // (`core.check.evidence`)
                _ => false,
            }
    }

    /// `T` meets the bound `b`: it implements the trait at the bound's
    /// indices, and each associated type the bound fixes is that type
    /// (`core.check.trait`, `core.ty.assoc`, `Kernel.meets`).
    pub fn meets(&self, st: &mut Store, t: &Ty, b: &Bound) -> bool {
        self.meets_at(st, t, b, true)
    }

    /// [`Impls::meets`], at the bound's indices only when `indexed`.
    pub fn meets_at(&self, st: &mut Store, t: &Ty, b: &Bound, indexed: bool) -> bool {
        self.implements_at(
            st,
            t,
            &b.r#trait,
            &b.args,
            indexed.then_some(&b.indices[..]),
        ) && b.bindings.iter().all(|(n, u)| {
            let at = Ty::Assoc {
                r#trait: b.r#trait,
                name: (*n),
                args: std::iter::once(t.clone())
                    .chain(b.args.iter().cloned())
                    .collect(),
                indices: List::new(),
                evidence: Default::default(),
            };
            self.norm_ty(st, &at) == self.norm_ty(st, u)
        })
    }

    /// The bounds a bound `b` on the receiver `t` brings: `b` and,
    /// transitively, each supertrait at its arguments, with `Self` the
    /// receiver and the trait's parameters `b`'s arguments, breadth first
    /// (`Kernel.Program.closureAt`). Requires an acyclic supertrait graph.
    pub fn closure_at(&self, st: &mut Store, t: &Ty, b: &Bound) -> Vec<Bound> {
        let mut seen: Vec<Bound> = vec![];
        let mut todo = std::collections::VecDeque::from([b.clone()]);
        while let Some(c) = todo.pop_front() {
            if seen.contains(&c) {
                continue;
            }
            if let Some(tr) = declared(&self.program.traits, &c.r#trait)
                && !tr.supers.is_empty()
            {
                let mut sigma = vec![(Name::new("Self"), t.clone())];
                sigma.extend(tr.params.iter().cloned().zip(c.args.iter().cloned()));
                // the trait's indices are the bound's
                let iota = index_names(&tr.indices, &c.indices);
                // a binding may name the receiver's logical variables, as
                // its snapshot type (`core.ty.assoc`); most supertraits are a
                // name alone
                let renaming = match tr.supers.iter().all(Bound::is_name) {
                    true => vec![],
                    false => param_renaming(st, &sigma),
                };
                todo.extend(tr.supers.iter().map(|s| {
                    let mut s = s.subst_all(st, &sigma, &renaming);
                    s.indices = s.indices.iter().map(|x| x.subst(st, &iota)).collect();
                    s
                }));
            }
            seen.push(c);
        }
        seen
    }

    /// Instantiate the declared requirements at the same receiver at a
    /// projection and at an implementation (`Kernel.assocRequirements`).
    /// `own` are the values of the associated type's logical parameters.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn assoc_requirements(
        &self,
        st: &mut Store,
        tr: &super::TraitDecl,
        name: &str,
        recv: &Ty,
        args: &[Ty],
        indices: &[Tm],
        own: &[Tm],
    ) -> Vec<Bound> {
        if tr.assoc_bounds.is_empty() {
            return vec![];
        }
        let mut sigma = vec![(Name::new("Self"), recv.clone())];
        sigma.extend(tr.params.iter().cloned().zip(args.iter().cloned()));
        let iota = index_names(&tr.indices, indices);
        let mut renaming = param_renaming(st, &sigma);
        if let Some(params) = lookup(&tr.assoc_params, name) {
            renaming.extend(
                params
                    .iter()
                    .map(|(x, _)| x.clone())
                    .zip(own.iter().copied()),
            );
        }
        tr.assoc_bounds
            .iter()
            .filter(|(n, _)| n == name)
            .map(|(_, b)| {
                let mut b = b.subst_all(st, &sigma, &renaming);
                for a in &mut b.args {
                    *a = self.norm_ty(st, a);
                }
                b.indices = b.indices.iter().map(|x| x.subst(st, &iota)).collect();
                b
            })
            .collect()
    }

    /// [`Impls::closure_at`] by types alone, for erasure: indices are
    /// erased, so each bound's are left out.
    pub fn closure_types(&self, t: &Ty, b: &Bound) -> Vec<Bound> {
        let erased = |b: &Bound| Bound {
            r#trait: b.r#trait,
            args: b.args.clone(),
            indices: List::new(),
            bindings: b.bindings.clone(),
        };
        let mut seen: Vec<Bound> = vec![];
        let mut todo = std::collections::VecDeque::from([erased(b)]);
        while let Some(c) = todo.pop_front() {
            if seen.contains(&c) {
                continue;
            }
            if let Some(tr) = declared(&self.program.traits, &c.r#trait) {
                let mut sigma = vec![(Name::new("Self"), t.clone())];
                sigma.extend(tr.params.iter().cloned().zip(c.args.iter().cloned()));
                todo.extend(tr.supers.iter().map(|s| erased(&s.subst(&sigma))));
            }
            seen.push(c);
        }
        seen
    }

    /// The traits a bound on `i` brings, once per name regardless of arguments.
    pub fn bound_closure(&self, i: &str) -> Vec<Name> {
        let mut names = vec![Name::new(i)];
        let mut next = 0;
        while next < names.len() {
            if let Some(tr) = declared(&self.program.traits, &names[next]) {
                for s in &tr.supers {
                    if !names.contains(&s.r#trait) {
                        names.push(s.r#trait);
                    }
                }
            }
            next += 1;
        }
        names
    }

    /// Direct bounds first, then inherited applications (`Kernel.boundSlots`).
    fn bound_slots(&self, st: &mut Store, q: &TyParam) -> Vec<(Name, Bound)> {
        let me = Ty::Param { name: q.name };
        let inherited = q.bounds.iter().flat_map(|b| self.closure_at(st, &me, b));
        let mut out: Vec<(Name, Bound)> = vec![];
        for b in q.bounds.iter().cloned().chain(inherited) {
            let family = out.iter().filter(|(_, o)| o.r#trait == b.r#trait);
            if !family.clone().any(|(_, o)| o.args == b.args) {
                out.push((slot_trait(&b.r#trait, family.count()).into(), b));
            }
        }
        out
    }

    /// The implementation evidence names (`Kernel.Program.implNamed`,
    /// `core.check.evidence`): one the program declares, or a built-in one,
    /// for tuples of scopes or for the `Drop` of a type that is `Discard`.
    pub fn impl_named(&self, st: &mut Store, name: &str) -> Option<Cow<'p, super::Impl>> {
        if let Some(m) = tuple_scope_impl(self.program, name, Some(st)) {
            return Some(Cow::Owned(m));
        }
        if let Some(m) = discard_impl(self.program, name, Some(st)) {
            return Some(Cow::Owned(m));
        }
        declared(&self.program.impls, name).map(Cow::Borrowed)
    }

    /// What the implementation `m` is at the types and index terms evidence
    /// gives: the types of its parameters, and the terms of its indices and
    /// of its const parameters.
    fn instance(
        &self,
        st: &mut Store,
        m: &super::Impl,
        types: &[Ty],
        indices: &[Tm],
    ) -> ParamSubst {
        let (sigma, mut iota) = impl_subst(m, types, indices);
        iota.extend(self.const_terms(st, &sigma));
        (sigma, iota)
    }

    /// The terms for the const parameters among those `types` replaces
    /// (`Kernel.constTerms`).
    fn const_terms(&self, st: &mut Store, types: &[(Name, Ty)]) -> Vec<(String, Tm)> {
        let width = self.program.pointer_width.unwrap_or(64);
        let mut out = vec![];
        for (a, t) in types {
            if let Ty::Const { arg } = t {
                out.extend(const_var_terms(st, width, a, arg));
            }
        }
        out
    }

    /// An associated snapshot may mention an implementation parameter, one
    /// of `params`, or an associated type of one, by its snapshot type,
    /// model type, model function or layout, or a bound's dictionary, even
    /// when the trait has no indices. Instantiate those variables in both the
    /// requirements and the outputs of an implementation
    /// (`Kernel.bindingTerms`). `evs` is
    /// the evidence of each parameter's bounds, by which its associated
    /// types and dictionaries are read; `indices` has the terms of the const
    /// parameters.
    fn binding_terms<'a>(
        &self,
        st: &mut Store,
        types: &[(Name, Ty)],
        indices: &[(String, Tm)],
        params: &[TyParam],
        evs: &[(Name, Vec<super::Ev>)],
        bindings: impl Iterator<Item = &'a Ty> + Clone,
    ) -> Vec<(String, Tm)> {
        let mentions = |st: &mut Store, p: &dyn Fn(&str) -> bool| {
            bindings
                .clone()
                .any(|u| matches!(u, Ty::Logical { .. }) && u.any_name(st, p))
        };
        // an associated type with logical parameters is a function of them
        let mut variables: Vec<(Name, Ty, Vec<Ty>)> = vec![];
        let mut dicts: Vec<(String, super::Ev)> = vec![];
        for (a, t) in types {
            if matches!(t, Ty::Const { .. }) {
                continue;
            }
            variables.push((*a, t.clone(), vec![]));
            let of_a = |x: &str| {
                x.strip_prefix(a.as_str())
                    .is_some_and(|x| x.starts_with("::"))
            };
            let Some(q) = params.iter().find(|q| &q.name == a) else {
                continue;
            };
            if !mentions(st, &of_a) {
                continue;
            }
            for (key, formal) in self.bound_slots(st, q) {
                let b = formal.subst(types);
                let es = lookup(evs, a.as_str()).map_or(&[][..], |es| es);
                let e = self.slot_ev(st, q, es, &formal);
                let dict = dict_name(a, &key);
                if let Some(e) = &e
                    && mentions(st, &|x| x == dict)
                {
                    dicts.push((dict, e.clone()));
                }
                let traits = &self.program.traits;
                let assocs = traits.iter().find(|tr| tr.name == b.r#trait);
                for (tr, n) in assocs
                    .iter()
                    .flat_map(|tr| tr.assocs.iter().map(move |n| (tr, n)))
                {
                    let over = self.assoc_index_tys(st, tr, n, t, &b.args, e.as_ref());
                    let assoc = Ty::Assoc {
                        r#trait: b.r#trait,
                        name: *n,
                        args: std::iter::once(t.clone())
                            .chain(b.args.iter().cloned())
                            .collect(),
                        indices: bound_indices(st, over.len()).into(),
                        evidence: super::Evidence(e.iter().cloned().collect()),
                    };
                    variables.push((assoc_name(a, &key, n).into(), assoc, over));
                }
            }
        }
        let mut terms = indices.to_vec();
        let mut shapes = None;
        for (dict, e) in dicts {
            let k = shapes.get_or_insert_with(|| self.shapes());
            if let Some(w) = k.ev_dict(st, Walk::TOP, &e) {
                terms.push((dict, w));
            }
        }
        for (variable, t, over) in &variables {
            // what the variable's type gives each of its logical variables
            // (`type_var_context`, `Kernel::type_terms`)
            type OfType = fn(&Kernel, &mut Store, &Ty) -> Tm;
            let of_type: [(String, OfType); 8] = [
                (variable.to_string(), |k, st, t| k.image(st, t)),
                (model_name(variable), |k, st, t| k.model_image(st, t)),
                (model_fn_name(variable), |k, st, t| k.model_fn(st, t)),
                (layout_name(variable), |k, st, t| k.layout(st, t)),
                (ExactAs::Itself.name(variable), |k, st, t| k.exact(st, t)),
                (ExactAs::Snap.name(variable), |k, st, t| {
                    k.exact_as(st, ExactAs::Snap, t)
                }),
                (ExactAs::Model.name(variable), |k, st, t| {
                    k.exact_as(st, ExactAs::Model, t)
                }),
                (ExactAs::Argument.name(variable), |k, st, t| {
                    k.exact_as(st, ExactAs::Argument, t)
                }),
            ];
            for (name, term) in of_type {
                if !mentions(st, &|x| x == name) {
                    continue;
                }
                let k = shapes.get_or_insert_with(|| self.shapes());
                let term = term(k, st, t);
                let term = over.iter().rev().fold(term, |body, u| {
                    let domain = k.model_image(st, u);
                    mk::lam(st, domain, body)
                });
                terms.push((name, term));
            }
        }
        terms
    }

    /// A kernel for the shapes of types, which take the program and the scope
    /// only: resolving a trait must not admit the program.
    fn shapes(&self) -> Kernel<'p> {
        Kernel::of_types(self.program).scoped(self.scope.to_vec())
    }

    /// The bound `bound recv k via` stands for: the `k`-th bound of the
    /// type parameter `recv` in scope, or the `k`-th bound its trait
    /// declares on the associated type `recv` of a type parameter whose
    /// trait is in scope, followed along `via`, each step the supertrait at
    /// that position, at its arguments (`Kernel.Program.boundAlong`,
    /// `core.check.evidence`).
    pub fn bound_along(&self, st: &mut Store, recv: &Ty, k: usize, via: &[usize]) -> Option<Bound> {
        let mut b = match recv {
            Ty::Param { name } => self
                .scope
                .iter()
                .find(|q| &q.name == name)?
                .bounds
                .get(k)?
                .clone(),
            Ty::Assoc {
                r#trait,
                name,
                args: ts,
                indices,
                ..
            } if matches!(ts.first(), Some(Ty::Param { .. })) => {
                let (a, js) = ts.split_first()?;
                let tr = declared(&self.program.traits, r#trait)?;
                if !(tr.indices.is_empty()
                    && tr.params.len() == js.len()
                    && self.implements_at(st, a, r#trait, js, Some(&[])))
                {
                    return None;
                }
                self.assoc_requirements(st, tr, name, a, js, &[], indices)
                    .into_iter()
                    .nth(k)?
            }
            _ => return None,
        };
        for &j in via {
            let tr = declared(&self.program.traits, &b.r#trait)?;
            let sup = tr.supers.get(j)?;
            let iota = index_names(&tr.indices, &b.indices);
            let mut sigma = vec![(Name::new("Self"), recv.clone())];
            sigma.extend(tr.params.iter().cloned().zip(b.args.iter().cloned()));
            let mut next = st.supertrait(sup, &sigma);
            next.indices = next.indices.iter().map(|x| x.subst(st, &iota)).collect();
            b = next;
        }
        Some(b)
    }

    /// Evidence with the type parameters of `sigma` replaced, each
    /// carrying the evidence `evs` of its bounds, and the indices of `iota`
    /// (`Kernel.Program.substEv`, `core.check.evidence`): a bound of a
    /// replaced parameter becomes that parameter's evidence for it,
    /// followed along the bound's path; a bound of a parameter `sigma`
    /// leaves alone stays. The types the evidence is at are types under the
    /// substitution like any other ([`Impls::subst_ty_ev`], by the bounds of
    /// `params`). `None` where a replaced parameter has no evidence for the
    /// bound.
    pub fn subst_ev(
        &self,
        st: &mut Store,
        sigma: &[(Name, Ty)],
        iota: &[(String, Tm)],
        evs: &[(Name, Vec<super::Ev>)],
        params: &[TyParam],
        e: &super::Ev,
    ) -> Option<super::Ev> {
        match e {
            super::Ev::Impl {
                name,
                types,
                indices,
                reqs,
            } => {
                let reqs = reqs
                    .iter()
                    .map(|r| self.subst_ev(st, sigma, iota, evs, params, r))
                    .collect::<Option<Vec<_>>>()?;
                Some(super::Ev::Impl {
                    name: *name,
                    types: types
                        .iter()
                        .map(|t| self.subst_ty_ev(st, sigma, iota, evs, params, t))
                        .collect(),
                    indices: indices.iter().map(|x| x.subst(st, iota)).collect(),
                    reqs: reqs.into(),
                })
            }
            super::Ev::Bound {
                recv: Ty::Param { name: a },
                k,
                via,
            } => {
                if lookup(sigma, a.as_str()).is_none() {
                    return Some(e.clone());
                }
                let mut e = lookup(evs, a.as_str())?.get(*k)?.clone();
                for &j in via {
                    e = self.follow_ev(st, &e, j)?;
                }
                Some(e)
            }
            super::Ev::Bound { recv, k, via } => {
                let substituted = self.subst_ty_ev(st, sigma, iota, evs, params, recv);
                let kept = super::Ev::Bound {
                    recv: substituted.clone(),
                    k: *k,
                    via: via.clone(),
                };
                // a bound on an associated type `<a as J>::N` of a replaced
                // parameter: where an implementation meets `J` at `a`'s
                // type, the evidence it gives for that bound of `N`,
                // followed along the bound's path
                let (
                    Ty::Assoc {
                        r#trait: j,
                        name: n,
                        args,
                        ..
                    },
                    Ty::Assoc {
                        args: closed,
                        indices: own,
                        ..
                    },
                ) = (recv, &substituted)
                else {
                    return Some(kept);
                };
                let Some(Ty::Param { name: a }) = args.first() else {
                    return Some(kept);
                };
                let (Some(t), Some(js)) = (lookup(sigma, a.as_str()), closed.get(1..)) else {
                    return Some(kept);
                };
                let by_impl = lookup(evs, a.as_str()).into_iter().flatten().find_map(|e| {
                    let super::Ev::Impl {
                        name,
                        types,
                        indices,
                        ..
                    } = e
                    else {
                        return None;
                    };
                    let m = self.impl_named(st, name)?;
                    let (si, ii) = self.instance(st, &m, types, indices);
                    let b = Bound {
                        r#trait: m.r#trait.clone().into(),
                        args: m.args.iter().map(|u| u.subst(st, &si, &ii)).collect(),
                        indices: List::new(),
                        bindings: List::new(),
                    };
                    let at = |_: &mut Store, c: &Bound| c.r#trait == *j && c.args[..] == js[..];
                    let (_, path) = self.path_to(st, t, &[b], &mut { at })?;
                    let mut e = e.clone();
                    for step in path {
                        e = self.follow_ev(st, &e, step)?;
                    }
                    Some(e)
                });
                let Some(super::Ev::Impl {
                    name,
                    types,
                    indices,
                    reqs,
                }) = by_impl
                else {
                    return Some(kept);
                };
                let m = self.impl_named(st, &name)?;
                let given = lookup(&m.assoc_evidence, n.as_str())?.get(*k)?;
                let (si, mut ii) = self.instance(st, &m, &types, &indices);
                ii.extend(assoc_iota(&m, n, own));
                let mut e = self.subst_ev(
                    st,
                    &si,
                    &ii,
                    &evidence_for(&m.type_params, &reqs),
                    &m.type_params,
                    given,
                )?;
                for &step in via {
                    e = self.follow_ev(st, &e, step)?;
                }
                Some(e)
            }
        }
    }

    /// Evidence for the supertrait at position `j` of the trait evidence
    /// `e` proves: a bound's path one step longer, or the supertrait
    /// evidence the named implementation carries, at the evidence's types,
    /// indices and requirements (`Kernel.Program.followEv`).
    pub fn follow_ev(&self, st: &mut Store, e: &super::Ev, j: usize) -> Option<super::Ev> {
        match e {
            super::Ev::Bound { recv, k, via } => Some(super::Ev::Bound {
                recv: recv.clone(),
                k: *k,
                via: via.iter().copied().chain([j]).collect(),
            }),
            super::Ev::Impl {
                name,
                types,
                indices,
                reqs,
            } => {
                let m = self.impl_named(st, name)?;
                let s = m.supers.get(j)?;
                let (sigma, iota) = self.instance(st, &m, types, indices);
                let evs = evidence_for(&m.type_params, reqs);
                self.subst_ev(st, &sigma, &iota, &evs, &m.type_params, s)
            }
        }
    }

    /// The position of the first of `bs`, the bounds of the receiver
    /// `recv`, whose closure has a bound `found` picks, and the positions
    /// of supertraits from it to the first such bound, breadth first, each
    /// supertrait at its arguments: a trait applied at two argument lists
    /// is two bounds. No implementation is consulted. As in
    /// `Kernel.Program.closureAt`, the depth limit counts edges on a path
    /// (`Kernel.Program.pathTo`, `core.check.evidence`).
    pub fn path_to<C: Supertraits>(
        &self,
        cx: &mut C,
        recv: &Ty,
        bs: &[Bound],
        found: &mut dyn FnMut(&mut C, &Bound) -> bool,
    ) -> Option<(usize, Vec<usize>)> {
        bs.iter().enumerate().find_map(|(k, b)| {
            let mut todo = std::collections::VecDeque::from([(b.clone(), vec![])]);
            let mut seen: Vec<Bound> = vec![];
            while let Some((b, via)) = todo.pop_front() {
                if found(cx, &b) {
                    return Some((k, via));
                }
                if via.len() >= self.program.traits.len() || seen.contains(&b) {
                    continue;
                }
                if let Some(tr) = declared(&self.program.traits, &b.r#trait) {
                    let mut sigma = vec![(Name::new("Self"), recv.clone())];
                    sigma.extend(tr.params.iter().cloned().zip(b.args.iter().cloned()));
                    for (n, sup) in tr.supers.iter().enumerate() {
                        let mut via = via.clone();
                        via.push(n);
                        todo.push_back((cx.supertrait(sup, &sigma), via));
                    }
                }
                seen.push(b);
            }
            None
        })
    }

    /// The evidence for the first bound `found` picks among those the type
    /// parameter `p` brings, from `es`, the evidence for its declared
    /// bounds: along the first path of supertraits from a declared bound to
    /// it (`Kernel.Program.broughtEv`, `core.check.evidence`).
    pub fn brought_ev(
        &self,
        st: &mut Store,
        p: &TyParam,
        es: &[super::Ev],
        found: &mut dyn FnMut(&mut Store, &Bound) -> bool,
    ) -> Option<super::Ev> {
        let me = Ty::Param { name: p.name };
        let (k, via) = self.path_to(st, &me, &p.bounds, found)?;
        let mut e = es.get(k)?.clone();
        for j in via {
            e = self.follow_ev(st, &e, j)?;
        }
        Some(e)
    }

    /// The evidence for `formal`, one of the bounds the type parameter `q`
    /// brings ([`Impls::bound_slots`]), from `es`, the evidence for its
    /// declared bounds: a declared bound's own; a supertrait's that of a
    /// declared bound's evidence along the first path of supertraits to it
    /// (`Kernel.Program.slotEv`). No implementation is looked for
    /// (`core.check.evidence`).
    fn slot_ev(
        &self,
        st: &mut Store,
        q: &TyParam,
        es: &[super::Ev],
        formal: &Bound,
    ) -> Option<super::Ev> {
        let at = |b: &Bound| b.r#trait == formal.r#trait && b.args == formal.args;
        match q.bounds.iter().zip(es).find(|(b, _)| at(b)) {
            Some((_, e)) => Some(e.clone()),
            None if es.is_empty() => None,
            None => self.brought_ev(st, q, es, &mut |_, b| at(b)),
        }
    }

    /// What `<recv as I<args..>>::N<own..>[e]` is by the implementation
    /// evidence `e` names (`Kernel.Program.evAssoc`, `core.check.evidence`):
    /// its definition of `N`, at the evidence's types, indices and
    /// requirements and with the definition's own logical parameters at
    /// `own`, once `e` proves the receiver meets the trait there.
    #[allow(clippy::too_many_arguments)]
    pub fn ev_assoc(
        &self,
        st: &mut Store,
        e: &super::Ev,
        recv: &Ty,
        i: &str,
        args: &[Ty],
        n: &str,
        own: &[Tm],
    ) -> Option<Ty> {
        let super::Ev::Impl {
            name,
            types,
            indices,
            reqs,
        } = e
        else {
            return None;
        };
        let m = self.impl_named(st, name)?;
        let (sigma, mut iota) = self.instance(st, &m, types, indices);
        let b = Bound {
            r#trait: i.into(),
            args: args.to_vec().into(),
            indices: m.trait_indices.iter().map(|x| x.subst(st, &iota)).collect(),
            bindings: List::new(),
        };
        if !self.check_evidence(st, e, recv, &b) {
            return None;
        }
        let d = lookup(&m.assoc_tys, n)?;
        iota.extend(assoc_iota(&m, n, own));
        let evs = evidence_for(&m.type_params, reqs);
        let ps = &m.type_params;
        let terms = self.binding_terms(st, &sigma, &iota, ps, &evs, std::iter::once(d));
        Some(self.subst_ty_ev(st, &sigma, &terms, &evs, ps, d))
    }

    /// A type a declaration writes over its type parameters `params`, at
    /// the types `sigma` and the indices `iota` (`under` in
    /// `Kernel.checkEvidence` and `Kernel.boundsMetBy`): the logical
    /// variables of the parameters are instantiated with them.
    pub(super) fn ty_at(
        &self,
        st: &mut Store,
        params: &[TyParam],
        sigma: &[(Name, Ty)],
        iota: &[(String, Tm)],
        evs: &[(Name, Vec<super::Ev>)],
        t: &Ty,
    ) -> Ty {
        let terms = self.binding_terms(st, sigma, iota, params, evs, std::iter::once(t));
        self.subst_ty_ev(st, sigma, &terms, evs, params, t)
    }

    /// Each bound of the type parameters `params` with the type it is
    /// asked of, at the types `sigma` and the indices `iota`.
    fn bounds_at(
        &self,
        st: &mut Store,
        params: &[TyParam],
        sigma: &[(Name, Ty)],
        iota: &[(String, Tm)],
        evs: &[(Name, Vec<super::Ev>)],
    ) -> Vec<(Ty, Bound)> {
        let mut out = vec![];
        for q in params {
            for b in &q.bounds {
                let mut at = |t: &Ty| self.ty_at(st, params, sigma, iota, evs, t);
                let args = b.args.iter().map(&mut at).collect();
                let bindings = b.bindings.iter().map(|(n, t)| (*n, at(t))).collect();
                let t = lookup(sigma, q.name.as_str()).cloned();
                let b = Bound {
                    r#trait: b.r#trait,
                    args,
                    indices: b.indices.iter().map(|x| x.subst(st, iota)).collect(),
                    bindings,
                };
                let own = || Ty::Param { name: q.name };
                out.push((t.unwrap_or_else(own), b));
            }
        }
        out
    }

    /// A type with the type parameters of `sigma` replaced and the indices
    /// of `iota`, substitution carrying evidence (`Kernel.Program.substTyEv`,
    /// `core.check.evidence`): each projection of one of `params` first
    /// takes the evidence of the bound it projects from, and that evidence
    /// then becomes the replacing type's, from `evs`.
    pub fn subst_ty_ev(
        &self,
        st: &mut Store,
        sigma: &[(Name, Ty)],
        iota: &[(String, Tm)],
        evs: &[(Name, Vec<super::Ev>)],
        params: &[TyParam],
        t: &Ty,
    ) -> Ty {
        let u = self
            .annotate_ev(
                st,
                &mut |st, u| self.under(params).norm_ty(st, u),
                params,
                evs,
                t,
            )
            .map_ev(st, &mut |st, e| {
                self.subst_ev(st, sigma, iota, evs, params, e)
                    .unwrap_or_else(|| e.clone())
            });
        u.subst(st, sigma, iota)
    }

    /// The type at the types `sigma` for parameters in scope, normalized.
    pub(super) fn at_types(&self, st: &mut Store, sigma: &[(Name, Ty)], t: &Ty) -> Ty {
        let terms = self.binding_terms(st, sigma, &[], self.scope, &[], std::iter::once(t));
        let t = self.subst_ty_ev(st, sigma, &terms, &[], self.scope, t);
        self.norm_ty(st, &t)
    }

    /// The types of the logical parameters of the associated type `n` of `t`
    /// at the receiver `recv` and the trait's arguments `args`, where `own`
    /// is the evidence that `recv` meets the trait there: a parameter's
    /// type may be another associated type of `Self`, which that evidence
    /// works out (`Kernel.Program.assocIndexTys`, `core.check.evidence`).
    pub fn assoc_index_tys(
        &self,
        st: &mut Store,
        t: &super::TraitDecl,
        n: &str,
        recv: &Ty,
        args: &[Ty],
        own: Option<&super::Ev>,
    ) -> Vec<Ty> {
        let Some(ps) = lookup(&t.assoc_params, n).filter(|ps| !ps.is_empty()) else {
            return vec![];
        };
        let sigma: Vec<(Name, Ty)> = std::iter::once((Name::new("Self"), recv.clone()))
            .chain(t.params.iter().cloned().zip(args.iter().cloned()))
            .collect();
        let evs = [(Name::new("Self"), own.into_iter().cloned().collect())];
        let params = lead(st, t);
        ps.iter()
            .map(|(_, a)| self.subst_ty_ev(st, &sigma, &[], &evs, &params, a))
            .collect()
    }

    /// A type with each projection `a::N` of one of `params` that carries
    /// no evidence given the evidence of the bound of `a` it projects from:
    /// the first of `a`'s bounds whose trait is or has the projection's
    /// trait at its arguments, as the bounds of `params` make both, along
    /// the first path of supertraits, where `evs` gives `a`
    /// evidence for that bound to carry (`Kernel.Program.annotateEv`).
    /// `read` works a type out under the bounds of `params`.
    pub fn annotate_ev<C: Supertraits>(
        &self,
        cx: &mut C,
        read: &mut dyn FnMut(&mut C, &Ty) -> Ty,
        params: &[TyParam],
        evs: &[(Name, Vec<super::Ev>)],
        t: &Ty,
    ) -> Ty {
        if params.is_empty() || evs.is_empty() {
            return t.clone();
        }
        let all = |cx: &mut C, read: &mut dyn FnMut(&mut C, &Ty) -> Ty, ts: &[Ty]| {
            ts.iter()
                .map(|t| self.annotate_ev(cx, read, params, evs, t))
                .collect::<Vec<_>>()
        };
        match t {
            Ty::Ptr { target } => Ty::Ptr {
                target: Box::new(self.annotate_ev(cx, read, params, evs, target)),
            },
            Ty::Static { target } => Ty::Static {
                target: Box::new(self.annotate_ev(cx, read, params, evs, target)),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: Box::new(self.annotate_ev(cx, read, params, evs, elem)),
                len: len.clone(),
            },
            Ty::Slice { elem } => Ty::Slice {
                elem: Box::new(self.annotate_ev(cx, read, params, evs, elem)),
            },
            Ty::Tuple { elems, proofs } => Ty::Tuple {
                elems: all(cx, read, elems).into(),
                proofs: proofs.clone(),
            },
            Ty::Named {
                name,
                args,
                indices,
                evidence,
            } => Ty::Named {
                name: *name,
                args: all(cx, read, args).into(),
                indices: indices.clone(),
                evidence: evidence.clone(),
            },
            Ty::FnPtr {
                modes,
                params: ps,
                ret,
            } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(cx, read, ps).into(),
                ret: Box::new(self.annotate_ev(cx, read, params, evs, ret)),
            },
            Ty::ExternFn {
                modes,
                params: ps,
                ret,
            } => Ty::ExternFn {
                modes: modes.clone(),
                params: all(cx, read, ps).into(),
                ret: Box::new(self.annotate_ev(cx, read, params, evs, ret)),
            },
            Ty::Any {
                binders,
                logicals,
                body,
            } => Ty::Any {
                binders: binders.clone(),
                logicals: logicals.clone(),
                body: Box::new(self.annotate_ev(cx, read, params, evs, body)),
            },
            Ty::Logical { ty, form } => Ty::Logical {
                ty: ty.clone(),
                form: form.map(&mut |t| self.annotate_ev(cx, read, params, evs, t)),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
                evidence,
            } => {
                let ts = all(cx, read, args);
                let found = match (ts.first(), evidence.is_empty()) {
                    (Some(Ty::Param { name: a }), true) => params
                        .iter()
                        .find(|q| &q.name == a)
                        .and_then(|q| {
                            // `F: J<I::Item>` where `I: Src<Item = u32>` is a
                            // bound at `u32`
                            let at: Vec<Ty> = args[1..].iter().map(|a| read(cx, a)).collect();
                            self.path_to(cx, &ts[0], &q.bounds, &mut |cx, b| {
                                b.r#trait == *r#trait
                                    && b.args.len() == at.len()
                                    && b.args.iter().zip(&at).all(|(x, y)| read(cx, x) == *y)
                            })
                        })
                        .filter(|(k, _)| {
                            lookup(evs, a.as_str()).is_some_and(|es| es.get(*k).is_some())
                        })
                        .map(|(k, via)| {
                            super::Evidence(
                                vec![super::Ev::Bound {
                                    recv: Ty::Param { name: *a },
                                    k,
                                    via: via.into(),
                                }]
                                .into(),
                            )
                        }),
                    _ => None,
                };
                Ty::Assoc {
                    r#trait: *r#trait,
                    name: *name,
                    args: ts.into(),
                    indices: indices.clone(),
                    evidence: found.unwrap_or_else(|| evidence.clone()),
                }
            }
            _ => t.clone(),
        }
    }

    /// A type a declaration writes over its type parameters `params`, at
    /// `types`, its logical variables and indices as `s` gives them:
    /// substitution carries evidence, each bounded type and projection
    /// taking what meets its bounds at `types` from `evs`
    /// (`Kernel.Program.declTyAt`, `core.check.evidence`).
    fn decl_ty_at(
        &self,
        st: &mut Store,
        params: &[TyParam],
        types: &[(Name, Ty)],
        evs: &[(Name, Vec<super::Ev>)],
        (s, levels): (&[(String, Tm)], &[u32]),
        t: &Ty,
    ) -> Ty {
        // most fields write no type that carries evidence
        if !carries_evidence(t) {
            return t.subst_at(st, types, s, levels);
        }
        let u = self
            .annotate_ev(
                st,
                &mut |st, u| self.under(params).norm_ty(st, u),
                params,
                evs,
                t,
            )
            .map_ev(st, &mut |st, e| {
                self.subst_ev(st, types, s, evs, params, e)
                    .unwrap_or_else(|| e.clone())
            });
        u.subst_at(st, types, s, levels)
    }

    /// [`Impls::decl_ty_at`] at the arguments and evidence of an instance,
    /// its indices left as the declaration writes them: enough for a layout
    /// or a class, which no index is part of (`Kernel.Program.partTyAt`).
    fn part_ty(
        &self,
        st: &mut Store,
        params: &[TyParam],
        types: &[(Name, Ty)],
        es: &[super::Ev],
        t: &Ty,
    ) -> Ty {
        self.decl_ty_at(st, params, types, &evidence_for(params, es), (&[], &[]), t)
    }

    fn with_classes<R>(&self, st: &mut Store, f: impl FnOnce(&Classes<'_>) -> R) -> R {
        // `Classes` reads types through shared closures
        let st = RefCell::new(st);
        f(&Classes {
            structs: &self.program.structs,
            enums: &self.program.enums,
            traits: &self.program.traits,
            scope: self.scope,
            norm: &|t| self.norm_ty(&mut st.borrow_mut(), t),
            part: &|params, types, es, t| self.part_ty(&mut st.borrow_mut(), params, types, es, t),
        })
    }

    /// A value of the type may be discarded (`types.class.discard`):
    /// nothing in it is declared `!Discard`, is a linear permission, or is
    /// a type parameter marked `?Discard` (`Kernel.isDiscardF`). A type's own
    /// `drop` consumes its fields, whatever they are: the type is `Discard`
    /// when that function asks for nothing and gives nothing
    /// (`values.drop.discard`).
    pub(super) fn discard(&self, st: &mut Store, fuel: u32, t: &Ty) -> bool {
        let Some(n) = fuel.checked_sub(1) else {
            return false;
        };
        if let Some(parts) = class_components(t) {
            return parts.iter().all(|part| self.discard(st, fuel, part));
        }
        let t = self.norm_ty(st, t);
        let mut discard = |u: &Ty| self.discard(st, n, u);
        match t {
            Ty::Assoc { r#trait, name, .. } => declared(&self.program.traits, &r#trait)
                .is_some_and(|tr| {
                    tr.assocs.contains(&name) && !tr.maybe_linear_assocs.contains(&name)
                }),
            Ty::Tuple { elems, .. } => elems.iter().all(discard),
            Ty::Array { elem, .. } => discard(&elem),
            Ty::Any { binders, body, .. } => {
                let scope = super::any::in_any(self.scope, &binders);
                self.under(&scope).discard(st, n, &body)
            }
            Ty::Param { name } => self.scope.iter().any(|q| q.name == name && !q.maybe_linear),
            Ty::Named {
                name,
                args,
                evidence,
                ..
            } => {
                let sigma = |ps: &[TyParam]| -> Vec<(Name, Ty)> {
                    ps.iter()
                        .map(|q| q.name)
                        .zip(args.iter().cloned())
                        .collect()
                };
                if let Some(d) = declared(&self.program.structs, &name) {
                    if d.linear || d.foreign {
                        return false;
                    }
                    if let Some(f) = &d.drop {
                        return self.discard_by_drop(st, n, &d.type_params, &args, &evidence.0, f);
                    }
                    let (ps, s) = (&d.type_params, sigma(&d.type_params));
                    d.parts().all(|u| {
                        let u = self.part_ty(st, ps, &s, &evidence.0, u);
                        self.discard(st, n, &u)
                    })
                } else if let Some(d) = declared(&self.program.enums, &name) {
                    // a union is dropped only where its variant is known
                    // (`values.drop.union`): implicitly, only when plain
                    if d.linear || d.union && !d.plain {
                        return false;
                    }
                    if let Some(f) = &d.drop
                        && !d.union
                    {
                        return self.discard_by_drop(st, n, &d.type_params, &args, &evidence.0, f);
                    }
                    let (ps, s) = (&d.type_params, sigma(&d.type_params));
                    d.variants.iter().flat_map(|v| &v.1).all(|u| {
                        let u = self.part_ty(st, ps, &s, &evidence.0, u);
                        match d.union {
                            true => self.with_classes(st, |c| c.plain(&u)),
                            false => self.discard(st, n, &u),
                        }
                    })
                } else {
                    false
                }
            }
            _ => true,
        }
    }

    /// A type with a `drop` of its own, or a derived one, is `Discard` when
    /// that asks for nothing and gives nothing (`values.drop.discard`). It
    /// applies where each type that it is written to let go is `Discard` too
    /// (`Kernel.isDiscardByDrop`).
    fn discard_by_drop(
        &self,
        st: &mut Store,
        fuel: u32,
        params: &[TyParam],
        args: &[Ty],
        es: &[super::Ev],
        f: &str,
    ) -> bool {
        let Some(sig) = self.declared_sig(f) else {
            return false;
        };
        let types: Vec<(Name, Ty)> = (sig.type_params.iter())
            .map(|q| q.name)
            .zip(args.iter().cloned())
            .collect();
        // the evidence the type holds, and for a bound that only `drop` has,
        // the built-in one, once the argument is seen to be `Discard`
        let own = evidence_for(params, es);
        let mut evs = vec![];
        for (q, (_, t)) in sig.type_params.iter().zip(&types) {
            let held = lookup(&own, q.name.as_str()).map_or(&[][..], |es| es);
            evs.extend(held.iter().cloned());
            let declared = (params.iter().find(|p| p.name == q.name)).map_or(0, |p| p.bounds.len());
            if q.bounds.len() != declared && !self.discard(st, fuel, t) {
                return false;
            }
            evs.extend((held.len()..q.bounds.len()).map(|_| discard_ev(t.clone())));
        }
        (sig.params.iter().skip(1)).all(|q| {
            let t = self.part_ty(st, &sig.type_params, &types, &evs, &q.1.1);
            self.partless(st, fuel, &t)
        }) && match &sig.ret {
            super::FnResult::Owned { ty } => {
                let t = self.part_ty(st, &sig.type_params, &types, &evs, ty);
                self.partless(st, fuel, &t)
            }
            super::FnResult::Places { .. } => false,
        }
    }

    /// The signature of the function `f` in the program.
    fn declared_sig(&self, f: &str) -> Option<&super::FnSig> {
        match self.functions {
            Some(functions) => functions.ordinary_by_name(f).map(|r| r.sig),
            None => self.program.fns.iter().find(|r| r.0 == f).map(|r| &r.1),
        }
    }

    /// The `drop` `f` of a type with the parameters `params` holds of it at
    /// `args`: each type that only the `drop` bounds may end by one
    /// (`Kernel.dropApplies`).
    fn drop_applies(&self, st: &mut Store, params: &[TyParam], args: &[Ty], f: &str) -> bool {
        self.declared_sig(f).is_some_and(|sig| {
            sig.type_params.iter().zip(args).all(|(q, t)| {
                let declared =
                    (params.iter().find(|p| p.name == q.name)).map_or(0, |p| p.bounds.len());
                q.bounds.len() == declared || self.ends_by_drop(st, t)
            })
        })
    }

    /// A value of `t` may end by a `drop` that gives nothing: `t` meets the
    /// bound `Drop<Gives = ()>` (`Kernel.endsByDrop`).
    fn ends_by_drop(&self, st: &mut Store, t: &Ty) -> bool {
        let t = self.norm_ty(st, t);
        if self.discard(st, 64, &t) {
            return true;
        }
        match &t {
            Ty::Param { .. } | Ty::Assoc { .. } => {
                let traits = &self.program.traits;
                let Some(d) = traits.iter().find(|d| is_drop_trait(self.program, &d.name)) else {
                    return false;
                };
                let gives = Ty::Assoc {
                    r#trait: d.name.as_str().into(),
                    name: "Gives".into(),
                    args: vec![t.clone()].into(),
                    indices: List::new(),
                    evidence: Default::default(),
                };
                self.implements(st, &t, &d.name, &[]) && self.partless(st, 64, &gives)
            }
            Ty::Tuple { elems, .. } => elems.iter().all(|t| self.ends_by_drop(st, t)),
            Ty::Array { elem, .. } => self.ends_by_drop(st, elem),
            Ty::Named {
                name,
                args,
                evidence,
                ..
            } => {
                let (params, drop) = if let Some(d) = declared(&self.program.structs, name) {
                    (&d.type_params, &d.drop)
                } else if let Some(d) = declared(&self.program.enums, name) {
                    (&d.type_params, &d.drop)
                } else {
                    return false;
                };
                let Some(f) = drop else {
                    return false;
                };
                let Some(super::FnResult::Owned { ty }) = self.declared_sig(f).map(|s| &s.ret)
                else {
                    return false;
                };
                if !self.drop_applies(st, params, args, f) {
                    return false;
                }
                let sig = self.declared_sig(f).expect("found above");
                let types: Vec<(Name, Ty)> = (sig.type_params.iter())
                    .map(|q| q.name)
                    .zip(args.iter().cloned())
                    .collect();
                let own = evidence_for(params, &evidence.0);
                let mut evs = vec![];
                for (q, (_, t)) in sig.type_params.iter().zip(&types) {
                    let held = lookup(&own, q.name.as_str()).map_or(&[][..], |es| es);
                    evs.extend(held.iter().cloned());
                    evs.extend((held.len()..q.bounds.len()).map(|_| discard_ev(t.clone())));
                }
                let gives = self.part_ty(st, &sig.type_params, &types, &evs, ty);
                self.partless(st, 64, &gives)
            }
            _ => false,
        }
    }

    /// A tuple of permissions with none in it, nested or merged: what a type
    /// that is `Discard` asks for (`Kernel.isPartless`).
    fn partless(&self, st: &mut Store, fuel: u32, t: &Ty) -> bool {
        match self.norm_ty(st, t) {
            Ty::Tuple { elems, .. } => elems.iter().all(|t| self.partless(st, fuel, t)),
            Ty::Named { name, args, .. } => {
                declared(&self.program.structs, &name).is_some_and(|d| d.merged)
                    && args.iter().all(|t| self.partless(st, fuel, t))
            }
            Ty::Assoc { r#trait, args, .. } => {
                is_drop_trait(self.program, &r#trait)
                    && args.first().is_some_and(|t| self.discard(st, fuel, t))
            }
            _ => false,
        }
    }

    /// The type has a `drop` in the program: its own, or a derived one
    /// (`Kernel.declaredDrop`).
    fn has_declared_drop(&self, st: &mut Store, t: &Ty) -> bool {
        let Ty::Named { name, .. } = self.norm_ty(st, t) else {
            return false;
        };
        declared(&self.program.structs, &name).is_some_and(|d| d.drop.is_some())
            || declared(&self.program.enums, &name).is_some_and(|d| d.drop.is_some())
    }

    /// The evidence `e` proves that `t` meets the bound `b`
    /// (`Kernel.checkEvidence`, `core.check.evidence`): an implementation
    /// by name whose head, with its parameters at the evidence's types and
    /// its indices at its terms, is `t` and the bound's arguments, whose
    /// trait indices are the bound's and whose index constraints hold
    /// there, each of whose requirements its evidence proves, and which
    /// defines each associated type the bound fixes as fixed; or a bound in
    /// scope, followed along its path, that is `b`. Nothing is matched or
    /// selected: every check is a substitution and an equality. The
    /// receiver of implementation evidence is not a type parameter or an
    /// associated type of one: a bound is the evidence there, so a
    /// requirement has one dictionary. `Typed` holds of a concrete type by
    /// the type's structure, its parameters by the bounds in scope
    /// (`logic.typeid`).
    pub fn check_evidence(&self, st: &mut Store, e: &super::Ev, t: &Ty, b: &Bound) -> bool {
        let t = self.norm_ty(st, t);
        let args: Vec<Ty> = b.args.iter().map(|a| self.norm_ty(st, a)).collect();
        match e {
            super::Ev::Impl {
                name,
                types,
                indices: idx,
                reqs,
            } => {
                let abstract_ = t.is_abstract();
                if name == DISCARD_IMPL {
                    // a type with a `drop` in the program has that one alone
                    // (`values.drop.discard`)
                    return is_drop_trait(self.program, &b.r#trait)
                        && b.args.is_empty()
                        && b.indices.is_empty()
                        && idx.is_empty()
                        && reqs.is_empty()
                        && matches!(&types[..], [u] if self.norm_ty(st, u) == t)
                        && self.discard(st, 64, &t)
                        && !self.has_declared_drop(st, &t)
                        && b.bindings.iter().all(|(_, u)| {
                            matches!(self.norm_ty(st, u), Ty::Tuple { elems, .. } if elems.is_empty())
                        });
                }
                if name == super::typeid::STRUCTURE {
                    return !abstract_
                        && b.r#trait == super::typeid::TYPED
                        && b.args.is_empty()
                        && b.indices.is_empty()
                        && b.bindings.is_empty()
                        && idx.is_empty()
                        && reqs.is_empty()
                        && matches!(&types[..], [u] if self.norm_ty(st, u) == t)
                        && super::typeid::typed_by(&|_| true, &t)
                        && super::typeid::params_of(&t).into_iter().all(|name| {
                            let a = Ty::Param { name };
                            self.implements(st, &a, super::typeid::TYPED, &[])
                        });
                }
                let Some(m) = self.impl_named(st, name) else {
                    return false;
                };
                if (abstract_ && !matches!(m.ty, Ty::Param { .. }))
                    || m.r#trait != b.r#trait
                    || !super::kinds_match(&m.type_params, types)
                    || idx.len() != m.indices.len()
                {
                    return false;
                }
                let (sigma, iota) = self.instance(st, &m, types, idx);
                // a projection of one of the implementation's parameters is
                // read by the evidence for that parameter's bound
                let evs = evidence_for(&m.type_params, reqs);
                let inst = |st: &mut Store, u: &Ty| {
                    let u = self.ty_at(st, &m.type_params, &sigma, &iota, &evs, u);
                    self.norm_ty(st, &u)
                };
                let head = inst(st, &m.ty);
                if head != t || m.args.len() != args.len() {
                    return false;
                }
                for (a, want) in m.args.iter().zip(&args) {
                    if inst(st, a) != *want {
                        return false;
                    }
                }
                let trait_indices: Vec<Tm> =
                    m.trait_indices.iter().map(|x| x.subst(st, &iota)).collect();
                if trait_indices != b.indices {
                    return false;
                }
                // the index constraints: every index position of the head is
                // the term its index takes
                let ts: Vec<Ty> = std::iter::once(t.clone())
                    .chain(args.iter().cloned())
                    .collect();
                if impl_indices(st, &m, &ts, Some(&b.indices), &iota).is_none() {
                    return false;
                }
                let req_bounds = self.bounds_at(st, &m.type_params, &sigma, &iota, &evs);
                if reqs.len() != req_bounds.len() {
                    return false;
                }
                for ((u, j), r) in req_bounds.iter().zip(reqs) {
                    if !self.check_evidence(st, r, u, j) {
                        return false;
                    }
                }
                b.bindings
                    .iter()
                    .all(|(n, u)| match lookup(&m.assoc_tys, n.as_str()) {
                        Some(given) => {
                            let given = inst(st, given);
                            given == self.norm_ty(st, u)
                        }
                        None => false,
                    })
            }
            super::Ev::Bound { recv, k, via } => {
                if self.norm_ty(st, recv) != t {
                    return false;
                }
                let Some(c) = self.bound_along(st, recv, *k, via) else {
                    return false;
                };
                if c.r#trait != b.r#trait || c.indices != b.indices || c.args.len() != args.len() {
                    return false;
                }
                for (a, want) in c.args.iter().zip(&args) {
                    if self.norm_ty(st, a) != *want {
                        return false;
                    }
                }
                b.bindings.iter().all(|(n, u)| {
                    let at = Ty::Assoc {
                        r#trait: b.r#trait,
                        name: (*n),
                        args: std::iter::once(t.clone())
                            .chain(b.args.iter().cloned())
                            .collect(),
                        indices: List::new(),
                        evidence: Default::default(),
                    };
                    self.norm_ty(st, &at) == self.norm_ty(st, u)
                })
            }
        }
    }

    /// A type with each associated type of a concrete receiver replaced by
    /// the type its implementation gives, and of a type parameter by the
    /// type a bound in scope fixes it to (`Kernel.normTy`).
    pub fn norm_ty(&self, st: &mut Store, t: &Ty) -> Ty {
        self.norm_in(st, t, &[])
    }

    /// [`Impls::norm_ty`], with the projections of type parameters being
    /// replaced now in `seen`: a binding that leads back to one of them
    /// leaves it as written, so normalizing ends (`Kernel.normTyIn`).
    fn norm_in(&self, st: &mut Store, t: &Ty, seen: &[Ty]) -> Ty {
        // What is being replaced matters to type parameters alone.
        let closed = t.is_closed();
        let known = match (t, self.known) {
            (Ty::Assoc { .. }, Some(known)) if closed || seen.is_empty() => known.about(closed),
            _ => return self.find_norm(st, t, seen),
        };
        let hash = crate::intern::hash_of(t);
        if let Some(u) = (known.borrow_mut().within(st).norms).get(hash, |u| exactly(|| u == t)) {
            return u.clone();
        }
        let u = self.find_norm(st, t, seen);
        (known.borrow_mut().within(st).norms).put(hash, t.clone(), u.clone());
        u
    }

    fn find_norm(&self, st: &mut Store, t: &Ty, seen: &[Ty]) -> Ty {
        let all = |st: &mut Store, ts: &[Ty]| {
            ts.iter()
                .map(|t| self.norm_in(st, t, seen))
                .collect::<Vec<_>>()
        };
        match t {
            Ty::Ptr { target } => Ty::Ptr {
                target: Box::new(self.norm_in(st, target, seen)),
            },
            Ty::Static { target } => Ty::Static {
                target: Box::new(self.norm_in(st, target, seen)),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: Box::new(self.norm_in(st, elem, seen)),
                len: len.clone(),
            },
            Ty::Slice { elem } => Ty::Slice {
                elem: Box::new(self.norm_in(st, elem, seen)),
            },
            Ty::Tuple { elems, proofs } => Ty::Tuple {
                elems: all(st, elems).into(),
                proofs: proofs.clone(),
            },
            Ty::Named {
                name,
                args,
                indices,
                evidence,
            } => Ty::Named {
                name: *name,
                args: all(st, args).into(),
                indices: indices.clone(),
                evidence: evidence.clone(),
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(st, params).into(),
                ret: Box::new(self.norm_in(st, ret, seen)),
            },
            Ty::ExternFn { modes, params, ret } => Ty::ExternFn {
                modes: modes.clone(),
                params: all(st, params).into(),
                ret: Box::new(self.norm_in(st, ret, seen)),
            },
            Ty::Any {
                binders,
                logicals,
                body,
            } => Ty::Any {
                binders: binders.clone(),
                logicals: logicals.clone(),
                body: Box::new(self.norm_in(st, body, seen)),
            },
            Ty::Logical { ty, form } => Ty::Logical {
                ty: ty.clone(),
                form: form::normal(self, st, form, seen),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
                evidence,
            } => {
                let ts = all(st, args);
                let kept = || Ty::Assoc {
                    r#trait: *r#trait,
                    name: *name,
                    args: ts.clone().into(),
                    indices: indices.clone(),
                    evidence: evidence.clone(),
                };
                match ts.split_first() {
                    None => kept(),
                    Some((recv @ Ty::Param { .. }, rest)) => {
                        let me = kept();
                        if seen.contains(&me) {
                            return me;
                        }
                        let seen: Vec<Ty> = seen.iter().cloned().chain([me.clone()]).collect();
                        if let Some(u) = self.fixed(st, recv, r#trait, rest, name, &seen) {
                            return self.norm_in(st, &u, &seen);
                        }
                        // a type parameter that is `Discard` has a built-in
                        // `Drop`
                        let [e @ super::Ev::Impl { .. }] = evidence.0.as_slice() else {
                            return me;
                        };
                        match self.ev_assoc(st, e, recv, r#trait, rest, name, indices) {
                            Some(u) => self.norm_in(st, &u, &seen),
                            None => me,
                        }
                    }
                    Some((recv, rest)) => match evidence.0.as_slice() {
                        // by its evidence (`core.check.evidence`): the
                        // implementation's definition, once the evidence
                        // proves the receiver meets the trait
                        [e @ super::Ev::Impl { .. }] => {
                            match self.ev_assoc(st, e, recv, r#trait, rest, name, indices) {
                                Some(u) => self.norm_in(st, &u, seen),
                                None => kept(),
                            }
                        }
                        // a bound's stays abstract, and so does one without
                        // evidence: no implementation is looked for
                        _ => kept(),
                    },
                }
            }
            _ => t.clone(),
        }
    }

    /// The type a bound in scope on the type parameter `recv` fixes its
    /// associated type `I<args>::name` to, through the supertraits the
    /// bound brings (`Kernel.fixedBy`).
    fn fixed(
        &self,
        st: &mut Store,
        recv: &Ty,
        i: &str,
        args: &[Ty],
        name: &str,
        seen: &[Ty],
    ) -> Option<Ty> {
        let Ty::Param { name: a } = recv else {
            return None;
        };
        let closure: Vec<Bound> = self
            .scope
            .iter()
            .filter(|q| &q.name == a)
            .flat_map(|q| q.bounds.iter())
            .flat_map(|b| self.closure_at(st, recv, b))
            .collect();
        closure.into_iter().find_map(|c| {
            let same = c.r#trait == i
                && c.args.len() == args.len()
                && c.args
                    .iter()
                    .zip(args)
                    .all(|(x, y)| &self.norm_in(st, x, seen) == y);
            if same {
                lookup(&c.bindings, name).cloned()
            } else {
                None
            }
        })
    }
}

impl form::Types for Impls<'_, '_> {
    fn normal(&self, st: &mut Store, t: &Ty, seen: &[Ty]) -> Ty {
        self.norm_in(st, t, seen)
    }

    fn own_form(&self, st: &mut Store, t: &Ty) -> Option<Form> {
        let Ty::Named {
            name,
            args,
            evidence,
            ..
        } = t
        else {
            return None;
        };
        let d = declared(&self.program.structs, name)?;
        let form = &d.own.as_ref()?.form;
        if *form == Form::Plain {
            return Some(Form::Plain);
        }
        let k = self.shapes();
        let types: Vec<(Name, Ty)> = (d.type_params.iter().map(|a| a.name))
            .zip(args.iter().cloned())
            .collect();
        let evs = evidence_for(&d.type_params, &evidence.0);
        let params = &d.type_params;
        let of = Ty::Logical {
            ty: LogicalTy::None,
            form: form.clone(),
        };
        let asked = Asked::by(|note| {
            of.any_term_var(st, note);
        });
        let terms = k.type_terms(st, Walk::TOP, &types, params, true, &evs, &asked);
        match k.decl_ty_at(st, params, &types, &evs, &terms, &of) {
            Ty::Logical { form, .. } => Some(form),
            _ => None,
        }
    }
}

/// Admission during elaboration, for the search. Search receives only the
/// current kernel view. The checker may start from the logic it leaves
/// ([`Admission::logic`]), after establishing for itself that the program
/// declares the same, or build its own.
pub struct Admission<'p>(Kernel<'p>);

impl<'p> Admission<'p> {
    /// Elaboration's search environment. Only the exact logical
    /// declarations of its base can be taken as already checked.
    pub fn new_after(st: &mut Store, program: &'p Program, base: &Program) -> Self {
        Self::new_waiting(st, program, base.into(), &BTreeSet::new())
    }

    /// [`Self::new_after`], where the inductive types `waiting` names are
    /// admitted later ([`Self::admit_inductive`]).
    pub fn new_waiting(
        st: &mut Store,
        program: &'p Program,
        base: Base<'_>,
        waiting: &BTreeSet<String>,
    ) -> Self {
        let declares = |base: &Program| {
            program.definitions.starts_with(&base.definitions)
                && program.inductives.starts_with(&base.inductives)
                && program.reserved.starts_with(&base.reserved)
        };
        let env = match base.kernel {
            Some(l) if l.made_in(st) && declares(&l.prefix) => l.extended(st, program, waiting),
            _ if declares(base.program) => {
                admit_except(st, program, base.program.definitions.len(), waiting)
            }
            _ => admit_except(st, program, 0, waiting),
        };
        Self(Kernel::from_admission(
            program,
            env,
            Functions::new(program),
        ))
    }

    /// Admit an inductive type that waited, once the definitions it names
    /// are admitted (`core.syntax.decls`).
    pub fn admit_inductive(&mut self, st: &mut Store, i: Inductive) -> Result<(), Unadmitted> {
        self.admit_group(st, vec![i])
    }

    /// The same for types that are declared together (RFC 0127).
    pub fn admit_group(&mut self, st: &mut Store, types: Vec<Inductive>) -> Result<(), Unadmitted> {
        self.0.kept.take();
        self.0
            .with_env(st, |env| env.admit_group(types))
            .map_err(Unadmitted::inductive)
    }

    /// Admit one more definition after the program's own: elaboration
    /// admits a logic fn's definition once its proofs are found, for the
    /// search of those after it. One not admitted leaves the environment
    /// as it was.
    pub fn admit_definition(&mut self, st: &mut Store, d: Definition) -> Result<(), String> {
        self.admit_definition_located(st, d).map_err(|e| e.why)
    }

    /// The same admission with source diagnostic evidence retained.
    pub fn admit_definition_located(
        &mut self,
        st: &mut Store,
        d: Definition,
    ) -> Result<(), Unadmitted> {
        self.0.kept.take();
        match &mut *self.0.env.borrow_mut() {
            Ok(env) => env.with_store(st, |env| admit_definition(env, &d)),
            Err(e) => Err(Unadmitted::definition(&d.name, e.why.clone(), None)),
        }
    }

    pub fn view(&self) -> &Kernel<'p> {
        &self.0
    }
    /// This admission, for workers to each make their own copy of. What a
    /// copy admits reaches this one through [`Self::certified`].
    pub fn shared(&self) -> Shared<'_, 'p> {
        self.0.shared()
    }

    /// Run `f`, then take back all it did here. A proof search asks which
    /// lemmas are known, so what it finds must not depend on the jobs a
    /// worker had before: a job searches first, and what it then admits to
    /// have it checked is gone before the next.
    pub fn trial<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        if let Ok(env) = &mut *self.0.env.borrow_mut() {
            env.start_trial();
        }
        let made = f(self);
        if let Ok(env) = &mut *self.0.env.borrow_mut() {
            env.end_trial();
        }
        *self.0.tele.borrow_mut() = Telescope::default();
        self.0.kept.take();
        made
    }

    /// Evidence, for [`Self::admit_certified`] of another copy, that the
    /// kernel checked the definition `name` here.
    pub fn certified(&self, name: &str) -> Option<Certified> {
        self.0.env.borrow().as_ref().ok()?.certified(name)
    }

    /// Admit a definition another copy of this admission checked, without
    /// checking it again. It is refused unless every definition it names
    /// is the same here.
    pub fn admit_certified(
        &mut self,
        st: &mut Store,
        definition: &Certified,
    ) -> Result<(), Unadmitted> {
        self.0.kept.take();
        match &mut *self.0.env.borrow_mut() {
            Ok(env) => env.with_store(st, |env| {
                env.admit_certified(definition)
                    .map_err(|why| Unadmitted::definition(definition.name(), why, None))?;
                env.admit_following().map_err(Unadmitted::inductive)
            }),
            Err(e) => Err(Unadmitted::definition(
                definition.name(),
                e.why.clone(),
                None,
            )),
        }
    }

    /// The logic as admitted so far. Only the kernel can add to it.
    pub fn logic(&self) -> CheckedLogicEnv {
        self.0.fork_logic()
    }
    pub fn finish(self) -> Kernel<'p> {
        self.0
    }
}

impl<'p> Kernel<'p> {
    /// The program's kernel, its definitions admitted in `st`, the store
    /// its terms are in.
    pub fn new(st: &mut Store, program: &'p Program) -> Kernel<'p> {
        Self::from_admission(program, admit(st, program), Functions::new(program))
    }

    /// The program's kernel with nothing admitted, for what a type is in the
    /// logic. No judgement and no function decides that, so it does not index
    /// the functions: it is made for each type, and an index takes time in
    /// proportion to the program.
    pub(super) fn of_types(program: &'p Program) -> Kernel<'p> {
        let none = Unadmitted {
            decl: String::new(),
            why: "the logic is not admitted here".into(),
            binding: None,
        };
        let functions = Functions::retained(program, Default::default());
        Self::from_admission(program, Err(none), functions)
    }

    /// The caller verified the library prefix before deriving any types.
    /// A live session may also supply a successful admission after matching
    /// the store lineage, inductives, reserved names and the exact ordered prefix of definitions.
    pub(super) fn new_over(
        st: &mut Store,
        program: &'p Program,
        library: Option<&LibraryKernel>,
        retained: Option<(&CheckedLogicEnv, usize)>,
        functions: Functions<'p>,
    ) -> (Kernel<'p>, AdmissionReuse) {
        let mut reused = AdmissionReuse {
            count: library.map_or(0, |l| l.prefix.definitions.len()),
            ..Default::default()
        };
        let env = match (retained, library) {
            (Some((logic, count)), _) => logic
                .revise(st, count, program.definitions.iter_after(count))
                .map(|(env, result)| {
                    reused = result;
                    env
                })
                .map_err(|e| match e.definition {
                    Some(name) => Unadmitted::definition(name, e.why, e.binding),
                    None => Unadmitted::inductive(e.why),
                }),
            (None, Some(l)) => l.extended(st, program, &BTreeSet::new()),
            (None, None) => admit(st, program),
        };
        (Self::from_admission(program, env, functions), reused)
    }

    fn from_admission(
        program: &'p Program,
        env: Result<CheckedLogicEnv, Unadmitted>,
        functions: Functions<'p>,
    ) -> Kernel<'p> {
        Kernel {
            program,
            functions: std::sync::Arc::new(functions),
            env: Rc::new(RefCell::new(env)),
            reads: None,
            held: Rc::default(),
            recursive: Rc::default(),
            own_inside: Rc::default(),
            reached: Rc::default(),
            relations: Rc::default(),
            open: Rc::default(),
            tele: Rc::default(),
            current: Rc::default(),
            constants: Rc::default(),
            found: RefCell::default(),
            kept: RefCell::default(),
            types: Known::default(),
            context: RefCell::default(),
            definition_levels: 0,
            scope: vec![],
        }
    }

    pub(super) fn held_params(&self) -> &super::founded::Held {
        self.held
            .get_or_init(|| super::founded::held_params(self.program))
    }

    /// Whether the declaration of the struct or enum `name` mentions itself
    /// (`founded::mentions_itself`).
    fn is_recursive(&self, name: &str) -> bool {
        if let Some(r) = self.recursive.borrow().get(name) {
            return *r;
        }
        let r = super::founded::mentions_itself(self.program, name);
        self.recursive.borrow_mut().insert(name.to_string(), r);
        r
    }

    /// The logical variables a type parameter of that name with those
    /// bounds brings into `L` (`core.check.trait`): what `open` adds for
    /// each type it binds (`core.any.kernel`). They are read in the scope of
    /// the body that opens it: a bound may name the function's type
    /// parameters and the types opened with it.
    pub fn type_var_context(
        &self,
        st: &mut Store,
        v: &str,
        bounds: Vec<Bound>,
    ) -> Vec<(String, LogicalTy)> {
        let opened = TyParam {
            any_level: false,
            name: Name::new(v),
            r#const: false,
            bounds,
            maybe_linear: false,
            maybe_local: false,
            copy: false,
            byte_extent: false,
            phantom: false,
            maybe_foreign: false,
        };
        // in its own place: the scope's order numbers its level variables
        let mut scope = self.scope.to_vec();
        match scope.iter_mut().find(|p| p.name == opened.name) {
            Some(p) => *p = opened.clone(),
            None => scope.push(opened.clone()),
        }
        self.scoped(scope)
            .find_scope_context(st, std::slice::from_ref(&opened))
            .0
    }

    /// Whether the static `name` is a `static mut`, whose storage the program
    /// writes.
    pub(super) fn is_static_mut(&self, name: &str) -> bool {
        let at = self.program.static_position(name);
        at.is_some_and(|i| self.program.statics[i].mutable)
    }

    /// Keep the admitted declarations, with a fresh telescope. No
    /// function or initializer index is carried across programs.
    pub(super) fn fork_logic(&self) -> CheckedLogicEnv {
        let mut env = self.env.borrow_mut();
        let env = env.as_mut().expect("admission checked before dispatch");
        env.share();
        env.fork()
    }

    /// Names what the judgements asked next are for, where they are kept
    /// ([`CheckedLogicEnv::record`]).
    pub(super) fn checking(&self, name: &str) {
        if let Ok(env) = &*self.env.borrow() {
            env.recording(name);
        }
    }

    /// This kernel, for the workers of a pass to each make their own copy
    /// of. Call it only after the global checks. Nothing can be admitted
    /// while it is held.
    pub fn shared(&self) -> Shared<'_, 'p> {
        if let Ok(env) = &mut *self.env.borrow_mut() {
            env.share();
        }
        Shared {
            program: self.program,
            functions: self.functions.clone(),
            relations: self.relations.get().cloned(),
            logic: Ref::map(self.env.borrow(), |env| {
                env.as_ref().expect("admission checked before dispatch")
            }),
        }
    }

    /// The formula of the structural certificate, independent of the
    /// route, caller and type arguments. Record the transparent bodies
    /// even on a hit, since a worker reports dependencies per item.
    pub(super) fn has_parts_contract(&self) -> bool {
        let Some(contract) = super::protection::contract::at(self.usize()) else {
            return false;
        };
        let valid = *self
            .types
            .parts_contract
            .get_or_init(|| contract.installed(self.program));
        if valid && let Some(reads) = &self.reads {
            let mut bodies = reads.bodies.borrow_mut();
            for name in contract.bodies() {
                if !bodies.contains(name) {
                    bodies.insert(name.to_owned());
                }
            }
        }
        valid
    }

    /// Evaluate a closed Foundation function returning a chain of
    /// unary constructors. This memoizes computation, never a judgement.
    /// Nominally distinct types often present exactly the same question.
    /// Replay the suggestion separately in each caller's scope and store.
    pub(super) fn suggestion(
        &self,
        st: &mut Store,
        mut call: Tm,
        limit: usize,
    ) -> Option<Rc<[String]>> {
        // The quotation language consists of constants without levels,
        // natural literals and applications. Keep the full tree, including
        // argument boundaries, so even identical store IDs cannot alias.
        fn quote(st: &Store, t: Tm, out: &mut String) -> Option<()> {
            use super::terms::{Terms, View};
            match st.tm_view(t) {
                View::Const { name, levels } if st.items(levels).is_empty() => {
                    out.push('c');
                    out.push_str(st.name(name));
                    out.push(' ');
                }
                View::Nat { n } => {
                    out.push('n');
                    out.push_str(&st.digits(n));
                    out.push(' ');
                }
                View::App { f, args } => {
                    out.push('(');
                    quote(st, f, out)?;
                    for a in st.args_items(args) {
                        quote(st, a, out)?;
                    }
                    out.push(')');
                }
                _ => return None,
            }
            Some(())
        }
        let mut key = String::new();
        quote(st, call, &mut key)?;
        if let Some(result) = self.types.suggestions.borrow().get(&key) {
            return (result.len() <= limit).then(|| Rc::clone(result));
        }
        let mut answer = vec![];
        for _ in 0..limit {
            let normal = self.whnf(st, &[], &call)?;
            let (head, args) = mk::spine(st, normal);
            answer.push(mk::as_const(st, head)?.to_owned());
            match args.as_slice() {
                [] => {
                    let result: Rc<[String]> = answer.into();
                    self.types
                        .suggestions
                        .borrow_mut()
                        .insert(key, Rc::clone(&result));
                    return Some(result);
                }
                [next] => call = *next,
                _ => return None,
            }
        }
        None
    }

    /// Keep proposals within a worker and its immutable program. Use
    /// the narrower store and type scope for keys that can mention
    /// logical terms or type parameters. Never retain a proof.
    pub(super) fn route_proposal(
        &self,
        st: &Store,
        key: (Option<&str>, bool, &Ty, &Ty),
        insert: Option<&super::coerce::Step>,
    ) -> Option<super::coerce::Step> {
        let (module, each, a, b) = key;
        let hash = crate::intern::hash_of(&key);
        let mut routes = if super::coerce::store_free(a) && super::coerce::store_free(b) {
            self.types.worker_routes.borrow_mut()
        } else {
            let cache = self.types.about(a.is_closed() && b.is_closed());
            std::cell::RefMut::map(cache.borrow_mut(), |c| &mut c.within(st).routes)
        };
        if let Some(step) = insert {
            let key = (module.map(str::to_owned), each, a.clone(), b.clone());
            routes.put(hash, key, step.clone());
            None
        } else {
            routes
                .get(hash, |(m, e, x, y)| {
                    m.as_deref() == module && *e == each && x == a && y == b
                })
                .cloned()
        }
    }

    /// Search under the universe telescope of a pending logical definition.
    /// Its term parameters are supplied separately by the elaborator.
    pub fn under_definition(&self, levels: u32) -> Kernel<'p> {
        let mut view = self.scoped(vec![]);
        view.definition_levels = levels;
        view
    }

    /// This kernel under the type parameters `scope`: the same admitted
    /// environment, not admitted again.
    pub fn scoped(&self, scope: Vec<TyParam>) -> Kernel<'p> {
        Kernel {
            program: self.program,
            functions: self.functions.clone(),
            env: Rc::clone(&self.env),
            reads: self.reads.clone(),
            held: Rc::clone(&self.held),
            recursive: Rc::clone(&self.recursive),
            own_inside: Rc::clone(&self.own_inside),
            reached: Rc::clone(&self.reached),
            relations: Rc::clone(&self.relations),
            open: Rc::clone(&self.open),
            tele: Rc::clone(&self.tele),
            current: Rc::clone(&self.current),
            constants: Rc::clone(&self.constants),
            found: RefCell::default(),
            kept: RefCell::default(),
            types: self.types.rescoped(),
            context: RefCell::default(),
            definition_levels: 0,
            scope,
        }
    }

    /// Go on under the type parameters `scope`.
    pub fn rescope(&mut self, scope: Vec<TyParam>) {
        self.definition_levels = 0;
        self.scope = scope;
        self.types.scoped = RefCell::default();
        self.context.take();
    }

    /// While the result lives, judgements in `l` find what they share with the
    /// last ones by its marks ([`super::followed`]).
    pub(super) fn within(&self, l: &Logic) -> followed::Within<'_> {
        self.current.enter(l)
    }

    /// The marks of `l`, where judgements are [made in it](Self::within).
    pub fn marks(&self, l: &[(String, LogicalTy)]) -> Marks {
        self.current.marks(l)
    }

    /// `l` to keep, without a copy where judgements are [made in it](Self::within).
    pub fn keep_scope(&self, l: &[(String, LogicalTy)]) -> Logic {
        self.current.keep(l)
    }

    /// `search`, which fills one hole, with a table for what it finds. A
    /// search reaches the same goal along many ways, and what it finds
    /// depends on nothing but this kernel, the scope and the goal. Those are
    /// the same for one hole only: a definition admitted later may prove what
    /// had no proof before.
    pub fn keeping_found<T>(&self, search: impl FnOnce() -> T) -> T {
        self.asking_at_most(usize::MAX, search)
    }

    /// [`Self::keeping_found`] for a search that may ask for so many `goals`,
    /// and for no more than one it is part of has left.
    pub fn asking_at_most<T>(&self, goals: usize, search: impl FnOnce() -> T) -> T {
        let before = self.found.take();
        let whole = before.as_ref().map_or(usize::MAX, |found| found.left);
        let left = goals.min(whole);
        self.found.replace(Some(Found {
            proofs: Default::default(),
            left,
        }));
        let out = search();
        let asked = left - self.found.take().map_or(0, |found| found.left);
        self.found.replace(before.map(|found| Found {
            left: whole - asked,
            ..found
        }));
        out
    }

    /// Whether the search of this hole may ask for one more goal, which
    /// counts as asked for.
    pub fn may_ask(&self) -> bool {
        let mut found = self.found.borrow_mut();
        let Some(found) = found.as_mut() else {
            return true;
        };
        let left = found.left.checked_sub(1);
        found.left = left.unwrap_or(0);
        left.is_some()
    }

    /// `search` with what it kept the last time, or with a new `T`: that goes
    /// when a definition is admitted, and under other type parameters.
    pub fn keeping<T: Default + 'static, R>(&self, search: impl FnOnce(&mut T) -> R) -> R {
        let kept = self.kept.take();
        let same = kept.scope == self.scope;
        let by_search = kept.by_search.filter(|_| same);
        let mut mine: Box<T> = by_search
            .and_then(|kept| kept.downcast().ok())
            .unwrap_or_default();
        let out = search(&mut mine);
        self.kept.replace(Kept {
            scope: if same { kept.scope } else { self.scope.clone() },
            by_search: Some(mine),
        });
        out
    }

    /// What the search of this hole found for `goal` in the scope `l`, if it
    /// asked before.
    pub fn found(&self, l: &[(String, LogicalTy)], goal: Tm) -> Option<Option<Tm>> {
        let found = self.found.borrow();
        found.as_ref()?.proofs.get(l)?.get(&goal).copied()
    }

    /// Keep what the search of this hole found for `goal` in the scope `l`.
    pub fn keep_found(&self, l: &[(String, LogicalTy)], goal: Tm, proof: Option<Tm>) {
        let mut found = self.found.borrow_mut();
        let Some(found) = found.as_mut() else {
            return;
        };
        if let Some(goals) = found.proofs.get_mut(l) {
            goals.insert(goal, proof);
        } else {
            (found.proofs).insert(l.into(), [(goal, proof)].into_iter().collect());
        }
    }

    /// The proof that the variable `name` fits `usize`, and the range it is
    /// of, where `name` is a const parameter this kernel is under
    /// (`core.check.const`).
    pub fn const_param_fits(&self, st: &mut Store, name: &str) -> Option<(Tm, Tm)> {
        let q = self.scope.iter().find(|q| q.name == name && q.r#const)?;
        let range = c(st, &fits_name(self.usize(), false), &[]);
        Some((mk::var(st, &fits_var(&q.name)), range))
    }

    /// Why the program's logical declarations are not admitted, and the
    /// declaration that is not (`core.syntax.decls`).
    pub fn admission_error(&self) -> Option<Unadmitted> {
        self.env.borrow().as_ref().err().cloned()
    }

    /// The program's inductive type of this name.
    pub fn inductive(&self, name: &str) -> Option<&'p Inductive> {
        declared(&self.program.inductives, name)
    }

    /// The program's inductive type with the constructor of this name, and
    /// which of its constructors that is.
    pub fn constructor(&self, name: &str) -> Option<(&'p Inductive, usize)> {
        super::lookup::constructor(&self.program.inductives, name)
    }

    /// The body of the admitted definition `name`, for elaboration to run
    /// (`logic.strategy.run`). Reading it decides nothing.
    pub fn body_of(&self, st: &mut Store, name: &str) -> Option<crate::proof_kernel::Term> {
        let mut read = |name: &str| {
            if let Some(reads) = &self.reads {
                let mut bodies = reads.bodies.borrow_mut();
                if !bodies.contains(name) {
                    bodies.insert(name.to_string());
                }
            }
        };
        self.with_env(st, |env| {
            env.body_of(name, &mut read).ok_or_else(String::new)
        })
        .ok()
    }

    /// The kernel term of `t` in the context `l`, as a tree, for elaboration
    /// to run (`logic.strategy.run`): a variable is the index of its entry,
    /// counted from the last.
    pub fn lowered_in(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        t: Tm,
    ) -> Result<Term, String> {
        let names: Vec<String> = l.iter().map(|(x, _)| x.clone()).collect();
        let scope = Scope {
            types: self.program.types(),
            l,
            names: &names,
            vars: None,
        };
        let id = lower_id(st, &scope, &mut Memo::default(), t)?;
        Ok(stored::unfold(st, id).expect("lowering leaves kernel terms only"))
    }

    /// The implementation-resolution view of this kernel, which needs no
    /// logic environment ([`Impls`]).
    pub(super) fn impls(&self) -> Impls<'p, '_> {
        Impls {
            program: self.program,
            scope: &self.scope,
            known: Some(&self.types),
            functions: Some(&self.functions),
        }
    }

    /// `T` implements `I<args..>` ([`Impls::implements`]).
    pub fn implements(&self, st: &mut Store, t: &Ty, i: &str, args: &[Ty]) -> bool {
        self.impls().implements(st, t, i, args)
    }

    /// `T` meets the bound `b`.
    pub fn meets(&self, st: &mut Store, t: &Ty, b: &Bound) -> bool {
        self.impls().meets(st, t, b)
    }

    /// The traits a bound on `i` brings ([`Impls::bound_closure`]).
    pub fn bound_closure(&self, i: &str) -> Vec<Name> {
        self.impls().bound_closure(i)
    }

    /// [`Impls::norm_ty`].
    pub fn norm_ty(&self, st: &mut Store, t: &Ty) -> Ty {
        self.impls().norm_ty(st, t)
    }

    /// A signature with type parameters replaced by types, their logical
    /// variables by terms, and the variables `indices` names by its terms
    /// (`Kernel.substSig`). What is put in belongs to the place the
    /// signature is used at, and is never taken for a name the signature
    /// binds: a binder it mentions is renamed apart from it.
    pub fn subst_sig(
        &self,
        st: &mut Store,
        types: &[(Name, Ty)],
        params: &[TyParam],
        sig: &super::FnSig,
        indices: &[(String, Tm)],
        evs: &[(Name, Vec<super::Ev>)],
    ) -> super::FnSig {
        let captured = captured(st, sig, types, indices);
        let renamed;
        let (mut types, mut params, mut indices, mut evs) = (types, params, indices, evs);
        if !captured.is_empty() {
            let mut r = (
                types.to_vec(),
                params.to_vec(),
                indices.to_vec(),
                evs.to_vec(),
            );
            for (x, y) in &captured {
                if let Some(q) = sig.type_params.iter().find(|q| q.name == *x) {
                    // it meets its bounds by the renamed bounds
                    let recv = TyParam {
                        name: Name::new(y),
                        ..q.clone()
                    }
                    .arg();
                    let bounds = (0..q.bounds.len()).map(|k| super::Ev::Bound {
                        recv: recv.clone(),
                        k,
                        via: List::new(),
                    });
                    r.3.push((x.clone().into(), bounds.collect()));
                    r.0.push((x.clone().into(), recv));
                    r.1.push(q.clone());
                } else {
                    r.2.push((x.clone(), mk::var(st, y)));
                    r.2.push((final_name(x), mk::var(st, &final_name(y))));
                }
            }
            renamed = r;
            (types, params, indices, evs) = (&renamed.0, &renamed.1, &renamed.2, &renamed.3);
        }
        let asked = Asked::by(|note| note_vars(sig, st, note));
        let mut s = self.type_terms(st, Walk::TOP, types, params, true, evs, &asked);
        s.extend(indices.iter().cloned());
        // Instantiate the signature before inserting the caller's terms,
        // whose level variables refer to a different scope.
        let mut instantiated;
        let us = self.argument_levels(st, params, &s);
        let sig = if us.is_empty() {
            sig
        } else {
            instantiated = sig.clone();
            for ty in instantiated
                .generic
                .iter_mut()
                .chain(&mut instantiated.gives)
                .map(|(_, ty)| ty)
                .chain(instantiated.needs.iter_mut().map(|n| &mut n.ty))
            {
                if let super::LogicalTy::Ty { r#type } = ty {
                    *r#type = super::levels::instantiate(st, *r#type, &us).unwrap_or(*r#type);
                }
            }
            &instantiated
        };
        // substitution carries evidence (`core.check.evidence`)
        let ty = |st: &mut Store, t: &Ty| self.decl_ty_at(st, params, types, evs, &s, t);
        let mut out = self.map_sig(st, sig, &s, &ty);
        if !captured.is_empty() {
            rename_binders(&mut out, |x| lookup(&captured, x).cloned());
        }
        out
    }

    /// `sig` with the types `types` and the terms `s` in place of the names
    /// they are listed under, as they are: a name of `sig`'s in them is that
    /// binder. For what belongs to another place, [`Kernel::subst_sig`].
    pub fn replace_sig(
        &self,
        st: &mut Store,
        types: &[(Name, Ty)],
        s: &[(String, Tm)],
        sig: &super::FnSig,
    ) -> super::FnSig {
        self.map_sig(st, sig, s, &|st, t| t.subst(st, types, s))
    }

    /// `sig` with each of its types replaced by `ty`, then normalized, and
    /// the terms `s` in its terms.
    fn map_sig(
        &self,
        st: &mut Store,
        sig: &super::FnSig,
        s: &[(String, Tm)],
        ty: &dyn Fn(&mut Store, &Ty) -> Ty,
    ) -> super::FnSig {
        let ty = |st: &mut Store, t: &Ty| {
            let u = ty(st, t);
            self.norm_ty(st, &u)
        };
        let mut out = sig.clone();
        // Member type parameters are still binders. Their bounds, like
        // value parameter types, can mention the enclosing trait's Self,
        // type parameters and logical indices (Kernel.substSig).
        for param in &mut out.type_params {
            for bound in &mut param.bounds {
                for arg in &mut bound.args {
                    *arg = ty(st, arg);
                }
                for index in &mut bound.indices {
                    *index = index.subst(st, s);
                }
                for (_, value) in &mut bound.bindings {
                    *value = ty(st, value);
                }
            }
        }
        out.generic = sig
            .generic
            .iter()
            .map(|(x, a)| (x.clone(), a.subst(st, s)))
            .collect();
        out.params = sig
            .params
            .iter()
            .map(|(x, (m, t))| (x.clone(), (*m, ty(st, t))))
            .collect();
        for n in &mut out.needs {
            n.ty = n.ty.subst(st, s);
        }
        out.ret = match &sig.ret {
            super::FnResult::Owned { ty: t } => super::FnResult::Owned { ty: ty(st, t) },
            super::FnResult::Places { components } => super::FnResult::Places {
                components: components.iter().map(|(b, t)| (*b, ty(st, t))).collect(),
            },
        };
        out.gives = sig
            .gives
            .iter()
            .map(|(x, a)| (x.clone(), a.subst(st, s)))
            .collect();
        out
    }

    /// The signature of `I::m` for a full trait application, receiver
    /// first, at the trait's indices `idx`: the member's declaration with
    /// `Self`, the trait's parameters and its indices replaced, `Self`'s
    /// dictionary the one the evidence `this` gives. That the receiver
    /// implements `I` at those indices is `this`, which the call checks
    /// (`Kernel.memberSig`, `core.check.evidence`).
    pub fn member_sig(
        &self,
        st: &mut Store,
        i: &str,
        ts: &[Ty],
        m: &str,
        idx: &[Tm],
        evidence: &[super::Ev],
    ) -> Option<super::FnSig> {
        let t = declared(&self.program.traits, i)?;
        let ts: Vec<Ty> = ts.iter().map(|t| self.norm_ty(st, t)).collect();
        let (recv, args) = ts.split_first()?;
        if args.len() != t.params.len() || idx.len() != t.indices.len() {
            return None;
        }
        let sig = lookup(&t.members, m)?;
        let given = index_names(&t.indices, idx);
        // that the receiver implements the trait is the call's first piece
        // of evidence (`core.check.evidence`); every implementation names a
        // function for `m` or the trait a default (`core.check.trait`)
        let mut types = vec![(Name::new("Self"), recv.clone())];
        types.extend(t.params.iter().cloned().zip(args.iter().cloned()));
        let mut lead = lead(st, t);
        // The receiver borrows its contents for a view. Other default
        // methods of the same trait (e.g. a consuming conversion) stay sized.
        if sig.type_params.iter().any(|q| q.byte_extent) {
            lead[0].byte_extent = true;
        }
        let evs = evidence_for(&lead, evidence);
        Some(self.subst_sig(st, &types, &lead, sig, &given, &evs))
    }

    /// The declaration that [`Kernel::member_sig`] instantiates for a call of
    /// a trait member, and the instantiation of `Self`, the trait's
    /// parameters and its indices there.
    pub fn member_decl(
        &self,
        st: &mut Store,
        f: &Callee,
        evidence: &[super::Ev],
    ) -> Option<(super::FnSig, Inst)> {
        let Callee::Member {
            r#trait,
            args,
            m,
            indices,
        } = f
        else {
            return None;
        };
        let t = declared(&self.program.traits, r#trait)?;
        let sig = lookup(&t.members, m.as_str())?.clone().called();
        let names = std::iter::once(Name::new("Self")).chain(t.params.iter().cloned());
        let types = names
            .zip(args.iter().map(|a| self.norm_ty(st, a)))
            .collect();
        let params = lead(st, t);
        let inst = Inst {
            types,
            terms: index_names(&t.indices, indices),
            evidence: evidence_for(&params, evidence),
            params,
        };
        Some((sig, inst))
    }

    /// A trait member call's receiver and trait arguments meet the bounds
    /// of the member's enclosing parameters, by the first pieces of the
    /// call's evidence: `Self: I`, then what the member's default asks of
    /// them beyond the trait, which it records on its own parameters. A call
    /// dispatched to an override meets them too (`Kernel.memberBounds`).
    pub fn member_bounds(&self, st: &mut Store, f: &super::Target) -> bool {
        let super::Callee::Member {
            r#trait,
            args: ts,
            m,
            indices: idx,
        } = &f.callee
        else {
            return true;
        };
        let Some(t) = declared(&self.program.traits, r#trait) else {
            return false;
        };
        let Some(msig) = lookup(&t.members, m.as_str()) else {
            return false;
        };
        let own = super::member_evidence(&f.evidence, &msig.type_params);
        let es = &f.evidence[..f.evidence.len() - own.len()];
        let default = match lookup(&t.defaults, m.as_str()) {
            Some(g) => match self.sig(st, &super::Callee::Fn { g: (*g) }, &[]) {
                Some(fs) => Some(fs),
                None => return false,
            },
            None => None,
        };
        let trait_lead = lead(st, t);
        let n = trait_lead.len();
        if ts.len() != n || !(trait_lead.iter().zip(ts)).all(|(q, u)| self.has_classes(st, q, u)) {
            return false;
        }
        let refined = if t.param_decls.iter().any(|q| !q.bounds.is_empty()) {
            Some(default.unwrap_or_else(|| {
                let mut sig = msig.clone();
                sig.type_params.splice(..0, trait_lead);
                sig
            }))
        } else {
            default.filter(|fs| fs.type_params.get(..n) != Some(&trait_lead[..]))
        };
        let Some(fs) = refined else {
            // nothing but the receiver's `Self: I`
            let b = Bound {
                r#trait: *r#trait,
                args: ts[1..].to_vec().into(),
                indices: idx.clone(),
                bindings: List::new(),
            };
            return matches!(es, [e] if self.proves_bound(st, e, &ts[0], &b));
        };
        // the classes that the default asks beyond the trait's
        if !(fs.type_params.iter().zip(ts)).all(|(q, u)| self.has_classes(st, q, u)) {
            return false;
        }
        let types: Vec<(Name, Ty)> = fs
            .type_params
            .iter()
            .map(|q| q.name)
            .zip(ts.iter().chain(&f.types).cloned())
            .collect();
        let mut indices = index_names(&t.indices, idx);
        indices.extend(index_names(&msig.generic, &f.indices));
        let evs = evidence_for(&fs.type_params, &f.evidence);
        // the bounds at the call's arguments, as a member's own are
        let inst = self.subst_sig(st, &types, &fs.type_params, &fs, &indices, &evs);
        let reqs: Vec<(&Ty, &Bound)> = inst
            .type_params
            .iter()
            .zip(ts)
            .flat_map(|(q, u)| q.bounds.iter().map(move |b| (u, b)))
            .collect();
        es.len() == reqs.len()
            && reqs
                .iter()
                .zip(es)
                .all(|((u, b), e)| self.proves_bound(st, e, u, b))
    }

    /// The slot of the bound `a: i<args..>` in scope, its dictionary's
    /// name (`Kernel.boundKey`).
    fn bound_key(&self, st: &mut Store, a: &str, i: &str, args: &[Ty]) -> String {
        self.scope
            .iter()
            .find(|q| q.name == a)
            .and_then(|q| {
                self.impls()
                    .bound_slots(st, q)
                    .into_iter()
                    .find(|(_, b)| b.r#trait == i && b.args == args)
            })
            .map_or_else(|| i.to_owned(), |(key, _)| key.to_string())
    }

    /// The program being checked.
    pub fn program(&self) -> &'p Program {
        self.program
    }

    /// The relations of the program, found by `find` the first time.
    pub fn relations(
        &self,
        find: impl FnOnce(&'p Program) -> Relations,
    ) -> std::sync::Arc<Relations> {
        let found = || std::sync::Arc::new(find(self.program));
        self.relations.get_or_init(found).clone()
    }

    /// The dictionary of the supertrait `s` of the trait an implementation
    /// `i` gives: its evidence for the first supertrait on the way to `s`,
    /// at its arguments, followed the rest of the way
    /// (`core.check.evidence`).
    pub fn super_dict(&self, st: &mut Store, i: &super::Impl, s: &Bound) -> Option<Tm> {
        let me = Bound {
            r#trait: i.r#trait.clone().into(),
            args: i.args.clone().into(),
            indices: List::new(),
            bindings: List::new(),
        };
        let at = |c: &Bound| c.r#trait == s.r#trait && c.args == s.args;
        let (_, path) = self.impls().path_to(st, &i.ty, &[me], &mut |_, c| at(c))?;
        let (j, rest) = path.split_first()?;
        let mut e = i.supers.get(*j)?.clone();
        for &n in rest {
            e = self.impls().follow_ev(st, &e, n)?;
        }
        self.ev_dict(st, Walk::TOP, &e)
    }

    /// The dictionary evidence gives (`Kernel.evDict`,
    /// `core.check.evidence`): a bound's one dictionary variable for its
    /// trait at the end of the path, whatever the path; a type's key,
    /// computed from the type itself (`logic.typeid`); or the
    /// implementation's witness at the evidence's indices, with its
    /// parameters' logical variables replaced as [`Self::type_terms`] gives
    /// them, its bounds' dictionaries by its requirements' evidence. A
    /// witness can name any of a parameter's variables.
    fn ev_dict(&self, st: &mut Store, walk: Walk<'_>, e: &super::Ev) -> Option<Tm> {
        match e {
            super::Ev::Bound { recv, k, via } => {
                let Ty::Param { name } = recv else {
                    return None;
                };
                let b = self.impls().bound_along(st, recv, *k, via)?;
                let key = self.bound_key(st, name, &b.r#trait, &b.args);
                Some(mk::var(st, &dict_name(name, &key)))
            }
            super::Ev::Impl { name, types, .. } if name == super::typeid::STRUCTURE => {
                let [t] = &types[..] else {
                    return None;
                };
                let t = &self.norm_ty(st, t);
                let mut keys = vec![];
                for a in super::typeid::params_of(t) {
                    let slot = self.bound_key(st, &a, super::typeid::TYPED, &[]);
                    keys.push((a, slot));
                }
                let dict = |a: &str| {
                    let slot = keys
                        .iter()
                        .find(|(b, _)| b == a)
                        .map_or(super::typeid::TYPED, |(_, s)| s.as_str());
                    super::typeid::typed_key(&model_name(a), super::tree::var(&dict_name(a, slot)))
                };
                let k = super::typeid::type_id_of(&dict, t)?;
                let me = self.model_image_within(st, walk.at, t);
                let k = super::tree::id(st, &k);
                let ctor = mk::c(st, "Typed.interface.mk", &[]);
                Some(mk::apps(st, ctor, [me, k]))
            }
            super::Ev::Impl {
                name,
                types,
                indices,
                reqs,
            } => {
                let m = self.impls().impl_named(st, name)?;
                if types.is_empty() && indices.is_empty() {
                    return Some(m.witness);
                }
                let (sigma, iota) = impl_subst(&m, types, indices);
                let evs = evidence_for(&m.type_params, reqs);
                // A level can be used even when the witness never
                // mentions the corresponding type variable as a term.
                let names = self.scoped(m.type_params.clone()).level_vars(st);
                let asked = Asked::by(|note| {
                    m.witness.any_var(st, note);
                    for name in &names {
                        note(name);
                        note(&model_name(name));
                    }
                });
                let params = &m.type_params;
                let mut terms = self.type_terms(st, walk, &sigma, params, true, &evs, &asked);
                terms.extend(iota);
                let mut witness = m.witness;
                {
                    let mut us = vec![];
                    for name in names {
                        for x in [name.clone(), model_name(&name)] {
                            let ty = lookup(&terms, x.as_str())?;
                            us.push(self.sort_of(st, &[], ty)?);
                        }
                    }
                    witness = super::levels::instantiate(st, witness, &us)?;
                }
                Some(witness.subst(st, &terms))
            }
        }
    }

    /// A byte view borrows the contents, never the descriptor. Preserve
    /// all three queries when the actual type is itself a view parameter.
    fn extent_terms(&self, st: &mut Store, a: &str, t: &Ty) -> [(String, Tm); 3] {
        use super::tree as tr;
        let s = format!("{a}::value_size");
        let f = format!("{a}::fits_bytes");
        let align = format!("{a}::place_align");
        if let Ty::Param { name } = t
            && self.scope.iter().any(|q| q.byte_extent && q.name == *name)
        {
            return [
                (align, mk::var(st, &format!("{name}::place_align"))),
                (s, mk::var(st, &format!("{name}::value_size"))),
                (f, mk::var(st, &format!("{name}::fits_bytes"))),
            ];
        }
        let w = self.usize();
        let size = |st: &mut Store, u: &Ty| {
            let l = self.layout(st, u);
            tr::apps(
                tr::c("Layout.size", &[]),
                [tr::nat(super::layout::max_size(w)), tr::tree(st, l)],
            )
        };
        let n = tr::bound(0);
        let limit = tr::nat((1u128 << w) - 1);
        let nat = tr::c("Nat", &[]);
        let (measure, fits) = match t {
            Ty::Str => (
                tr::list_len(
                    tr::Elems::ordinary(tr::int_ty(8, false)),
                    tr::text_list(w, n.clone()),
                ),
                tr::nat_le(n, limit),
            ),
            Ty::Slice { elem } => {
                let e = self.image(st, elem);
                let e = self.elems(st, e);
                let range = slice_range(st, w, e);
                let value = mk::bound(st, 0);
                let xs = seq_list(st, e, range, value);
                let count = list_len(st, e, xs);
                let step = size(st, elem);
                let op = |name| tr::apps(tr::c(name, &[]), [n.clone(), step.clone()]);
                (
                    tr::apps(tr::c("Nat.mul", &[]), [tr::tree(st, count), step.clone()]),
                    tr::and_prop(
                        tr::nat_lt(tr::nat(0), step.clone()),
                        tr::and_prop(
                            tr::eq(nat.clone(), op("Nat.mod"), tr::nat(0)),
                            tr::nat_le(op("Nat.div"), limit),
                        ),
                    ),
                )
            }
            _ => {
                let bytes = size(st, t);
                (bytes.clone(), tr::eq(nat.clone(), n, bytes))
            }
        };
        let place = if t == &Ty::Str {
            tr::nat(1)
        } else {
            let l = self.layout(st, if let Ty::Slice { elem } = t { elem } else { t });
            tr::apps(
                tr::c("Layout.align", &[]),
                [tr::nat(super::layout::max_size(w)), tr::tree(st, l)],
            )
        };
        let snap = self.image(st, t);
        [
            (align, tr::id(st, &place)),
            (s, tr::id(st, &tr::lam(tr::tree(st, snap), measure))),
            (f, tr::id(st, &tr::lam(nat, fits))),
        ]
    }

    /// Arguments as terms for the logical variables of the parameters
    /// `params` (`Kernel.typeTermsWith`): a const parameter's
    /// ([`const_var_terms`]); snapshot types, and with `models` model types
    /// and model functions (`Kernel.typeModelTerms`), for each type
    /// parameter and each associated type of a bound it brings; and the
    /// bounds' dictionaries, by `evs`, the evidence of each parameter's
    /// bounds ([`Impls::slot_ev`]). Without `models` they are what a
    /// declaration's field and payload types need for their shapes
    /// (`Kernel.typeTerms`). Of all these, those `asked` for.
    #[allow(clippy::too_many_arguments)]
    fn type_terms(
        &self,
        st: &mut Store,
        walk: Walk<'_>,
        types: &[(Name, Ty)],
        params: &[TyParam],
        models: bool,
        evs: &[(Name, Vec<super::Ev>)],
        asked: &Asked,
    ) -> Vec<(String, Tm)> {
        type Read<'a> = (String, &'a dyn Fn(&mut Store, &Ty) -> Tm);
        let Walk { read, at } = walk;
        let image = |st: &mut Store, t: &Ty| self.image_within(st, at, t);
        let model = |st: &mut Store, t: &Ty| self.model_image_within(st, at, t);
        let model_fn = |st: &mut Store, t: &Ty| self.model_fn_within(st, read, at, t);
        let layout = |st: &mut Store, t: &Ty| self.layout(st, t);
        let exact = ExactAs::ALL.map(|x| move |st: &mut Store, t: &Ty| self.exact_as(st, x, t));
        // the variables of the type variable `v`, and what each is of its type
        let vars = |v: String, models: bool| -> Vec<Read> {
            let mut out: Vec<Read> = vec![];
            let l = layout_name(&v);
            if asked.has(&l) {
                out.push((l, &layout));
            }
            for (x, of) in ExactAs::ALL.iter().zip(&exact) {
                out.push((x.name(&v), of));
            }
            if models {
                out.push((model_name(&v), &model));
                out.push((model_fn_name(&v), &model_fn));
            }
            out.push((v, &image));
            out.retain(|(x, _)| asked.has(x));
            out
        };
        let mut out = vec![];
        for (a, t) in types.iter().filter(|(a, _)| asked.of(a)) {
            if let Ty::Const { arg } = t {
                let terms = const_var_terms(st, self.usize(), a, arg);
                out.extend(terms.into_iter().filter(|(x, _)| asked.has(x)));
                continue;
            }
            for (x, read) in vars(a.to_string(), models) {
                out.push((x, read(st, t)));
            }
            let storage = storage_name(a);
            if asked.has(&storage) {
                out.push((storage, self.storage_term(st, t)));
            }
            if params.iter().any(|q| q.byte_extent && q.name == *a)
                && EXTENT.iter().any(|x| asked.has(&format!("{a}::{x}")))
            {
                let terms = self.extent_terms(st, a, t);
                out.extend(terms.into_iter().filter(|(x, _)| asked.has(x)));
            }
            let Some(q) = params.iter().find(|q| &q.name == a) else {
                continue;
            };
            let es: &[super::Ev] = lookup(evs, a.as_str()).map(|v| v.as_slice()).unwrap_or(&[]);
            for (key, formal) in self.impls().bound_slots(st, q) {
                if !asked.of(&dict_name(a, &key)) {
                    continue;
                }
                let b = formal.subst(types);
                let tr = declared(&self.program.traits, &b.r#trait);
                // the dictionary of a brought bound is its evidence's; at a
                // type parameter with no evidence, the bound's one variable
                // for the trait in scope. No implementation is looked for
                // (`core.check.evidence`).
                let declared = self.impls().slot_ev(st, q, es, &formal);
                let dict = match (&declared, t) {
                    (Some(e), _) => self.ev_dict(st, walk, e),
                    (None, Ty::Param { name }) if self.implements(st, t, &b.r#trait, &b.args) => {
                        let key = self.bound_key(st, name, &b.r#trait, &b.args);
                        Some(mk::var(st, &dict_name(name, &key)))
                    }
                    _ => None,
                };
                let (Some(tr), Some(w)) = (tr, dict) else {
                    continue;
                };
                if asked.has(&dict_name(a, &key)) {
                    out.push((dict_name(a, &key), w));
                }
                for n in &tr.assocs {
                    // An associated model can occur in a proof field independently of the snapshot.
                    let these = vars(assoc_name(a, &key, n), true);
                    if these.is_empty() {
                        continue;
                    }
                    // an indexed one's are functions of its indices, each
                    // of its type's model, as the trait's interface takes
                    // them, with `models`; else of its snapshot type
                    let as_: Vec<Tm> = self
                        .impls()
                        .assoc_index_tys(st, tr, n, t, &b.args, declared.as_ref())
                        .iter()
                        .map(|u| {
                            if models {
                                self.model_image_within(st, at, u)
                            } else {
                                self.image_within(st, at, u)
                            }
                        })
                        .collect();
                    let indices = bound_indices(st, as_.len());
                    let assoc = Ty::Assoc {
                        r#trait: tr.name.clone().into(),
                        name: (*n),
                        args: std::iter::once(t.clone())
                            .chain(b.args.iter().cloned())
                            .collect(),
                        indices: indices.into(),
                        // by the bound's evidence
                        evidence: super::Evidence(declared.iter().cloned().collect()),
                    };
                    for (x, read) in these {
                        let m = read(st, &assoc);
                        let m = as_.iter().rev().fold(m, |body, d| mk::lam(st, *d, body));
                        out.push((x, m));
                    }
                }
            }
        }
        out
    }

    /// A static whose place has the type `t` is aligned to no more than a
    /// target guarantees (`static.align`, `Kernel.staticAligned`). Text has
    /// the alignment of a byte.
    pub(crate) fn static_aligned(&self, st: &mut Store, t: &Ty) -> bool {
        use super::tree;
        if *t == Ty::Str {
            return true;
        }
        let max = tree::nat(super::layout::max_size(self.usize()));
        let layout = self.layout(st, t);
        let layout = tree::tree(st, layout);
        let log = tree::apps(tree::c("Layout.log", &[]), [max, layout]);
        let most = tree::nat(proverb_target::STATIC_ALIGN.ilog2().into());
        let within = tree::apps(tree::c("Nat.ble", &[]), [log, most]);
        let yes = || tree::c("Bool.true", &[]);
        let is_within = tree::eq(tree::bool_ty(), within, yes());
        let proof = tree::apps(tree::c("Eq.refl", &[1]), [tree::bool_ty(), yes()]);
        let (proof, r#type) = (tree::id(st, &proof), tree::id(st, &is_within));
        self.check(st, &[], &proof, &LogicalTy::Ty { r#type })
            .is_ok()
    }

    /// The logical observation of a fixed union (`Kernel.storageTerm`).
    /// Instantiate its checked function at the actual type arguments,
    /// using the same witnesses as the types of its fields.
    fn storage_term(&self, st: &mut Store, t: &Ty) -> Tm {
        if let Ty::Param { name } = t {
            return mk::var(st, &storage_name(name));
        }
        if let Ty::Named {
            name,
            args,
            evidence,
            ..
        } = t
            && let Some(d) = declared(&self.program.enums, name)
            && let Some(body) = d.storage
        {
            if args.is_empty() {
                return body;
            }
            let types: Vec<_> = d
                .type_params
                .iter()
                .zip(args)
                .map(|(q, a)| (q.name, a.clone()))
                .collect();
            let es = evidence_for(&d.type_params, &evidence.0);
            let asked = Asked::by(|note| {
                body.any_var(st, note);
            });
            let params = &d.type_params;
            let vars = self.type_terms(st, Walk::TOP, &types, params, true, &es, &asked);
            let levels = self.argument_levels(st, params, &vars);
            let body = super::levels::instantiate(st, body, &levels).unwrap_or(body);
            return body.subst(st, &vars);
        }
        // Keep the opaque bytes of a type with no equation.
        let (bytes, tail) = {
            let mut cache = self.types.closed.borrow_mut();
            let common = &mut cache.within(st).opaque_storage;
            *common.get_or_insert_with(|| {
                let byte = int_ty(st, 8, false);
                let bytes = list_ty(st, Elems::ordinary(byte));
                let nat = mk::c(st, "Nat", &[]);
                let data = mk::bound(st, 3);
                let inner = mk::lam(st, nat, data);
                (bytes, mk::lam(st, nat, inner))
            })
        };
        let snap = self.image(st, t);
        let rest = mk::lam(st, snap, tail);
        mk::lam(st, bytes, rest)
    }

    /// The layout of a runtime type ([`super::layout`]). A type
    /// parameter's is its own variable, as is an associated type's of one.
    pub fn layout(&self, st: &mut Store, t: &Ty) -> Tm {
        self.once(
            st,
            |k| &mut k.layouts,
            (),
            t,
            |st| {
                let layout = super::layout::layout_of(&mut self.layout_declarations(st), t);
                match layout {
                    Some(l) => super::tree::id(st, &l),
                    None => {
                        let t = self.norm_ty(st, t);
                        super::any::unknown_of(st, "the layout", &t)
                    }
                }
            },
        )
    }

    /// Snapshot of an offset in a possibly open record (`Kernel.offsetTerm`).
    pub fn offset_of(&self, st: &mut Store, t: &Ty, field: &str) -> Option<Tm> {
        let off = super::layout::offset_of(&mut self.layout_declarations(st), t, field)?;
        let value = super::layout::snapshot(self.usize(), off.layout, true);
        Some(super::tree::id(st, &value))
    }

    pub(super) fn layout_declarations<'k>(
        &'k self,
        st: &mut Store,
    ) -> impl super::layout::Declarations<'k> {
        struct Declarations<'k, 'p, 's> {
            kernel: &'k Kernel<'p>,
            st: &'s mut Store,
        }
        impl<'k> super::layout::Declarations<'k> for Declarations<'k, '_, '_> {
            fn width(&self) -> u32 {
                self.kernel.usize()
            }
            fn scalar_align(&self) -> proverb_target::ScalarAlign {
                self.kernel.program.scalar_align
            }
            fn r#struct(&self, name: &str) -> Option<&'k StructDecl> {
                declared(&self.kernel.program.structs, name)
            }
            fn r#enum(&self, name: &str) -> Option<&'k super::EnumDecl> {
                declared(&self.kernel.program.enums, name)
            }
            fn normal(&mut self, t: Ty) -> Ty {
                self.kernel.norm_ty(self.st, &t)
            }
            fn phantom(&mut self, t: &Ty) -> bool {
                self.kernel.phantom(self.st, t)
            }
            fn part(
                &mut self,
                params: &[TyParam],
                types: &[(Name, Ty)],
                es: &[super::Ev],
                t: &Ty,
            ) -> Ty {
                self.kernel.part_ty(self.st, params, types, es, t)
            }
            fn open(&mut self, t: &Ty) -> Option<super::TmTree> {
                match t {
                    Ty::Param { name } => Some(super::tree::var(&layout_name(name))),
                    Ty::Assoc { indices, .. } => {
                        let variable = self.kernel.assoc_var(self.st, t)?;
                        let layout = super::tree::var(&layout_name(&variable));
                        let at = indices.iter().map(|i| super::tree::tree(self.st, *i));
                        Some(super::tree::apps(layout, at))
                    }
                    _ => None,
                }
            }
        }
        Declarations { kernel: self, st }
    }

    /// The exact type of a runtime type ([`super::exact`]). A type
    /// parameter's is its own variable, as is an associated type's of one.
    pub fn exact(&self, st: &mut Store, t: &Ty) -> Tm {
        self.exact_as(st, ExactAs::Itself, t)
    }

    /// The exact type that `x` says, at `t`.
    pub fn exact_as(&self, st: &mut Store, x: ExactAs, t: &Ty) -> Tm {
        self.exact_terms(st, t)[x as usize]
    }

    /// The exact types that [`ExactAs::ALL`] lists, at `t`
    /// (`Kernel.exactTerms`).
    fn exact_terms(&self, st: &mut Store, t: &Ty) -> [Tm; 4] {
        let find = |st: &mut Store| super::exact::exact_terms(self, st, t);
        self.once(st, |k| &mut k.exacts, (), t, find)
    }

    /// Whether `t`, a type argument under `l`, has an exact type
    /// (`Kernel.hasExact`, `core.type.exact`). One that names records has none
    /// (`mach.type.records`): the kernel refuses a value of a type outside
    /// `Type` in it. An associated type of another has one, though no term is
    /// known for it, as none is for its snapshot type.
    pub(super) fn has_exact(&self, st: &mut Store, l: &[(String, LogicalTy)], t: &Ty) -> bool {
        if super::exact::always_exact(t) {
            return true;
        }
        let (name, zero) = (c(st, "ExactType.Name", &[]), mk::nat(st, 0));
        let unnamed = mk::app(st, name, zero);
        let exact = super::exact::exact_of(self, st, t, Some(unnamed));
        let r#type = super::exact::exact_var_type(st);
        self.check(st, l, &exact, &LogicalTy::Ty { r#type }).is_ok()
    }

    /// The variable whose names stand for what is known of the associated type
    /// `t` of a type parameter ([`assoc_name`]).
    pub(super) fn assoc_var(&self, st: &mut Store, t: &Ty) -> Option<String> {
        let Ty::Assoc {
            r#trait,
            name,
            args,
            ..
        } = t
        else {
            return None;
        };
        let Some((Ty::Param { name: a }, args)) = args.split_first() else {
            return None;
        };
        let key = self.bound_key(st, a, r#trait, args);
        Some(assoc_name(a, &key, name))
    }

    /// The ordinary type arguments of a relation (Kernel.typeVarTerms).
    /// A substitution additionally binds the observation of a union.
    /// That is only an argument to a function that uses the observation.
    pub(super) fn type_var_terms(&self, st: &mut Store, types: &[(Name, Ty)]) -> Vec<(String, Tm)> {
        let mut out = vec![];
        for (a, t) in types {
            if let Ty::Const { arg } = t {
                out.extend(const_var_terms(st, self.usize(), a, arg));
                continue;
            }
            out.push((a.to_string(), self.image(st, t)));
            out.push((model_name(a), self.model_image(st, t)));
            out.push((model_fn_name(a), self.model_fn(st, t)));
            out.push((layout_name(a), self.layout(st, t)));
            let exact = self.exact_terms(st, t);
            out.extend(ExactAs::ALL.iter().map(|x| (x.name(a), exact[*x as usize])));
        }
        out
    }

    /// Compare the value column of `type_var_terms` at one ordinary
    /// parameter without constructing names, copying the type or looking
    /// up all four exact terms independently. No associated bindings or
    /// byte extent arguments occur in this telescope.
    pub(super) fn matches_type_vars(&self, st: &mut Store, t: &Ty, args: &[Tm]) -> bool {
        let [snap, model, project, layout, rest @ ..] = args else {
            return false;
        };
        !matches!(t, Ty::Const { .. })
            && self.exact_terms(st, t) == rest
            && self.image(st, t) == *snap
            && self.model_image(st, t) == *model
            && self.model_fn(st, t) == *project
            && self.layout(st, t) == *layout
    }

    /// Type arguments as terms for every logical variable of the type
    /// parameters `params`, under this kernel's scope
    /// (`Kernel.typeModelTerms` at `image`).
    pub(super) fn type_model_terms(
        &self,
        st: &mut Store,
        types: &[(Name, Ty)],
        params: &[TyParam],
        asked: &Asked,
    ) -> Vec<(String, Tm)> {
        self.type_terms(st, Walk::TOP, types, params, true, &[], asked)
    }

    /// A declaration's type parameters at `types` meet their bounds
    /// (`Kernel.boundsMetBy`, `core.check.instance`): by the evidence `es`
    /// the type instance carries, one per bound in order
    /// (`core.check.evidence`). A const parameter takes a const argument,
    /// any other a type. A bound is read at the arguments, its logical
    /// variables and the declaration's indices `iota` included, as an
    /// implementation's requirement is.
    fn bounds_met_by(
        &self,
        st: &mut Store,
        params: &[TyParam],
        types: &[Ty],
        es: &[super::Ev],
        mut iota: Vec<(String, Tm)>,
    ) -> bool {
        if !super::kinds_match(params, types)
            || es.len() != params.iter().map(|q| q.bounds.len()).sum::<usize>()
        {
            return false;
        }
        if es.is_empty() {
            return true;
        }
        let sigma: Vec<(Name, Ty)> = params
            .iter()
            .map(|q| q.name)
            .zip(types.iter().cloned())
            .collect();
        let impls = self.impls();
        iota.extend(impls.const_terms(st, &sigma));
        let evs = evidence_for(params, es);
        let bounds = impls.bounds_at(st, params, &sigma, &iota, &evs);
        es.iter()
            .zip(&bounds)
            .all(|(e, (t, b))| impls.check_evidence(st, e, t, b))
    }

    /// The fields of `d` at type arguments and indices
    /// (`StructDecl.fieldsAt`). With `FieldScope::Bound` ([`fields_bound`]), field `j`
    /// is under the binders of the `j` fields before it, which an argument
    /// written outside is not.
    #[allow(clippy::too_many_arguments)]
    fn fields_at(
        &self,
        st: &mut Store,
        walk: Walk<'_>,
        d: &StructDecl,
        types: &[Ty],
        indices: &[Tm],
        es: &[super::Ev],
        scope: FieldScope,
    ) -> Option<Vec<(String, Ty)>> {
        let iota: Vec<(String, Tm)> = d
            .indices
            .iter()
            .map(|(x, _)| x.clone())
            .zip(indices.iter().cloned())
            .collect();
        let fits = indices.len() == d.indices.len()
            && types.len() == d.type_params.len()
            && self.bounds_met_by(st, &d.type_params, types, es, iota.clone());
        if !fits {
            return None;
        }
        let evs = evidence_for(&d.type_params, es);
        let types: Vec<(Name, Ty)> = d
            .type_params
            .iter()
            .map(|q| q.name)
            .zip(types.iter().cloned())
            .collect();
        let asked = Asked::by(|note| {
            for (_, t) in &d.fields {
                t.any_term_var(st, note);
            }
        });
        let params = &d.type_params;
        let mut s = self.type_terms(st, walk, &types, params, false, &evs, &asked);
        // a logical field of type `ModelOf<a>` names `a::model`, the type
        // argument's model type (`types.logical.model`)
        for (a, t) in &types {
            if matches!(t, Ty::Const { .. }) {
                continue;
            }
            if asked.has(&model_name(a)) {
                let m = self.model_image_within(st, walk.at, t);
                s.push((model_name(a), m));
            }
            // An opened field can call a generic logic function in its
            // index. Supply the actual model function, even when the
            // caller has a parameter with the same name as the formal.
            let reader = model_fn_name(a);
            if asked.has(&reader) {
                s.push((reader, self.model_fn_within(st, walk.read, walk.at, t)));
            }
        }
        s.extend(iota.iter().cloned());
        let mut fields = Vec::with_capacity(d.fields.len());
        let at = |st: &mut Store, s: &[(String, Tm)], t: &Ty| {
            self.decl_ty_at(st, &d.type_params, &types, &evs, s, t)
        };
        for (j, (f, t)) in d.fields.iter().enumerate() {
            // A field's type names the fields before it in the same
            // substitution as the arguments, which it must not reach into;
            // a field hides a parameter spelled as it.
            let (ty, field) = match scope {
                FieldScope::Named => {
                    let ty = at(st, &s, t);
                    (ty, Some(mk::var(st, &field_name(f))))
                }
                FieldScope::Snapshot(root) => {
                    let ty = at(st, &s, t);
                    (ty, Some(self.part(st, &root, &RProj::Field(f.to_string()))))
                }
                FieldScope::Bound => {
                    let lifted: Vec<(String, Tm)> = s
                        .iter()
                        .map(|(x, v)| (x.clone(), super::terms::shift(st, *v, j as u32)))
                        .collect();
                    (at(st, &lifted, t), None)
                }
            };
            fields.push((f.clone(), ty));
            if let Some(v) = field {
                s.insert(0, (f.to_string(), v));
            }
        }
        Some(fields)
    }

    /// [`Impls::decl_ty_at`].
    fn decl_ty_at(
        &self,
        st: &mut Store,
        params: &[TyParam],
        types: &[(Name, Ty)],
        evs: &[(Name, Vec<super::Ev>)],
        s: &[(String, Tm)],
        t: &Ty,
    ) -> Ty {
        // Instantiate a logical field's levels before substituting the
        // terms from the enclosing scope.
        let levels = if matches!(t, Ty::Logical { .. }) {
            self.argument_levels(st, params, s)
        } else {
            Vec::new()
        };
        self.impls()
            .decl_ty_at(st, params, types, evs, (s, &levels), t)
    }

    /// [`Impls::part_ty`].
    pub(super) fn part_ty(
        &self,
        st: &mut Store,
        params: &[TyParam],
        types: &[(Name, Ty)],
        es: &[super::Ev],
        t: &Ty,
    ) -> Ty {
        self.impls().part_ty(st, params, types, es, t)
    }

    /// The variants of an enum at type arguments (`EnumDecl.variantsAt`).
    fn variants_at(
        &self,
        st: &mut Store,
        walk: Walk<'_>,
        d: &super::EnumDecl,
        types: &[Ty],
        es: &[super::Ev],
    ) -> Option<Vec<(String, Vec<Ty>)>> {
        let fits = types.len() == d.type_params.len()
            && self.bounds_met_by(st, &d.type_params, types, es, vec![]);
        if !fits {
            return None;
        }
        let evs = evidence_for(&d.type_params, es);
        let types: Vec<(Name, Ty)> = d
            .type_params
            .iter()
            .map(|q| q.name)
            .zip(types.iter().cloned())
            .collect();
        let asked = Asked::by(|note| {
            for t in d.variants.iter().flat_map(|(_, us)| us) {
                t.any_term_var(st, note);
            }
        });
        let s = self.type_terms(st, walk, &types, &d.type_params, false, &evs, &asked);
        Some(
            d.variants
                .iter()
                .map(|(v, us)| {
                    let us = us
                        .iter()
                        .map(|u| self.decl_ty_at(st, &d.type_params, &types, &evs, &s, u))
                        .collect();
                    (v.clone(), us)
                })
                .collect(),
        )
    }

    /// The terms for the parameters of the snapshot type `d` at an instance
    /// of its struct or enum; none where the numbers of arguments differ or
    /// a bound is unmet (`Program.snapTerms`).
    fn snap_terms(
        &self,
        st: &mut Store,
        at: &Within<'_>,
        d: &SnapDecl,
        types: &[Ty],
        indices: &[Tm],
        es: &[super::Ev],
    ) -> Option<Vec<(String, Tm)>> {
        let asked = Asked::by(|note| {
            for (x, _) in &d.params {
                note(x);
            }
        });
        self.terms_at(st, at, &d.name, &asked, types, indices, es)
    }

    /// The terms at an instance for the variables `asked` for of the struct or
    /// enum `name`; none where it is none.
    #[allow(clippy::too_many_arguments)]
    fn terms_at(
        &self,
        st: &mut Store,
        at: &Within<'_>,
        name: &str,
        asked: &Asked,
        types: &[Ty],
        indices: &[Tm],
        es: &[super::Ev],
    ) -> Option<Vec<(String, Tm)>> {
        let (params, names) = self.logical_params(name)?;
        let iota: Vec<(String, Tm)> = (names.iter().map(|(x, _)| x.clone()))
            .zip(indices.iter().copied())
            .collect();
        let fits = indices.len() == names.len()
            && types.len() == params.len()
            && self.bounds_met_by(st, params, types, es, iota.clone());
        if !fits {
            return None;
        }
        let evs = evidence_for(params, es);
        let types: Vec<(Name, Ty)> = (params.iter().map(|q| q.name))
            .zip(types.iter().cloned())
            .collect();
        let walk = Walk {
            read: &Within::TOP,
            at,
        };
        let mut terms = self.type_terms(st, walk, &types, params, true, &evs, asked);
        terms.extend(iota);
        Some(terms)
    }

    /// The type and logical parameters of the struct or enum `name`.
    fn logical_params(&self, name: &str) -> Option<LogicalParams<'p>> {
        if let Some(d) = declared(&self.program.structs, name) {
            return Some((&d.type_params, &d.indices));
        }
        let d = declared(&self.program.enums, name)?;
        Some((&d.type_params, &[]))
    }

    /// The snapshot type of the struct or enum `name`, its fields read with
    /// the snapshot types that the program has; none where a field's type has
    /// none (`Program.snapTemplate`).
    pub(super) fn snap_template(&self, st: &mut Store, name: &str) -> Option<SnapDecl> {
        let (type_params, logical) = self.logical_params(name)?;
        let k = self.scoped(type_params.to_vec());
        let types: Vec<Ty> = type_params.iter().map(TyParam::arg).collect();
        let es: Vec<super::Ev> = type_params.iter().flat_map(bound_evs).collect();
        let shape = |st: &mut Store, t: &Ty| {
            let s = k.shape_of_ty(st, t)?;
            let known = match st.shape_view(s) {
                ShapeView::Scalar { r#type } => {
                    !matches!(st.tm_view(r#type), View::Unrepresented { .. })
                }
                _ => true,
            };
            known.then_some(s)
        };
        let record = declared(&self.program.structs, name);
        let is_struct = record.is_some();
        let variants = if let Some(d) = record {
            let d = &fields_bound(st, d);
            let indices: Vec<Tm> = logical.iter().map(|(x, _)| mk::var(st, x)).collect();
            let bound = FieldScope::Bound;
            let fields = k.fields_at(st, Walk::TOP, d, &types, &indices, &es, bound)?;
            let mut parts = Vec::with_capacity(fields.len());
            for (f, t) in &fields {
                let s = shape(st, t)?;
                let s = match st.shape_view(s) {
                    ShapeView::Scalar { r#type } if d.proofs.contains(f) => {
                        st.shape(ShapeView::Proof { prop: r#type })
                    }
                    _ => s,
                };
                parts.push((f.clone(), s));
            }
            vec![("mk".to_string(), mk::record_shape(st, "mk", &parts))]
        } else {
            let d = declared(&self.program.enums, name)?;
            let mut variants = vec![];
            for (v, us) in k.variants_at(st, Walk::TOP, d, &types, &es)? {
                let parts = (us.iter())
                    .map(|u| shape(st, u))
                    .collect::<Option<Vec<_>>>()?;
                let payload = positional(st, &v, parts);
                variants.push((v, payload));
            }
            variants
        };
        let mut context = k.scope_context(st).to_vec();
        context.extend(logical.iter().cloned());
        let mut used = BTreeSet::new();
        for (_, s) in &variants {
            super::terms::variables(st, s.0, &mut used);
        }
        // from the last: a parameter's type names those before it
        let mut params = vec![];
        for (x, a) in context.into_iter().rev() {
            if used.contains(&x) {
                a.variables(st, &mut used);
                params.push((x, a));
            }
        }
        params.reverse();
        let mut level = 1;
        for &(_, s) in &variants {
            let ty = mk::shape_ty(st, s);
            level = level.max(k.level_at_ordinary(st, ty)?);
        }
        Some(SnapDecl {
            name: name.to_string(),
            params,
            is_struct,
            variants,
            group: vec![],
            recursive: false,
            level,
        })
    }

    /// The universe of the type `t` where every type parameter in scope is an
    /// ordinary type.
    fn level_at_ordinary(&self, st: &mut Store, t: Tm) -> Option<u32> {
        let u = self.type_level(st, t)?;
        let ordinary = vec![1; 2 * self.level_vars(st).len()];
        let ordinary = st.list(&ordinary);
        st.level_at(u, ordinary).ok()
    }

    /// The snapshot types the program declares.
    pub fn snaps(&self) -> &'p LayeredVec<SnapDecl> {
        &self.program.snaps
    }

    /// The type declarations of the program.
    pub fn types(&self) -> TypeDecls<'p> {
        self.program.types()
    }

    fn shape_within(&self, st: &mut Store, at: &Within<'_>, t: &Ty) -> Option<Shape> {
        if !matches!(
            t,
            Ty::Named { .. } | Ty::Assoc { .. } | Ty::Any { .. } | Ty::Array { .. }
        ) {
            return self.find_shape(st, at, t);
        }
        let find = |st: &mut Store| self.find_shape(st, at, t);
        self.once(st, |k| &mut k.shapes, at.stands(), t, find)
    }

    /// Answer a question about a type once.
    fn once<W: Copy + Eq + std::hash::Hash, A: Copy>(
        &self,
        st: &mut Store,
        table: fn(&mut KnownTypes) -> &mut OfType<W, A>,
        at: W,
        t: &Ty,
        find: impl FnOnce(&mut Store) -> A,
    ) -> A {
        let hash = crate::intern::hash_of(&(at, t));
        let known = self.types.about(t.is_closed());
        if let Some(a) =
            table(known.borrow_mut().within(st)).get(hash, |(w, u)| *w == at && exactly(|| u == t))
        {
            return *a;
        }
        let a = find(st);
        table(known.borrow_mut().within(st)).put(hash, (at, t.clone()), a);
        a
    }

    fn find_shape(&self, st: &mut Store, at: &Within<'_>, t: &Ty) -> Option<Shape> {
        let next = &at.deeper();
        let scalar = |st: &mut Store, t: Tm| Some(mk::scalar(st, t));
        match t {
            // Bit equality observes all payloads, including signed zero.
            Ty::Float { width } => {
                let bits = int_ty(st, *width, false);
                scalar(st, bits)
            }
            Ty::Bool => {
                let b = bool_ty(st);
                scalar(st, b)
            }
            Ty::Char => {
                let ty = self.char_ty(st);
                scalar(st, ty)
            }
            Ty::Tuple { elems, .. } if elems.is_empty() => {
                let u = unit_ty(st);
                scalar(st, u)
            }
            Ty::Int { width, signed, .. } => {
                let i = int_ty(st, *width, *signed);
                scalar(st, i)
            }
            Ty::Logical {
                ty: LogicalTy::Ty { r#type },
                ..
            } => scalar(st, *r#type),
            Ty::Param { name } => {
                let v = mk::var(st, name);
                scalar(st, v)
            }
            // one type of pointers, whatever the target
            // (`core.check.snapshot.ptr`)
            Ty::Ptr { .. } => {
                let ptr = c(st, "Ptr", &[]);
                scalar(st, ptr)
            }
            // the telescope of its elements: element `i`, already under the
            // binders of the elements before it, is not moved; a proof's
            // snapshot is the proof (`types.tuple.dependent`)
            Ty::Tuple { elems, proofs } if at.fuel > 0 => {
                let mut fields = Vec::with_capacity(elems.len());
                for (i, u) in elems.iter().enumerate() {
                    let s = self.shape_within(st, next, u)?;
                    let s = match st.shape_view(s) {
                        ShapeView::Scalar { r#type } if proofs.contains(&i) => {
                            st.shape(ShapeView::Proof { prop: r#type })
                        }
                        _ => s,
                    };
                    fields.push((i.to_string(), s));
                }
                Some(mk::record_shape(st, "()", &fields))
            }
            Ty::Named {
                name,
                args,
                indices,
                evidence,
            } if at.fuel > 0 => {
                let next =
                    &at.fields_of(t, name, &self.types.places, || self.is_recursive(name))?;
                let d = self.program.types().snap(name)?;
                let terms = self.snap_terms(st, next, d, args, indices, &evidence.0)?;
                let args = (d.params.iter())
                    .map(|(x, _)| lookup(&terms, x.as_str()).copied())
                    .map(|t| t.filter(|t| !matches!(st.tm_view(*t), View::Unrepresented { .. })))
                    .collect::<Option<Vec<_>>>()?;
                Some(mk::named_shape(st, name, &args))
            }
            Ty::Assoc { .. } if at.fuel > 0 => match self.norm_ty(st, t) {
                Ty::Assoc {
                    r#trait,
                    name,
                    args,
                    indices,
                    ..
                } => match args.first() {
                    Some(recv @ Ty::Param { name: a })
                        if self.implements(st, recv, &r#trait, &args[1..]) =>
                    {
                        let key = self.bound_key(st, a, &r#trait, &args[1..]);
                        let v = mk::var(st, &assoc_name(a, &key, &name));
                        let v = mk::apps(st, v, indices);
                        scalar(st, v)
                    }
                    _ => None,
                },
                u => self.shape_within(st, next, &u),
            },
            // RFC 0031: a slice's contents are a list of its elements'
            // snapshots with the proof that its length fits `usize`, an
            // array's that list with the proof of its length
            Ty::Str if at.fuel > 0 => {
                let byte = int_ty(st, 8, false);
                let r = text_range(st, self.usize());
                let text = seq_ty(st, Elems::ordinary(byte), r);
                scalar(st, text)
            }
            // the address is no part of it (`types.static`)
            Ty::Static { target } if at.fuel > 0 => self.shape_within(st, next, target),
            Ty::Slice { elem } if at.fuel > 0 => {
                let e = self.shape_within(st, next, elem)?;
                let e = e.as_type(st);
                let e = self.elems(st, e);
                let l = slice_ty(st, self.usize(), e);
                scalar(st, l)
            }
            Ty::Array { elem, len } if at.fuel > 0 => {
                let e = self.shape_within(st, next, elem)?;
                let e = e.as_type(st);
                let e = self.elems(st, e);
                let n = self.len_of(st, len);
                let a = array_ty(st, e, n);
                scalar(st, a)
            }
            Ty::Any { .. } if t.is_logical() || at.fuel > 0 => {
                self.any_shape(st, t, &|st: &mut Store, h: &Ty| {
                    self.image_within(st, next, h)
                })
            }
            _ => None,
        }
    }

    /// The snapshot type of a runtime type, where it is represented.
    pub fn shape_of_ty(&self, st: &mut Store, t: &Ty) -> Option<Shape> {
        self.shape_within(st, &Within::TOP, t)
    }

    pub(crate) fn image(&self, st: &mut Store, t: &Ty) -> Tm {
        self.image_within(st, &Within::TOP, t)
    }

    fn image_within(&self, st: &mut Store, at: &Within<'_>, t: &Ty) -> Tm {
        match self.shape_within(st, at, t) {
            Some(s) => s.as_type(st),
            None => {
                let t = self.norm_ty(st, t);
                super::any::unknown_of(st, "the snapshot type", &t)
            }
        }
    }

    /// The model type of a runtime type (`types.logical.model.structural`),
    /// where it is represented: an integer's is `Nat` or `Int`, any other
    /// scalar and a logical type are their own, a permission's is `()`, a
    /// struct or enum's is the model its declaration states over its type
    /// parameters, at its type arguments. A type parameter, and an
    /// associated type of one, stands for itself: a run-time parameter's
    /// model is not yet a variable of its own.
    pub fn model_of_ty(&self, st: &mut Store, t: &Ty) -> Option<Tm> {
        self.model_within(st, &Within::TOP, t)
    }

    /// The level of a model argument while building the logical context.
    /// Calling kernel inference here would ask for that same context.
    pub fn type_level(&self, st: &mut Store, t: Tm) -> Option<u32> {
        let (head, _) = mk::spine(st, t);
        match st.tm_view(head) {
            View::Var { x } => {
                for (i, n) in self.level_vars(st).iter().enumerate() {
                    if st.name(x) == n {
                        return st.level_param(2 * i as u32).ok();
                    }
                    if st.name(x) == model_name(n) {
                        return st.level_param(2 * i as u32 + 1).ok();
                    }
                }
                Some(1)
            }
            View::ShapeTy { s } => match st.shape_view(s) {
                ShapeView::Scalar { r#type } => self.type_level(st, r#type),
                ShapeView::Proof { .. } => Some(0),
                ShapeView::Record { fields, .. } => {
                    let mut level = 1;
                    for (_, part) in st.parts_items(fields) {
                        let ty = mk::shape_ty(st, part);
                        let u = self.type_level(st, ty)?;
                        level = st.level_max(level, u).ok()?;
                    }
                    Some(level)
                }
                ShapeView::Named { name, args } => {
                    let Some(d) = declared(&self.program.snaps, st.name(name)) else {
                        return Some(1);
                    };
                    let args = st.tms_items(args).to_vec();
                    let mut us = vec![];
                    for (i, _) in d.level_slots(st) {
                        us.push(self.type_level(st, *args.get(i)?)?);
                    }
                    d.level_at(st, us).ok()
                }
            },
            View::Const { name, levels } => {
                let name = st.name(name);
                if name == "PSigma" {
                    let us = st.items(levels).to_vec();
                    return us.into_iter().try_fold(1, |u, v| st.level_max(u, v).ok());
                }
                let ty = declared(&self.program.inductives, name)
                    .map(|i| &i.r#type)
                    .or_else(|| {
                        let defs = &self.program.definitions;
                        Some(&defs.get(defs.position(name)?)?.r#type)
                    });
                let Some(ty) = ty else { return Some(1) };
                let mut ty = &**ty;
                while let Term::Pi { body, .. } = ty {
                    ty = body;
                }
                let Term::Sort { level } = ty else {
                    return Some(1);
                };
                let u = level.intern(st).ok()?;
                st.level_at(u, levels).ok()
            }
            View::Lam { body, .. } => self.type_level(st, body),
            View::Pi { domain, body } => {
                let u = self.type_level(st, body)?;
                if u == 0 {
                    return Some(0);
                }
                let v = self.type_level(st, domain)?;
                st.level_max(u, v).ok()
            }
            View::Sort { u } => st.level_succ(u).ok(),
            _ => Some(1),
        }
    }

    /// The elements of a list, whose type is `ty`. A level past the largest
    /// one is given as an ordinary one, which the proof kernel refuses.
    pub fn elems(&self, st: &mut Store, ty: Tm) -> Elems {
        let level = self.type_level(st, ty).unwrap_or(1);
        Elems { ty, level }
    }

    /// The structural model type `model` of a declaration at its arguments
    /// `args`: each variable of its type parameters `params` is replaced by
    /// the argument's, a const one's by its number, and a type's by its
    /// snapshot type and model type, the snapshot type again where it has no
    /// model, as a pointer has none (`types.logical.model.structural`,
    /// `Kernel.modelAtArgs`).
    fn model_at_args(
        &self,
        st: &mut Store,
        at: &Within<'_>,
        params: &[TyParam],
        model: Tm,
        args: &[Ty],
    ) -> Option<Tm> {
        let (head, _) = mk::spine(st, model);
        let open = matches!(st.tm_view(head),View::Const{levels,..} if st.items(levels).iter().any(|u|st.level_arity(*u)>0));
        let mut levels = vec![];
        let mut sigma = Vec::with_capacity(2 * args.len());
        for (a, u) in params.iter().zip(args) {
            if let Ty::Const { arg } = u {
                sigma.extend(const_var_terms(st, self.usize(), &a.name, arg));
                continue;
            }
            let ty = self.image_within(st, at, u);
            let seen = match self.model_within(st, at, u) {
                Some(m) => m,
                None => self.shape_within(st, at, u).map(|_| ty)?,
            };
            if open && a.any_level {
                for arg in [ty, seen] {
                    levels.push(self.type_level(st, arg)?);
                }
            }
            sigma.push((a.name.to_string(), ty));
            sigma.push((model_name(&a.name), seen));
        }
        Some(super::levels::instantiate(st, model, &levels)?.subst(st, &sigma))
    }

    fn model_within(&self, st: &mut Store, at: &Within<'_>, t: &Ty) -> Option<Tm> {
        if !matches!(t, Ty::Named { .. } | Ty::Assoc { .. } | Ty::Array { .. }) {
            return self.find_model(st, at, t);
        }
        let find = |st: &mut Store| self.find_model(st, at, t);
        self.once(st, |k| &mut k.models, at.stands(), t, find)
    }

    fn find_model(&self, st: &mut Store, at: &Within<'_>, t: &Ty) -> Option<Tm> {
        let next = &at.deeper();
        match t {
            Ty::Char => Some(c(st, "Nat", &[])),
            Ty::Float { width } => Some(int_ty(st, *width, false)),
            Ty::Bool => Some(bool_ty(st)),
            Ty::Tuple { elems, .. } if elems.is_empty() => Some(unit_ty(st)),
            Ty::Int { signed, .. } => Some(c(st, if *signed { "Int" } else { "Nat" }, &[])),
            Ty::Logical {
                ty: LogicalTy::Ty { r#type },
                ..
            } => Some(*r#type),
            Ty::Param { name } => Some(mk::var(st, &model_name(name))),
            Ty::Named { name, args, .. } if at.fuel > 0 => {
                // a struct's own model, at its type arguments' snapshot and
                // model types (`types.logical.model.replace`)
                if let Some(d) = declared(&self.program.structs, name)
                    && let Some(o) = &d.own
                {
                    let mut sigma = vec![];
                    for (a, u) in d.type_params.iter().zip(args) {
                        if let Ty::Const { arg } = u {
                            sigma.extend(const_var_terms(st, self.usize(), &a.name, arg));
                            continue;
                        }
                        let image = self.image_within(st, next, u);
                        let m = match self.model_within(st, next, u) {
                            Some(m) => m,
                            None => image,
                        };
                        sigma.push((a.name.to_string(), image));
                        sigma.push((model_name(&a.name), m));
                    }
                    return Some(o.ty.subst(st, &sigma));
                }
                let (params, model) = declared(&self.program.structs, name)
                    .and_then(|d| Some((&d.type_params, d.model?)))
                    .or_else(|| {
                        let d = declared(&self.program.enums, name)?;
                        Some((&d.type_params, d.model?))
                    })?;
                self.model_at_args(st, next, params, model, args)
            }
            Ty::Assoc { .. } if at.fuel > 0 => match self.norm_ty(st, t) {
                Ty::Assoc {
                    r#trait,
                    name,
                    args,
                    indices,
                    ..
                } => match args.first() {
                    Some(recv @ Ty::Param { name: a })
                        if self.implements(st, recv, &r#trait, &args[1..]) =>
                    {
                        let key = self.bound_key(st, a, &r#trait, &args[1..]);
                        let v = mk::var(st, &model_name(&assoc_name(a, &key, &name)));
                        Some(mk::apps(st, v, indices))
                    }
                    _ => None,
                },
                u => self.model_within(st, next, &u),
            },
            // a tuple's is the tuple of its components' models, each a
            // component's snapshot type where it has no model of its own,
            // its proofs left out, each component named by its position;
            // none where no component has one, or where one mentions a
            // component before it, the tuple then being seen by its
            // snapshot type (`types.tuple.dependent`)
            Ty::Tuple { elems, proofs } if at.fuel > 0 => {
                let kept: Vec<usize> = (0..elems.len()).filter(|i| !proofs.contains(i)).collect();
                let ms: Vec<Option<Tm>> = kept
                    .iter()
                    .map(|&i| self.model_within(st, next, &elems[i]))
                    .collect();
                if ms.iter().all(Option::is_none) {
                    return None;
                }
                let mut parts = vec![];
                for (&i, m) in kept.iter().zip(ms) {
                    let s = self.shape_within(st, next, &elems[i]);
                    if s.is_some_and(|s| super::terms::shape_bound_below(st, s, i as u32, 0)) {
                        return None;
                    }
                    let r = match m {
                        Some(m) => m,
                        // a component with neither leaves the tuple with no
                        // model
                        None => self.shape_within(st, next, &elems[i])?.as_type(st),
                    };
                    if super::terms::bound_below(st, r, i as u32, 0) {
                        return None;
                    }
                    let r = super::terms::unshift(st, r, i as u32)?;
                    let r = mk::scalar(st, r);
                    parts.push((i.to_string(), r));
                }
                let parts: Vec<(String, Shape)> = parts
                    .into_iter()
                    .enumerate()
                    .map(|(j, (f, r))| (f, super::terms::shift_shape(st, r, j as u32)))
                    .collect();
                let s = mk::record_shape(st, "()", &parts);
                Some(mk::shape_ty(st, s))
            }
            // an array's or a slice's is the list of its elements' models
            // (`types.logical.model.structural`)
            Ty::Str if at.fuel > 0 => {
                let byte = c(st, "Nat", &[]);
                Some(list_ty(st, Elems::ordinary(byte)))
            }
            Ty::Static { target } if at.fuel > 0 => self.model_within(st, next, target),
            Ty::Array { elem, .. } | Ty::Slice { elem } if at.fuel > 0 => {
                let m = match self.model_within(st, next, elem) {
                    Some(m) => m,
                    None => {
                        let s = self.shape_within(st, next, elem)?;
                        s.as_type(st)
                    }
                };
                let m = self.elems(st, m);
                Some(list_ty(st, m))
            }
            _ => None,
        }
    }

    /// The model type of a type argument, as a term; a type whose
    /// declaration names no model, or that holds one, is seen by its
    /// snapshot type. One that has neither, as a function has, gives a term
    /// that the kernel refuses: no type may stand in for it, since a law
    /// about the other type would count for this one (`Kernel.modelImage`).
    pub(crate) fn model_image(&self, st: &mut Store, t: &Ty) -> Tm {
        self.model_image_within(st, &Within::TOP, t)
    }

    fn model_image_within(&self, st: &mut Store, at: &Within<'_>, t: &Ty) -> Tm {
        match self.model_within(st, at, t) {
            Some(m) => m,
            None => self.image_within(st, at, t),
        }
    }

    /// The function from a type argument's snapshots to its models
    /// (`Kernel.modelFn`): a type variable's is its model function
    /// variable, a type with a model `fun x => model x : M`, and any other
    /// the identity.
    pub(super) fn model_fn(&self, st: &mut Store, t: &Ty) -> Tm {
        self.model_fn_within(st, &Within::TOP, &Within::TOP, t)
    }

    /// Whether the definition `f` is some struct's own model
    /// (`types.logical.model.replace`).
    pub fn is_own_model(&self, f: &str) -> bool {
        self.program
            .structs
            .iter()
            .any(|d| d.own.as_ref().is_some_and(|o| o.r#fn == f))
    }

    /// The definition that is the own model of the struct `name`, which has
    /// no type parameter.
    pub fn own_model(&self, name: &str) -> Option<&str> {
        let d = declared(&self.program.structs, name)?;
        let own = d.own.as_ref().filter(|_| d.type_params.is_empty())?;
        Some(&own.r#fn)
    }

    /// Whether a value of type `ty` may hold one of a struct with its own
    /// model, in a field or an element at any depth (`Program.holdsOwn`).
    /// One of an associated type may: a declaration does not say which type
    /// that is at its arguments.
    fn holds_own(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Named { name, args, .. } => {
                self.declares_own(name) || args.iter().any(|u| self.holds_own(u))
            }
            Ty::Tuple { elems, .. } => elems.iter().any(|u| self.holds_own(u)),
            Ty::Array { elem, .. } | Ty::Slice { elem } | Ty::Static { target: elem } => {
                self.holds_own(elem)
            }
            Ty::Assoc { .. } => self.program.structs.iter().any(|d| d.own.is_some()),
            _ => false,
        }
    }

    /// `holds_own` of the struct or enum `name`, whatever its arguments.
    fn declares_own(&self, name: &str) -> bool {
        if let Some(own) = self.own_inside.borrow().get(name) {
            return *own;
        }
        let own = super::founded::declares_own(self.program, name);
        self.own_inside.borrow_mut().insert(name.to_string(), own);
        own
    }

    /// The model function of a struct, enum or tuple that holds a value
    /// whose model is not read from its snapshot alone, such as one of a
    /// struct with its own model: its model's constructor at the model of
    /// each field (`composedModel`).
    fn composed_model(
        &self,
        st: &mut Store,
        walk: &Within<'_>,
        at: &Within<'_>,
        ty: &Ty,
    ) -> Option<Tm> {
        if !self.holds_own(ty) {
            return None;
        }
        let s = self.shape_within(st, at, ty)?;
        let domain = mk::shape_ty(st, s);
        let body = match ty {
            // none where the tuple is seen by its snapshot
            Ty::Tuple { elems, proofs } => {
                let model = self.model_within(st, at, ty)?;
                let View::ShapeTy { s } = st.tm_view(model) else {
                    return None;
                };
                let s = super::terms::shift_shape(st, s, 1);
                let fields: Vec<(String, Ty)> = (elems.iter().enumerate())
                    .map(|(i, u)| (i.to_string(), u.clone()))
                    .collect();
                let proofs: Vec<String> = proofs.iter().map(usize::to_string).collect();
                let parts = self.field_models(st, walk, at, &fields, &proofs);
                mk::record(st, s, &parts)
            }
            Ty::Named {
                name,
                args,
                indices,
                evidence,
            } => {
                let walks = Walk { read: walk, at };
                if let Some(e) = declared(&self.program.enums, name) {
                    let model = self.model_at_args(st, at, &e.type_params, e.model?, args)?;
                    let mut arms = vec![];
                    for (v, us) in self.variants_at(st, walks, e, args, &evidence.0)? {
                        let under = |st: &mut Store, k: u32, u: &Ty| {
                            u.map_free(st, 0, &mut |st, i, depth| mk::bound(st, i + k + depth))
                        };
                        let k = us.len() as u32;
                        let mut parts = vec![];
                        for (i, u) in us.iter().enumerate() {
                            let u = under(st, k + 1, u);
                            let x = mk::bound(st, k - 1 - i as u32);
                            parts.push(self.model_at(st, walk, at, &u, x));
                        }
                        let model = super::terms::shift(st, model, k + 1);
                        let ctor = ctor_of(st, model, &v)?;
                        let mut arm = apps(st, ctor, parts);
                        for (i, u) in us.iter().enumerate().rev() {
                            let u = under(st, i as u32 + 1, u);
                            let dom = self.image_within(st, at, &u);
                            arm = mk::lam(st, dom, arm);
                        }
                        arms.push(arm);
                    }
                    let result = super::terms::shift(st, model, 2);
                    let here = super::terms::shift(st, domain, 1);
                    let motive = mk::lam(st, here, result);
                    let s = super::terms::shift_shape(st, s, 1);
                    let value = mk::bound(st, 0);
                    let level = self.type_level(st, model)?;
                    mk::cases(st, s, value, motive, level, &arms)
                } else {
                    let d = declared(&self.program.structs, name)?;
                    let model = self.model_at_args(st, at, &d.type_params, d.model?, args)?;
                    let d = &fields_bound(st, d);
                    let (es, bound) = (&evidence.0, FieldScope::Bound);
                    let fields = self.fields_at(st, walks, d, args, indices, es, bound)?;
                    let parts = self.field_models(st, walk, at, &fields, &d.proofs);
                    let model = super::terms::shift(st, model, 1);
                    let ctor = ctor_of(st, model, "mk")?;
                    apps(st, ctor, parts)
                }
            }
            _ => return None,
        };
        Some(mk::lam(st, domain, body))
    }

    /// The models of the fields `fields` of a snapshot, the innermost
    /// binder, each of `proofs` left out. Field `j`'s type is under the
    /// binders of the `j` fields before it.
    fn field_models(
        &self,
        st: &mut Store,
        walk: &Within<'_>,
        at: &Within<'_>,
        fields: &[(String, Ty)],
        proofs: &[String],
    ) -> Vec<Tm> {
        let value = mk::bound(st, 0);
        let mut parts = vec![];
        for (j, (name, u)) in fields.iter().enumerate() {
            if proofs.contains(name) {
                continue;
            }
            // a field before it, which its type names by its binder, is
            // that field of the value
            let before = &fields[..j];
            let u = u.map_free(st, 0, &mut |st, i, depth| match before
                .len()
                .checked_sub(i as usize + 1)
            {
                Some(k) => {
                    let x = mk::bound(st, depth);
                    mk::field(st, x, &before[k].0)
                }
                None => mk::bound(st, i - before.len() as u32 + 1 + depth),
            });
            let x = mk::field(st, value, name);
            parts.push(self.model_at(st, walk, at, &u, x));
        }
        parts
    }

    /// The model of `x`, a snapshot of a value of the type `t`.
    fn model_at(&self, st: &mut Store, walk: &Within<'_>, at: &Within<'_>, t: &Ty, x: Tm) -> Tm {
        if matches!(t, Ty::Named { .. }) && !self.holds_own(t) {
            return match self.model_within(st, at, t) {
                Some(m) => mk::model(st, x, m),
                None => x,
            };
        }
        let f = self.model_fn_within(st, walk, at, t);
        app(st, f, x)
    }

    fn model_fn_within(&self, st: &mut Store, walk: &Within<'_>, at: &Within<'_>, t: &Ty) -> Tm {
        let find = |st: &mut Store| self.find_model_fn(st, walk, at, t);
        let stands = (walk.stands(), at.stands());
        self.once(st, |k| &mut k.model_fns, stands, t, find)
    }

    fn find_model_fn(&self, st: &mut Store, walk: &Within<'_>, at: &Within<'_>, t: &Ty) -> Tm {
        // an array's or a slice's: its list, each element mapped to its
        // model, or the list itself where an element is its own model
        // (RFC 0031)
        let seq = |st: &mut Store, u: &Ty, xs: Tm| {
            let body = match self.model_within(st, at, u) {
                Some(m) if walk.fuel > 0 => {
                    let e = self.image_within(st, at, u);
                    let f = self.model_fn_within(st, &walk.deeper(), at, u);
                    let (e, m) = (self.elems(st, e), self.elems(st, m));
                    list_map(st, e, m, f, xs)
                }
                _ => xs,
            };
            let domain = self.image_within(st, at, t);
            mk::lam(st, domain, body)
        };
        match self.norm_ty(st, t) {
            Ty::Float { width } => {
                use super::tree as tr;
                return tr::id(
                    st,
                    &tr::lam(
                        tr::int_ty(width, false),
                        tr::float_model(width, super::TmTree::Bound { i: 0 }),
                    ),
                );
            }
            Ty::Static { target } => return self.model_fn_within(st, walk, at, &target),
            Ty::Char => {
                use super::tree as tr;
                return tr::id(
                    st,
                    &tr::lam(tr::char_ty(), tr::char_model(super::TmTree::Bound { i: 0 })),
                );
            }
            Ty::Array { elem, len } => {
                let e = self.image_within(st, at, &elem);
                let e = self.elems(st, e);
                let n = self.len_of(st, &len);
                let b0 = mk::bound(st, 0);
                let xs = array_list(st, e, n, b0);
                return seq(st, &elem, xs);
            }
            Ty::Str => {
                let byte = Ty::Int {
                    width: 8,
                    signed: false,
                    size: false,
                };
                let e = Elems::ordinary(int_ty(st, 8, false));
                let r = text_range(st, self.usize());
                let b0 = mk::bound(st, 0);
                let xs = seq_list(st, e, r, b0);
                return seq(st, &byte, xs);
            }
            Ty::Slice { elem } => {
                let e = self.image_within(st, at, &elem);
                let e = self.elems(st, e);
                let r = slice_range(st, self.usize(), e);
                let b0 = mk::bound(st, 0);
                let xs = seq_list(st, e, r, b0);
                return seq(st, &elem, xs);
            }
            _ => {}
        }
        match self.norm_ty(st, t) {
            Ty::Param { name } => {
                return mk::var(st, &model_fn_name(&name));
            }
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
                ..
            } if matches!(args.first(), Some(Ty::Param { .. })) => {
                let Some(Ty::Param { name: a }) = args.first() else {
                    unreachable!()
                };
                let key = self.bound_key(st, a, &r#trait, &args[1..]);
                let v = mk::var(st, &model_fn_name(&assoc_name(a, &key, &name)));
                return mk::apps(st, v, indices);
            }
            // a struct's own model: its definition at the type arguments'
            // logical variables and what their bounds bring, by the
            // instance's evidence, applied to the snapshot
            // (`types.logical.model.replace`)
            ref ty @ Ty::Named {
                ref name,
                ref args,
                ref evidence,
                ..
            } if walk.fuel > 0 => {
                if let Some(d) = declared(&self.program.structs, name)
                    && let Some(o) = &d.own
                {
                    let mut xs = vec![];
                    for (_, u) in d.type_params.iter().zip(args) {
                        if let Ty::Const { arg } = u {
                            let terms = const_var_terms(st, self.usize(), "", arg);
                            xs.extend(terms.map(|(_, t)| t));
                            continue;
                        }
                        xs.push(self.image_within(st, at, u));
                        xs.push(self.model_image_within(st, at, u));
                        xs.push(self.model_fn_within(st, &walk.deeper(), at, u));
                        xs.push(self.layout(st, u));
                        xs.extend(self.exact_terms(st, u));
                    }
                    if !o.bounds.is_empty() {
                        let names = d.type_params.iter().map(|q| q.name);
                        let types: Vec<_> = names.zip(args.iter().cloned()).collect();
                        let asked = Asked::by(|note| {
                            for x in &o.bounds {
                                note(x);
                            }
                        });
                        let brought = self.type_terms(
                            st,
                            Walk {
                                read: &walk.deeper(),
                                at,
                            },
                            &types,
                            &d.type_params,
                            true,
                            &evidence_for(&d.type_params, &evidence.0),
                            &asked,
                        );
                        // the check of the declaration found each in its
                        // scope; an instance without the evidence has none
                        xs.extend(o.bounds.iter().map(|x| {
                            let found = lookup(&brought, x.as_str()).copied();
                            found.unwrap_or_else(|| {
                                mk::unrepresented(st, "a bound of a type with its own model")
                            })
                        }));
                    }
                    xs.push(mk::bound(st, 0));
                    let f = c(st, &o.r#fn, &[]);
                    let body = apps(st, f, xs);
                    let domain = match self.shape_within(st, at, t) {
                        Some(s) => mk::shape_ty(st, s),
                        None => self.image_within(st, at, t),
                    };
                    return mk::lam(st, domain, body);
                }
                // the model of a type met in its own fields is not composed
                if let Some(walk) =
                    walk.fields_of(ty, name, &self.types.places, || self.is_recursive(name))
                    && let Some(f) = self.composed_model(st, &walk, at, ty)
                {
                    return f;
                }
            }
            ref ty @ Ty::Tuple { .. } if walk.fuel > 0 => {
                if let Some(f) = self.composed_model(st, &walk.deeper(), at, ty) {
                    return f;
                }
            }
            _ => {}
        }
        let b0 = mk::bound(st, 0);
        let body = match self.model_within(st, at, t) {
            Some(r) => mk::model(st, b0, r),
            None => b0,
        };
        // the binder's domain is the snapshot type as a shape, so that the
        // model reads it (`KTm.shape?`)
        let domain = match self.shape_within(st, at, t) {
            Some(s) => mk::shape_ty(st, s),
            None => self.image_within(st, at, t),
        };
        mk::lam(st, domain, body)
    }

    /// Field types at a particular snapshot. Keep caller names free,
    /// including names that coincide with a dependent field binder.
    pub fn fields_at_snapshot(
        &self,
        st: &mut Store,
        t: &Ty,
        root: Tm,
    ) -> Option<Vec<(String, Ty)>> {
        match t {
            Ty::Named {
                name,
                args,
                indices,
                evidence,
            } => {
                let d = declared(&self.program.structs, name)?;
                let (es, scope) = (&evidence.0, FieldScope::Snapshot(root));
                self.fields_at(st, Walk::TOP, d, args, indices, es, scope)
            }
            Ty::Tuple { elems, .. } => Some(
                elems
                    .iter()
                    .enumerate()
                    .map(|(i, u)| {
                        let ty = u.map_free(st, 0, &mut |st, j, depth| {
                            if (j as usize) < i {
                                let name = (i - 1 - j as usize).to_string();
                                let part = self.part(st, &root, &RProj::Field(name));
                                super::terms::shift(st, part, depth)
                            } else {
                                mk::bound(st, j - i as u32 + depth)
                            }
                        });
                        (i.to_string(), ty)
                    })
                    .collect(),
            ),
            _ => None,
        }
    }

    /// The fields of a struct type. A field's type calls an earlier field
    /// `f` by [`field_name`].
    pub fn fields_of_named(&self, st: &mut Store, t: &Ty) -> Option<Vec<(String, Ty)>> {
        match t {
            Ty::Named {
                name,
                args,
                indices,
                evidence,
            } => {
                // nothing builds a foreign object, takes it apart or
                // reaches a part of it (`foreign.object.foreign`), nor of the
                // content of a cell (`cell.primitive`)
                let d = declared(&self.program.structs, name)
                    .filter(|d| !d.foreign && d.cell.is_none())?;
                let (es, named) = (&evidence.0, FieldScope::Named);
                self.fields_at(st, Walk::TOP, d, args, indices, es, named)
            }
            _ => None,
        }
    }

    /// The bound slots `slots` ([`Impls::bound_slots`]) with each after the
    /// slots of the applications whose dictionaries its trait's interface
    /// takes (`TraitDecl::super_dicts`), otherwise in order, so that each
    /// dictionary's type names only dictionaries before it
    /// (`Kernel.slotOrder`).
    fn slot_order(&self, slots: &[(Name, Bound)]) -> Vec<(Name, Bound)> {
        fn visit(
            k: &Kernel<'_>,
            slots: &[(Name, Bound)],
            at: usize,
            fuel: usize,
            out: &mut Vec<(Name, Bound)>,
        ) {
            let (key, b) = &slots[at];
            if out.iter().any(|(o, _)| o == key) {
                return;
            }
            if fuel > 0
                && let Some(t) = declared(&k.program.traits, &b.r#trait)
            {
                // a super-dictionary is the trait's first slot
                for n in &t.super_dicts {
                    if let Some(c) = slots.iter().position(|(_, c)| c.r#trait == n.r#trait) {
                        visit(k, slots, c, fuel - 1, out);
                    }
                }
            }
            if !out.iter().any(|(o, _)| o == key) {
                out.push((*key, b.clone()));
            }
        }
        let mut out = vec![];
        for at in 0..slots.len() {
            visit(self, slots, at, slots.len(), &mut out);
        }
        out
    }

    /// The logical variables of the type and const parameters in scope: the
    /// const ones first, since a bound may name one, in a type or an index;
    /// then those of every type parameter and its bounds' associated types;
    /// and then the bounds' dictionaries, whose types may name any of them
    /// (`Kernel.scopeContext`). What is asked in a context is asked with
    /// these before it. They are found once for a store and those over it.
    pub fn scope_context(&self, st: &mut Store) -> Rc<[(String, LogicalTy)]> {
        self.scope_with_levels(st).0
    }

    fn scope_with_levels(&self, st: &mut Store) -> (ScopeVariables, u32) {
        if let Some(kept) = &mut *self.context.borrow_mut()
            && (st.catch_up(&mut kept.lineage)
                || proverb_store::terms::keeps_all(&kept.lineage, &st.lineage()))
        {
            return (Rc::clone(&kept.variables), kept.level_params);
        }
        let (entries, level_params) = self.find_scope_context(st, &self.scope);
        let variables: Rc<[_]> = entries.into();
        *self.context.borrow_mut() = Some(ScopeContext {
            lineage: st.lineage(),
            variables: Rc::clone(&variables),
            level_params,
        });
        (variables, level_params)
    }

    /// Each free marked type introduces independent snapshot and model
    /// universes. Fixed associations are supplied by their bindings.
    fn level_vars(&self, st: &mut Store) -> Vec<String> {
        let mut vars: Vec<_> = self
            .scope
            .iter()
            .filter(|p| p.any_level)
            .map(|p| p.name.to_string())
            .collect();
        for a in &self.scope {
            // With no supertraits or open outputs, no bound can
            // contribute another level. Avoid constructing its evidence.
            if a.bounds.iter().all(|b| {
                declared(&self.program.traits, &b.r#trait)
                    .is_none_or(|t| t.supers.is_empty() && t.marked_assocs.is_empty())
            }) {
                continue;
            }
            let slots = self.impls().bound_slots(st, a);
            for (key, b) in self.slot_order(&slots) {
                if let Some(t) = declared(&self.program.traits, &b.r#trait) {
                    for n in &t.assocs {
                        if t.marked_assocs.contains(n) && !b.bindings.iter().any(|(x, _)| x == n) {
                            vars.push(assoc_name(&a.name, &key, n));
                        }
                    }
                }
            }
        }
        vars
    }

    pub(super) fn levels_ok(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        params: &[TyParam],
        args: &[Ty],
    ) -> bool {
        params
            .iter()
            .zip(args)
            .all(|(q, t)| q.r#const || self.type_level_ok(st, l, t, q.any_level))
    }

    pub(super) fn under_any(&self, binders: &[super::AnyBinder]) -> Kernel<'p> {
        self.scoped(super::any::in_any(&self.scope, binders))
    }

    pub(super) fn type_level_ok(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        t: &Ty,
        marked: bool,
    ) -> bool {
        // Both images of a parameter have the levels given by its
        // declaration. This also covers a trait's own receiver, before
        // all of its supertrait dictionaries have been constructed.
        if let Ty::Param { name } = t {
            return self
                .scope
                .iter()
                .find(|q| &q.name == name)
                .is_some_and(|q| !q.r#const && (marked || !q.any_level));
        }
        // A nested projection can be abstract without a variable of its
        // own in the telescope. Its declaration bounds both images.
        if matches!(t, Ty::Assoc { .. })
            && let Ty::Assoc {
                r#trait,
                name,
                args,
                ..
            } = self.norm_ty(st, t)
            && let Some(receiver @ Ty::Assoc { .. }) = args.first()
            && self.implements(st, receiver, &r#trait, &args[1..])
            && let Some(tr) = declared(&self.program.traits, &r#trait)
            && tr.assocs.contains(&name)
            && !tr.marked_assocs.contains(&name)
        {
            return true;
        }
        // A function pointer, and what holds one, has no snapshot type, so
        // no term is given for it. The same goes for a model that would name
        // one. A tuple, an array, a slice and a handle then answer for their
        // parts. The arguments of a declared type are checked where it is written.
        // Never discard a supplied image that fails to type.
        let snap = self.shape_of_ty(st, t).map(|s| s.as_type(st));
        let model = (self.model_of_ty(st, t))
            .filter(|m| snap.is_some() || !super::terms::any_unrepresented(st, *m));
        let parts = snap.is_some()
            || match t {
                Ty::FnPtr { .. } | Ty::ExternFn { .. } => true,
                Ty::Named { name, .. } => {
                    declared(&self.program.structs, name).is_some()
                        || declared(&self.program.enums, name).is_some()
                }
                Ty::Tuple { elems, .. } => {
                    elems.iter().all(|t| self.type_level_ok(st, l, t, marked))
                }
                Ty::Array { elem, .. } | Ty::Slice { elem } | Ty::Static { target: elem } => {
                    self.type_level_ok(st, l, elem, marked)
                }
                _ => false,
            };
        if !parts || (snap.is_none() && model.is_none()) {
            return parts;
        }
        // Check each supplied image in order, lowering the shared context once.
        self.under(st, l, |scope, ids, env| {
            for a in snap.into_iter().chain(model) {
                let lowered = interned(ids, env, scope, a)?;
                let level = env.sort_id_here(lowered)?;
                if !marked && level > 1 {
                    return Ok(false);
                }
            }
            Ok(true)
        })
        .unwrap_or(false)
    }

    /// The type of what the interface of `t` takes for the associated type
    /// `n`, where that is a term, such as the layout of the receiver, and
    /// not a type. It is under the binders before it: those of the
    /// receiver, the parameters and the associated types before `n`.
    fn term_binder(&self, st: &mut Store, t: &super::TraitDecl, n: &Name) -> Option<Tm> {
        let at = t.assocs.iter().position(|m| m == n)?;
        let mut skipped = 1 + t.params.len() + at;
        let mut interface = t.interface;
        while let View::Lam { domain, body } = st.tm_view(interface) {
            if skipped == 0 {
                return (!is_type_family(st, domain)).then_some(domain);
            }
            skipped -= 1;
            interface = body;
        }
        let View::Const { name, .. } = st.tm_view(interface) else {
            return None;
        };
        let name = st.name(name);
        let mut ty = declared(&self.program.inductives, name)
            .map(|i| &*i.r#type)
            .or_else(|| {
                (self.program.definitions.iter())
                    .find(|d| d.name == name)
                    .map(|d| &*d.r#type)
            })?;
        for _ in 0..skipped {
            let Term::Pi { body, .. } = ty else {
                return None;
            };
            ty = body;
        }
        match ty {
            Term::Pi { domain, .. } => {
                let domain = embed(st, domain);
                (!is_type_family(st, domain)).then_some(domain)
            }
            _ => None,
        }
    }

    /// The level of what is given for the associated type `n` of `t`. Where
    /// the interface takes a term, both images are terms of an ordinary
    /// type. That this is the type the interface asks for is checked where
    /// the interface is applied to them.
    pub(super) fn assoc_level_ok(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        t: &super::TraitDecl,
        n: &Name,
        u: &Ty,
    ) -> bool {
        if self.term_binder(st, t, n).is_none() {
            return self.type_level_ok(st, l, u, t.marked_assocs.contains(n));
        }
        let u = self.norm_ty(st, u);
        let snap = self.shape_of_ty(st, &u).map(|s| s.as_type(st));
        let model = self.model_of_ty(st, &u);
        snap.is_some()
            && (snap.into_iter().chain(model))
                .all(|a| self.type_of(st, l, &a).is_some_and(|(_, sort)| sort <= 1))
    }

    // An interface abstracts the model variables, in receiver, argument
    // and associated-type order. A witness instead abstracts the full
    // snapshot/model pairs of the implementation's declaration.
    pub(super) fn interface_at(
        &self,
        st: &mut Store,
        t: &super::TraitDecl,
        models: &[Tm],
        l: &[(String, LogicalTy)],
    ) -> Option<Tm> {
        if t.marked_params.is_empty() && t.marked_assocs.is_empty() {
            return Some(t.interface);
        }
        let marked = std::iter::once("Self")
            .chain(t.params.iter().map(|n| n.as_str()))
            .map(|x| t.marked_params.iter().any(|n| n == x))
            .chain(t.assocs.iter().map(|n| t.marked_assocs.contains(n)));
        let mut us = vec![];
        for (model, marked) in models.iter().zip(marked) {
            if marked {
                let u = if l.is_empty() && matches!(st.tm_view(*model), View::Var { .. }) {
                    self.type_level(st, *model)?
                } else {
                    self.sort_of(st, l, model)?
                };
                us.push(u);
            }
        }
        super::levels::instantiate(st, t.interface, &us)
    }

    /// The variables of `params`, which are all in scope. What their bounds
    /// say is read where the whole scope is known (`scopeContextOf`).
    fn find_scope_context(
        &self,
        st: &mut Store,
        params: &[TyParam],
    ) -> (Vec<(String, LogicalTy)>, u32) {
        let vars = self.level_vars(st);
        let levels = |st: &mut Store, x: &str| {
            let Some(i) = vars.iter().position(|v| v == x) else {
                return [1, 1];
            };
            [0, 1].map(|n| {
                st.level_param(2 * i as u32 + n)
                    .expect("level variable in scope")
            })
        };
        let mut out = vec![];
        for a in params.iter().filter(|a| a.r#const) {
            out.extend(const_var_context(st, self.usize(), &a.name));
        }
        let mut dicts = vec![];
        for a in params.iter().filter(|a| !a.r#const) {
            let us = levels(st, &a.name);
            out.extend(type_var_context(st, self.usize(), &a.name, us));
            let observer = storage_type(super::tree::var(&a.name));
            out.push((
                storage_name(&a.name),
                LogicalTy::Ty {
                    r#type: super::tree::id(st, &observer),
                },
            ));
            if a.byte_extent {
                use super::tree as tr;
                let nat = tr::c("Nat", &[]);
                for (key, ty) in [
                    (EXTENT[0], nat.clone()),
                    (EXTENT[1], tr::pi(tr::var(&a.name), nat.clone())),
                    (EXTENT[2], tr::pi(nat, super::TmTree::Sort { u: 0.into() })),
                ] {
                    out.push((
                        format!("{}::{key}", a.name),
                        LogicalTy::Ty {
                            r#type: tr::id(st, &ty),
                        },
                    ));
                }
            }
            let me = Ty::Param { name: a.name };
            let slots = self.impls().bound_slots(st, a);
            for (key, b) in self.slot_order(&slots) {
                let i = &b.r#trait;
                if let Some(t) = declared(&self.program.traits, i) {
                    let at = |_: &mut Store, c: &Bound| c.r#trait == b.r#trait && c.args == b.args;
                    let own = self.impls().brought_ev(st, a, &bound_evs(a), &mut { at });
                    // the index types of each associated type, logical
                    // values of their types' models, as the trait's
                    // interface takes them
                    let index_tys: Vec<Vec<Tm>> = t
                        .assocs
                        .iter()
                        .map(|n| {
                            self.impls()
                                .assoc_index_tys(st, t, n, &me, &b.args, own.as_ref())
                                .iter()
                                .map(|u| self.model_image(st, u))
                                .collect()
                        })
                        .collect();
                    let assocs: Vec<String> = t
                        .assocs
                        .iter()
                        .map(|n| assoc_name(&a.name, &key, n))
                        .collect();
                    let args: Vec<_> = b.args.iter().map(|u| self.model_image(st, u)).collect();
                    // at each associated type: its variables, or the
                    // model type of the type the bound binds it to
                    let images: Vec<_> = t
                        .assocs
                        .iter()
                        .zip(assocs.iter().zip(&index_tys))
                        .map(|(n, (x, as_))| match lookup(&b.bindings, n) {
                            // an indexed one's is a function of its
                            // indices, constant at the bound's type
                            Some(u) => {
                                let body = self.model_image(st, u);
                                as_.iter().rev().fold(body, |b, a| mk::lam(st, *a, b))
                            }
                            None => mk::var(st, &model_name(x)),
                        })
                        .collect();
                    // a supertrait's dictionary is the slot of that
                    // application among the parameter's bounds
                    let supers: Vec<_> = super_dicts_at(t, &me, &b.args)
                        .iter()
                        .map(|s| {
                            let slot = slots
                                .iter()
                                .find(|(_, o)| o.r#trait == s.r#trait && o.args == s.args)
                                .map_or(s.r#trait, |(k, _)| *k);
                            mk::var(st, &dict_name(&a.name, &slot))
                        })
                        .collect();
                    let model = mk::var(st, &model_name(&a.name));
                    let models: Vec<_> = std::iter::once(model).chain(args).chain(images).collect();
                    for (k, (as_, v)) in index_tys.iter().zip(&assocs).enumerate() {
                        // one that the interface takes a term for is a
                        // variable of that term's type, not a type
                        if let Some(ty) = self.term_binder(st, t, &t.assocs[k]) {
                            let before = &models[..1 + t.params.len() + k];
                            let r#type = (before.iter().rev())
                                .fold(ty, |ty, m| super::terms::instantiate(st, ty, *m));
                            for x in [v.clone(), model_name(v)] {
                                out.push((x, LogicalTy::Ty { r#type }));
                            }
                            continue;
                        }
                        let us = levels(st, v);
                        if as_.is_empty() {
                            out.extend(type_var_context(st, self.usize(), v, us));
                        } else {
                            out.extend(indexed_var_context(st, self.usize(), v, as_, us));
                        }
                    }
                    dicts.push((dict_name(&a.name, &key), t, models, supers));
                }
            }
        }
        for (name, t, models, supers) in dicts {
            let interface = if !t.marked_params.is_empty() || !t.marked_assocs.is_empty() {
                // All type variables precede dictionaries. Infer the levels
                // under that prefix rather than asking for this same scope.
                let prefix = self.scoped(self.scope.clone());
                *prefix.context.borrow_mut() = Some(ScopeContext {
                    lineage: st.lineage(),
                    variables: out.clone().into(),
                    level_params: 2 * vars.len() as u32,
                });
                prefix
                    .interface_at(st, t, &models, &[])
                    .unwrap_or_else(|| mk::unrepresented(st, "invalid interface levels"))
            } else {
                t.interface
            };
            let ty = apply_interface(st, interface, models.into_iter().chain(supers).collect());
            out.push((name, LogicalTy::Ty { r#type: ty }));
        }
        (out, 2 * vars.len() as u32)
    }

    fn with_env<T>(
        &self,
        st: &mut Store,
        f: impl FnOnce(&mut CheckedLogicEnv) -> Result<T, String>,
    ) -> Result<T, String> {
        match &mut *self.env.borrow_mut() {
            Ok(env) => env.with_store(st, f),
            Err(e) => Err(e.why.clone()),
        }
    }

    /// The type of the recursor `rec` at the universe `u`
    /// ([`super::snaps::recursor_type`]).
    pub fn recursor_type(&self, st: &mut Store, rec: &str, u: u32) -> Result<Tm, String> {
        match &mut *self.env.borrow_mut() {
            Ok(env) => super::snaps::recursor_type(st, env, rec, u),
            Err(e) => Err(e.why.clone()),
        }
    }

    /// The level parameters of the inductive type `name`.
    pub fn level_params_of(&self, name: &str) -> u32 {
        match &*self.env.borrow() {
            Ok(env) => env.level_params_of(name),
            Err(_) => 0,
        }
    }

    /// Whether `t` mentions a variable of `l` whose type the logic does not
    /// represent, such as a value of a type that contains itself. Such a
    /// variable is not bound, and nothing about it can be proved.
    pub fn mentions_unrepresented(&self, st: &mut Store, l: &[(String, LogicalTy)], t: Tm) -> bool {
        let names = self.under(st, l, |scope, _, _| Ok(scope.names.to_vec()));
        names.is_ok_and(|names| {
            t.any_var(st, &|x| {
                l.iter().any(|(y, _)| y == x) && !names.iter().any(|y| y == x)
            })
        })
    }

    /// Run `f` with the proof kernel's kept telescope set to the scope's
    /// context then `l`, lowered (`Kernel.telescope`): `f` is given that
    /// context and the names bound, to lower its terms under, and what was
    /// lowered there before. The prefix
    /// shared with the last context is neither lowered nor checked again. A
    /// second context is kept beside it, for a search that asks about two
    /// versions of one scope in turn: the one that shares more is taken.
    fn under<T>(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        f: impl FnOnce(&Scope, &mut Ids, &mut CheckedLogicEnv) -> Result<T, String>,
    ) -> Result<T, String> {
        let program = self.program;
        let (scope, levels) = self.scope_with_levels(st);
        let arity = self.definition_levels + levels;
        let marks = self.marks(l);
        let mut tele = self.tele.borrow_mut();
        let tele = &mut *tele;
        let caught_up = st.catch_up(&mut tele.lineage);
        // an entry made in a store that is gone names other terms now
        if !caught_up && !proverb_store::terms::keeps_all(&tele.lineage, &st.lineage()) {
            *tele = Telescope::default();
        }
        let full = tele.full.entries().iter().zip(&*scope);
        let mut p = full.take_while(|(a, b)| a == b).count();
        if p == scope.len() {
            p += tele.full.shared(p, l, &marks);
        }
        let keep = tele.before.get(p).copied().unwrap_or(tele.names.len());
        tele.cut(p, keep);
        if p > scope.len() {
            tele.full.mark(scope.len(), &marks);
        }
        if !caught_up {
            let lineage = st.lineage();
            if !proverb_store::terms::grown(&tele.lineage, &lineage) {
                // what the store's new lineage keeps of the old keeps its id
                let kept = proverb_store::terms::kept(&tele.lineage, &lineage);
                let memo = Memo::default();
                for (_, ids) in &mut tele.ids {
                    (ids.taken).retain(|t, id| t.0.reach().within(kept) && id.reach().within(kept));
                    ids.memo = memo.beside();
                }
            }
            tele.lineage = lineage;
        }
        let types = program.types();
        let mut bad = false;
        let result = self.with_env(st, |env| {
            env.keep_telescope(keep, arity)?;
            for at in p..scope.len() + l.len() {
                let ((x, a), mark) = match at.checked_sub(scope.len()) {
                    None => (&scope[at], 0),
                    Some(i) => (&l[i], marks.at(i)),
                };
                // an entry is lowered under those before it, as `telescope`
                let (scope, ids) = tele.scope(types);
                let entry = env.in_store(|st| {
                    let ty = lower_ty_id(st, &scope, &mut ids.memo, a).ok()?;
                    let value = match a {
                        LogicalTy::Defined { value, .. } => {
                            lower_id(st, &scope, &mut ids.memo, *value).ok()
                        }
                        _ => None,
                    };
                    Some((ty, value))
                });
                tele.push(x, a, mark);
                if let Some((ty, value)) = entry {
                    match env.bind_stored(ty, value) {
                        Ok(variable) => {
                            tele.names.push(x.clone());
                            tele.vars.push(variable);
                        }
                        Err(why) => {
                            bad = true;
                            return Err(why);
                        }
                    }
                }
            }
            // the variables just bound are terms of the store as it is now
            let same = env.store().catch_up(&mut tele.lineage);
            assert!(same, "the store worked in is the one just looked at");
            let (scope, ids) = tele.scope(types);
            f(&scope, ids, env)
        });
        if bad {
            // forget the context: the kernel kept only part of it
            tele.cut(p, keep);
            let _ = self.with_env(st, |env| env.set_telescope(keep, &[]));
        }
        result
    }

    /// The first entry of `l` the kernel cannot take into its context
    /// after the ones before it, with why; `None` when `l` is well formed.
    /// The prefixes are tried only once the whole context fails.
    pub fn context_error(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
    ) -> Option<(String, String)> {
        self.under(st, l, |_, _, _| Ok(())).err()?;
        (0..l.len()).find_map(|i| {
            self.under(st, &l[..=i], |_, _, _| Ok(()))
                .err()
                .map(|why| (l[i].0.clone(), why))
        })
    }

    /// `L |- t : A`, by the kernel.
    pub fn check(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        t: &Tm,
        a: &LogicalTy,
    ) -> Result<(), String> {
        self.under(st, l, |scope, ids, env| {
            let term = interned(ids, env, scope, *t)?;
            let ty = interned_ty(ids, env, scope, a)?;
            env.check_ids_here(term, ty)
        })
    }

    /// Two logical types are equal: permission types of one name whose
    /// indices the kernel converts pairwise, other types where the kernel
    /// converts one to the other.
    pub fn convertible(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        a: &LogicalTy,
        b: &LogicalTy,
    ) -> Result<(), String> {
        self.under(st, l, |scope, ids, env| {
            let a = interned_ty(ids, env, scope, a)?;
            let b = interned_ty(ids, env, scope, b)?;
            if env.equal_types_here(a, b)? {
                Ok(())
            } else {
                Err("inferred and claimed types differ".into())
            }
        })
    }

    // -- `Logic` ----------------------------------------------------------

    /// Does a value of this logical type prove a proposition in this context?
    pub fn proof_type(&self, st: &mut Store, l: &[(String, LogicalTy)], a: &LogicalTy) -> bool {
        let LogicalTy::Ty { r#type } = a else {
            return false;
        };
        let prop = LogicalTy::Ty {
            r#type: mk::sort(st, 0),
        };
        self.has_type(st, l, r#type, &prop)
    }

    pub fn has_type(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        t: &Tm,
        a: &LogicalTy,
    ) -> bool {
        self.check(st, l, t, a).is_ok()
    }

    /// [`Self::has_type`], as a judgement [made in `l`](Self::within).
    pub(super) fn has_type_in(&self, st: &mut Store, l: &Logic, t: &Tm, a: &LogicalTy) -> bool {
        let _within = self.within(l);
        self.has_type(st, l, t, a)
    }

    pub fn conv(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        a: &LogicalTy,
        b: &LogicalTy,
    ) -> bool {
        self.convertible(st, l, a, b).is_ok()
    }

    /// The first of `candidates` the kernel converts to `t`, under `l`
    /// lowered once. All of them are known to have a type under `l`, and are
    /// not checked again: the answer is a hint for a proof, which is checked.
    pub fn first_same(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        t: &Tm,
        candidates: &[&Tm],
    ) -> Option<usize> {
        if let Some(i) = candidates.iter().position(|u| *u == t) {
            return Some(i);
        }
        self.under(st, l, |scope, ids, env| {
            let t = interned(ids, env, scope, *t)?;
            // a candidate the kernel does not represent is left out, by index
            let (index, us): (Vec<usize>, Vec<_>) = candidates
                .iter()
                .enumerate()
                .filter_map(|(i, u)| Some((i, interned(ids, env, scope, **u).ok()?)))
                .unzip();
            Ok(env.first_known_equal_here(t, &us)?.map(|j| index[j]))
        })
        .ok()?
    }

    /// Two logical terms the kernel converts to each other.
    pub fn same(&self, st: &mut Store, l: &[(String, LogicalTy)], t: &Tm, u: &Tm) -> bool {
        if t == u {
            return true;
        }
        self.under(st, l, |scope, ids, env| {
            let t = interned(ids, env, scope, *t)?;
            let u = interned(ids, env, scope, *u)?;
            env.equal_ids_here(t, u)
        })
        .unwrap_or(false)
    }

    /// Which of `us` [`Self::same`] finds equal to `t`, under `l` compared
    /// with the last context once for all of them.
    pub fn same_each(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        t: Tm,
        us: &[Tm],
    ) -> Vec<bool> {
        let written = || us.iter().map(|u| *u == t).collect();
        if us.iter().all(|u| *u == t) {
            return written();
        }
        self.under(st, l, |scope, ids, env| {
            let lowered = interned(ids, env, scope, t)?;
            let mut same = |u: Tm| {
                let u = interned(ids, env, scope, u)?;
                env.equal_ids_here(lowered, u)
            };
            Ok(us
                .iter()
                .map(|u| *u == t || same(*u).unwrap_or(false))
                .collect())
        })
        .unwrap_or_else(|_| written())
    }

    /// `t` with its head reduced by beta, let, iota and primitive steps,
    /// unfolding no named definition; `None` when the kernel does not
    /// represent it or it is already in that form. Case analysis on a known
    /// variant is its arm also where it is a definition
    /// ([`super::snaps::Eliminator`]). A proof-search
    /// convenience: a proof of the result is checked against `t`.
    pub fn reduce_head(&self, st: &mut Store, l: &[(String, LogicalTy)], t: &Tm) -> Option<Tm> {
        self.under(st, l, |scope, ids, env| {
            let lowered = interned(ids, env, scope, *t)?;
            let w = env.whnf_opaque_id_here(lowered)?;
            let w = at_known_variant(env, w)?;
            Ok((w != lowered).then(|| written(env, scope, w)))
        })
        .ok()?
    }

    /// `t` as the kernel reads it, written back: a tuple's model as the
    /// tuple of its components' models, a type parameter's model as its
    /// model function applied (`core.model`). `None` when the kernel does
    /// not represent it. A proof-search convenience: it states a term the
    /// way the facts in scope state it.
    pub fn as_read(&self, st: &mut Store, l: &[(String, LogicalTy)], t: &Tm) -> Option<Tm> {
        self.under(st, l, |scope, ids, env| {
            let lowered = interned(ids, env, scope, *t)?;
            Ok(written(env, scope, lowered))
        })
        .ok()
    }

    /// Search can try a single unfolding at a saturated transparent
    /// predicate. This hint never establishes a judgment.
    pub fn transparent_predicate(&self, st: &mut Store, name: &str, arity: usize) -> bool {
        self.with_env(st, |env| Ok(env.transparent_predicate(name, arity)))
            .unwrap_or(false)
    }

    /// The type of the definition `name`: for a lemma, what it states.
    /// `None` when there is no such definition. It tells proof search which
    /// lemmas it may write, and establishes no judgment.
    pub fn statement(&self, st: &mut Store, name: &str) -> Option<Tm> {
        self.with_env(st, |env| Ok(env.statement(name)))
            .ok()?
            .map(Tm::from)
    }

    /// `t`, the definition `name` applied, with `name` unfolded once and
    /// its head then reduced as [`Self::reduce_head`] does: proof search
    /// reads a library definition through its body so. `None` when the
    /// kernel does not represent it or `name` is not a definition.
    pub fn unfold_head(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        t: &Tm,
        name: &str,
    ) -> Option<Tm> {
        self.under(st, l, |scope, ids, env| {
            let lowered = interned(ids, env, scope, *t)?;
            let w = env.whnf_unfolding_id_here(lowered, name)?;
            let w = at_known_variant(env, w)?;
            Ok(written(env, scope, w))
        })
        .ok()
    }

    /// Whether the definition `name` is an `open` logic fn, whose calls
    /// proof search reads through its body (`logic.fn.open`).
    pub fn is_open(&self, name: &str) -> bool {
        (self.open)
            .get_or_init(|| self.program.open.iter().cloned().collect())
            .contains(name)
    }

    /// The body of the definition `name`, with its parameters bound, for
    /// proof search to put in the place of a call; `None` where it has none
    /// to see.
    pub fn body(&self, st: &mut Store, name: &str) -> Option<Tm> {
        self.with_env(st, |env| {
            let value = env.transparent_value(name).ok_or("no body to see")?;
            Ok(env.in_store(|st| embed_named_id(st, value, &[])))
        })
        .ok()
    }

    /// `t` as the kernel spells it, snapshot types as their runtime models.
    pub fn lowered(&self, st: &mut Store, l: &[(String, LogicalTy)], t: Tm) -> Option<Tm> {
        self.under(st, l, |scope, ids, env| {
            let lowered = interned(ids, env, scope, t)?;
            Ok(written(env, scope, lowered))
        })
        .ok()
    }

    /// The type `A` of `t` under `l`, and the universe `A` is in
    /// (`t : A : Sort w`); `None` when the kernel does not type `t`.
    pub fn type_of(&self, st: &mut Store, l: &[(String, LogicalTy)], t: &Tm) -> Option<(Tm, u32)> {
        self.typed(st, l, t, CheckedLogicEnv::infer_sort_id_here)
    }

    /// [`Self::type_of`] of a part of `l`, or of another term that was
    /// checked under `l`. It is not checked again, so the answer means
    /// nothing for a term that has no type.
    pub fn known_type_of(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        t: &Tm,
    ) -> Option<(Tm, u32)> {
        self.typed(st, l, t, CheckedLogicEnv::known_sort_id_here)
    }

    fn typed(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        t: &Tm,
        read: impl FnOnce(&mut CheckedLogicEnv, Id) -> Result<(Id, u32), String>,
    ) -> Option<(Tm, u32)> {
        self.under(st, l, |scope, ids, env| {
            let lowered = interned(ids, env, scope, *t)?;
            let (a, w) = read(env, lowered)?;
            Ok((written(env, scope, a), w))
        })
        .ok()
    }

    /// The weak head normal form of `t` under `l`, named definitions
    /// unfolded; `None` when the kernel does not type `t`. A proof-building
    /// convenience: what is built from it is checked when admitted.
    pub fn whnf(&self, st: &mut Store, l: &[(String, LogicalTy)], t: &Tm) -> Option<Tm> {
        self.under(st, l, |scope, ids, env| {
            let lowered = interned(ids, env, scope, *t)?;
            let w = env.whnf_id_here(lowered)?;
            Ok(written(env, scope, w))
        })
        .ok()
    }

    /// The universe the type `t` is in, under `l`; `None` when the kernel
    /// does not take it as a type.
    pub fn sort_of(&self, st: &mut Store, l: &[(String, LogicalTy)], t: &Tm) -> Option<u32> {
        self.under(st, l, |scope, ids, env| {
            let lowered = interned(ids, env, scope, *t)?;
            env.sort_id_here(lowered)
        })
        .ok()
    }

    /// `w`, a value of the type `motive` states with `z := a`, cast along
    /// `h : a = b` (at `A`, in the universe `w_univ`) to that type with
    /// `z := b`: `Eq.rec A a (fun z _ => motive) w b h`
    /// (`logic.transport`). `z` and `hz` are names fresh in `l`, which
    /// `motive` may mention as the varying end and its equation. An error
    /// when the kernel does not represent the parts.
    #[allow(clippy::too_many_arguments)]
    pub fn cast(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        (a_ty, w_univ): (Tm, u32),
        (a, b, h): (Tm, Tm, Tm),
        (z, hz): (&str, &str),
        motive: &LogicalTy,
        w: Tm,
    ) -> Result<Tm, String> {
        let zv = mk::var(st, z);
        let at_z = {
            let e = c(st, "Eq", &[w_univ]);
            apps(st, e, [a_ty, a, zv])
        };
        // the motive's body, lowered under `l`, then `z`, then `hz`, and
        // written under binders for those two
        let mut inner = l.to_vec();
        inner.push((z.to_string(), LogicalTy::Ty { r#type: a_ty }));
        inner.push((hz.to_string(), LogicalTy::Ty { r#type: at_z }));
        let (body, u) = self.under(st, &inner, |scope, ids, env| {
            let body = interned_ty(ids, env, scope, motive)?;
            let u = env.sort_id_here(body)?;
            Ok((Tm::from(env.bind_here(body, 2)?), u))
        })?;
        self.under(st, l, |scope, ids, env| {
            let mut low = |t: Tm| interned(ids, env, scope, t).map(Tm::from);
            let [a_ty, a, b, h, w] = [low(a_ty)?, low(a)?, low(b)?, low(h)?, low(w)?];
            Ok(env.in_store(|st| {
                let eq_z = {
                    let e = c(st, "Eq", &[w_univ]);
                    let z = mk::bound(st, 0);
                    apps(st, e, [a_ty, a, z])
                };
                let motive = mk::lam(st, eq_z, body);
                let motive = mk::lam(st, a_ty, motive);
                let rec = c(st, "Eq.rec", &[u, w_univ]);
                let term = apps(st, rec, [a_ty, a, motive, w, b, h]);
                embed_named_id(st, term.0, scope.names)
            }))
        })
    }

    pub fn snap(&self, st: &mut Store, t: &Ty) -> LogicalTy {
        match self.shape_of_ty(st, t) {
            Some(s) => LogicalTy::Snap { s },
            None => LogicalTy::None,
        }
    }

    /// What the instantiation `s` puts in for the variables `asked` for:
    /// those of its type parameters, then its own.
    fn terms_of(
        &self,
        st: &mut Store,
        s: &Inst,
        asked: impl FnOnce(&Store) -> Asked,
    ) -> Vec<(String, Tm)> {
        if s.types.is_empty() {
            // Its own are there already.
            return s.terms.clone();
        }
        let asked = asked(st);
        let of_types = |x: &String| s.types.iter().any(|(a, _)| is_of(x, a));
        let names: Vec<String> = asked
            .names
            .borrow()
            .iter()
            .filter(|x| of_types(x))
            .cloned()
            .collect();
        let mut terms = self.terms_of_types(st, s, names);
        terms.extend(s.terms.iter().filter(|(x, _)| asked.has(x)).cloned());
        terms
    }

    /// The terms of the variables `names` of the type parameters that `s`
    /// instantiates, each found once for its type arguments.
    fn terms_of_types(&self, st: &mut Store, s: &Inst, names: Vec<String>) -> Vec<(String, Tm)> {
        if names.is_empty() {
            return vec![];
        }
        let hash = crate::intern::hash_of(&(&s.types, &s.params));
        let closed = s.types.iter().all(|(_, t)| t.is_closed())
            && s.evidence.iter().flat_map(|(_, es)| es).all(Ev::is_closed);
        let known = self.types.about(closed);
        let same = |(types, params, evidence): &TypeArgs| {
            exactly(|| *types == s.types && *params == s.params && *evidence == s.evidence)
        };
        let (mut terms, mut missing) = (vec![], vec![]);
        {
            let mut known = known.borrow_mut();
            let found = known.within(st).args.get(hash, same);
            for x in names {
                match found.and_then(|f| lookup(f, &x)) {
                    Some(t) => terms.extend(t.map(|t| (x, t))),
                    None => missing.push(x),
                }
            }
        }
        if missing.is_empty() {
            return terms;
        }
        let asked = Asked {
            names: RefCell::new(missing),
        };
        let new = {
            let (types, params, evs) = (&s.types, &s.params, &s.evidence);
            self.type_terms(st, Walk::TOP, types, params, true, evs, &asked)
        };
        let rows = (asked.names.into_inner().into_iter()).map(|x| {
            let t = lookup(&new, &x).copied();
            (x, t)
        });
        let mut known = known.borrow_mut();
        let args = &mut known.within(st).args;
        match args.get_mut(hash, same) {
            Some(found) => found.extend(rows),
            None => {
                let question = (s.types.clone(), s.params.clone(), s.evidence.clone());
                args.put(hash, question, rows.collect());
            }
        }
        terms.extend(new);
        terms
    }

    fn argument_levels(&self, st: &mut Store, params: &[TyParam], s: &[(String, Tm)]) -> Vec<u32> {
        let mut us = Vec::new();
        if !params.iter().any(|p| p.any_level || !p.bounds.is_empty()) {
            return us;
        }
        for n in self.scoped(params.to_vec()).level_vars(st) {
            for name in [n.clone(), model_name(&n)] {
                us.push(
                    s.iter()
                        .find(|(n, _)| *n == name)
                        .and_then(|(_, t)| self.type_level(st, *t))
                        .unwrap_or(1),
                );
            }
        }
        us
    }

    pub fn subst(&self, st: &mut Store, s: &Inst, a: &LogicalTy) -> LogicalTy {
        let terms = self.terms_of(st, s, |st| {
            Asked::by(|note| {
                a.any_var(st, note);
            })
        });
        self.subst_logical(st, &s.params, &terms, a)
    }

    fn subst_logical(
        &self,
        st: &mut Store,
        params: &[TyParam],
        terms: &[(String, Tm)],
        a: &LogicalTy,
    ) -> LogicalTy {
        let levels = self.argument_levels(st, params, terms);
        a.subst_at(st, terms, &levels)
    }

    /// Build one simultaneous substitution in the store. In particular
    /// a value substituted for a type argument cannot itself be rewritten
    /// by a value argument of the same call. Preserve the lookup order of
    /// `terms_of` without copying its strings into a temporary vector.
    pub fn subst_tm(&self, st: &mut Store, s: &Inst, t: &Tm) -> Tm {
        let terms = self.terms_of_tm(st, s, t);
        t.subst(st, &terms)
    }

    fn terms_of_tm(&self, st: &mut Store, s: &Inst, t: &Tm) -> Vec<(String, Tm)> {
        self.terms_of(st, s, |st| {
            Asked::by(|note| {
                t.any_var(st, note);
            })
        })
    }

    /// The proposition `t` under `s`, as a caller states it that knows the
    /// variables of `given` only by those terms, at the levels that `s` has.
    /// Evidence for a bound on one of them is known by its type alone, so a
    /// variable stands for it ([`PublicTm::evidence`]).
    pub fn public_tm(
        &self,
        st: &mut Store,
        s: &Inst,
        t: &Tm,
        given: &[(String, Tm)],
    ) -> Option<PublicTm> {
        let concrete = self.terms_of_tm(st, s, t);
        let levels = self.argument_levels(st, &s.params, &concrete);
        let mut terms = concrete.clone();
        for (x, v) in &mut terms {
            if let Some((_, u)) = given.iter().find(|(n, _)| n == x) {
                *v = *u;
            }
        }
        let mut evidence = vec![];
        let (scope, _) = self.scoped(s.params.clone()).scope_with_levels(st);
        for (x, ty) in scope.iter() {
            let LogicalTy::Ty { r#type } = ty else {
                continue;
            };
            let Some(at) = terms.iter().position(|(n, _)| n == x) else {
                continue;
            };
            if given.iter().any(|(n, _)| n == x) {
                continue;
            }
            // `terms` has what `t` mentions, and the type can mention more
            let mut all = self.terms_of_tm(st, s, r#type);
            let ty = super::levels::instantiate(st, *r#type, &levels)?;
            let was = ty.subst(st, &all);
            for (n, v) in &mut all {
                if let Some((_, u)) = given.iter().chain(&terms).find(|(m, _)| m == n) {
                    *v = *u;
                }
            }
            let is = ty.subst(st, &all);
            if is != was {
                let value = terms[at].1;
                let name = evidence_name(value, is);
                terms[at].1 = super::terms::mk::var(st, &name);
                evidence.push((name, value, is));
            }
        }
        let t = super::levels::instantiate(st, *t, &levels)?;
        Some(PublicTm {
            prop: t.subst(st, &terms),
            evidence,
        })
    }

    /// A bound under an instantiation: its arguments and its logical
    /// indices, which may name the callee's logical parameters
    /// (`Logic.substBound`).
    pub fn subst_bound(&self, st: &mut Store, s: &Inst, b: &Bound) -> Bound {
        Bound {
            r#trait: b.r#trait,
            args: b.args.iter().map(|t| self.subst_ty(st, s, t)).collect(),
            indices: b.indices.iter().map(|t| self.subst_tm(st, s, t)).collect(),
            bindings: b
                .bindings
                .iter()
                .map(|(n, t)| (*n, self.subst_ty(st, s, t)))
                .collect(),
        }
    }

    /// A type under an instantiation, substitution carrying evidence
    /// (`Logic.substTy`, `core.check.evidence`): each projection of one of
    /// its parameters first takes the evidence of the bound it projects
    /// from, which then becomes the evidence the instantiation gives.
    pub fn subst_ty(&self, st: &mut Store, s: &Inst, t: &Ty) -> Ty {
        // A type parameter has neither indices nor evidence. Its
        // replacement belongs to the caller and must stay untouched.
        if matches!(t, Ty::Param { .. }) {
            return t.subst_types(&s.types);
        }
        let asked = |st: &Store| {
            Asked::by(|note| {
                t.any_term_var(st, note);
            })
        };
        let terms = self.terms_of(st, s, asked);
        let impls = self.impls();
        let u = impls
            .annotate_ev(
                st,
                &mut |st, u| impls.under(&s.params).norm_ty(st, u),
                &s.params,
                &s.evidence,
                t,
            )
            .map_ev(st, &mut |st, e| {
                impls
                    .subst_ev(st, &s.types, &s.terms, &s.evidence, &s.params, e)
                    .unwrap_or_else(|| e.clone())
            });
        let levels = self.argument_levels(st, &s.params, &terms);
        u.subst_at(st, &s.types, &terms, &levels)
    }

    pub fn mentions_final(&self, st: &mut Store, a: &LogicalTy) -> bool {
        a.any_var(st, &is_final)
    }

    /// Two runtime types equal up to conversion of the logical parts in
    /// them, under `l` (`Kernel.convTyIn`): the same shape, with indices
    /// the same term. A logical component that is not written alike is
    /// compared through the types' snapshots, which bind each dependent
    /// tuple's earlier elements as the kernel does
    /// (`types.tuple.dependent`). Types already equal after
    /// [`Kernel::norm_ty`] are not walked.
    ///
    /// As parts of another type, other than of a tuple type, they are equal
    /// only if their exact types are (`core.type.exact`): the parts of two
    /// tuple types name the same parts before them, and two types of the
    /// logic are one to the kernel, where a snapshot need not show either.
    pub fn conv_ty(&self, st: &mut Store, l: &[(String, LogicalTy)], t: &Ty, u: &Ty) -> bool {
        let t = self.norm_ty(st, t);
        let u = self.norm_ty(st, u);
        if t == u {
            return true;
        }
        let mut logical = false;
        if !self.same_skeleton(st, l, &t, &u, false, &mut logical) {
            return false;
        }
        if !logical {
            return true;
        }
        let a = self.snap(st, &t);
        let b = self.snap(st, &u);
        self.conv(st, l, &a, &b)
    }

    /// `t` and `u` alike but for their logical components, which set
    /// `logical` where they differ. An index is the same term under `l`. A
    /// tuple's element may name the earlier ones, which are variables of
    /// their snapshot types to it. `part` says that they are parts of a type
    /// that is no tuple type.
    fn same_skeleton(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        t: &Ty,
        u: &Ty,
        part: bool,
        logical: &mut bool,
    ) -> bool {
        match (t, u) {
            (Ty::Ptr { target: t }, Ty::Ptr { target: u })
            | (Ty::Static { target: t }, Ty::Static { target: u })
            | (Ty::Slice { elem: t }, Ty::Slice { elem: u }) => {
                self.same_skeleton(st, l, t, u, true, logical)
            }
            (Ty::Array { elem: t, len: n }, Ty::Array { elem: u, len: m }) => {
                n == m && self.same_skeleton(st, l, t, u, true, logical)
            }
            (
                Ty::Tuple {
                    elems: ts,
                    proofs: ps,
                },
                Ty::Tuple {
                    elems: us,
                    proofs: qs,
                },
            ) => {
                if ps != qs || ts.len() != us.len() {
                    return false;
                }
                if part && parts_named(self, st, 0, ts, ps) != parts_named(self, st, 0, us, qs) {
                    return false;
                }
                // numbered on from the variables in scope, so a tuple
                // inside has others
                let name = |k: usize| format!("({})", l.len() + k);
                let mut under = l.to_vec();
                for i in 0..ts.len() {
                    let t = Ty::tuple_element_named(st, ts, i, &name);
                    let u = Ty::tuple_element_named(st, us, i, &name);
                    if !self.same_skeleton(st, &under, &t, &u, part, logical) {
                        return false;
                    }
                    let snap = self.snap(st, &t);
                    under.push((name(i), snap));
                }
                true
            }
            (
                Ty::Named {
                    name: n,
                    args: ts,
                    indices: is,
                    ..
                },
                Ty::Named {
                    name: m,
                    args: us,
                    indices: js,
                    ..
                },
            ) => {
                n == m
                    && ts.len() == us.len()
                    && is.len() == js.len()
                    && ts
                        .iter()
                        .zip(us)
                        .all(|(t, u)| self.same_skeleton(st, l, t, u, true, logical))
                    && is.iter().zip(js).all(|(a, b)| self.same(st, l, a, b))
            }
            (Ty::Logical { ty: a, form: f }, Ty::Logical { ty: b, form: g }) => {
                if part {
                    return self.conv(st, l, a, b) && self.same_form(st, l, f, g);
                }
                if a != b {
                    *logical = true;
                }
                true
            }
            _ => t == u,
        }
    }

    /// Two types of the logic, one to the kernel, have one form
    /// (`core.type.logical`).
    fn same_form(&self, st: &mut Store, l: &[(String, LogicalTy)], f: &Form, g: &Form) -> bool {
        match (f, g) {
            (Form::Plain, Form::Plain) => true,
            (Form::Snap { ty: t }, Form::Snap { ty: u })
            | (Form::Model { ty: t }, Form::Model { ty: u })
            | (Form::Itself { ty: t }, Form::Itself { ty: u }) => {
                self.same_skeleton(st, l, t, u, true, &mut false)
            }
            (Form::Parts { forms: fs }, Form::Parts { forms: gs }) => {
                fs.len() == gs.len() && fs.iter().zip(gs).all(|(f, g)| self.same_form(st, l, f, g))
            }
            _ => false,
        }
    }

    /// The snapshot of the scalar constant `k`, built the first time `st`
    /// asks for it ([`Constants`]).
    fn scalar(&self, st: &mut Store, k: Scalar) -> Tm {
        let mut known = self.constants.borrow_mut();
        *known.of(st).ids.entry(k).or_insert_with(|| match k {
            Scalar::Int {
                value,
                width,
                signed,
            } => int_const(st, value, width, signed),
            Scalar::Char(scalar) => {
                super::tree::id(st, &super::tree::char_const(u128::from(scalar)))
            }
        })
    }

    /// The type of a `char`'s snapshot, built the first time `st` asks for
    /// it: the search asks at every scalar of every scope it reads.
    pub fn char_ty(&self, st: &mut Store) -> Tm {
        let mut known = self.constants.borrow_mut();
        *(known.of(st).char_ty).get_or_insert_with(|| super::tree::id(st, &super::tree::char_ty()))
    }

    /// [`super::check::result_value`] of the function `op`, declared as
    /// `sig`, built the first time `st` asks for it.
    pub(super) fn result_value(
        &self,
        st: &mut Store,
        op: &str,
        sig: &super::FnSig,
        r: &Ty,
    ) -> Option<Tm> {
        sig.intrinsic?;
        let mut known = self.constants.borrow_mut();
        let results = &mut known.of(st).results;
        let known = results
            .get(op)
            .and_then(|of| exactly(|| of.iter().find(|(ty, _)| ty == r)));
        if let Some((_, value)) = known {
            return *value;
        }
        let value = super::check::result_value(st, sig, r);
        let of_op = results.entry(op.to_string()).or_default();
        of_op.push((r.clone(), value));
        value
    }

    pub fn const_(&self, st: &mut Store, k: &Const) -> Tm {
        match k {
            Const::Int {
                value,
                width,
                signed,
                ..
            } => self.scalar(
                st,
                Scalar::Int {
                    value: *value,
                    width: *width,
                    signed: *signed,
                },
            ),
            Const::Bool { value } => c(st, if *value { "Bool.true" } else { "Bool.false" }, &[]),
            // A scalar constant carries a closed proof of both bounds.
            Const::Char { scalar } => self.scalar(st, Scalar::Char(*scalar)),
            Const::Unit => c(st, "PUnit.unit", &[1]),
            Const::Str { value } => {
                // The snapshot is indexed by byte length, independent of
                // how many Unicode scalar values the spelling contains.
                let e = int_ty(st, 8, false);
                let bytes = Elems::ordinary(e);
                let range = text_range(st, self.usize());
                let nil = c(st, "List.Nil", &[1]);
                let mut xs = app(st, nil, e);
                let cons = c(st, "List.Cons", &[1]);
                for b in value.bytes().rev() {
                    let byte = Scalar::Int {
                        value: Integer::new(false, b.into()).expect("a byte fits"),
                        width: 8,
                        signed: false,
                    };
                    let x = self.scalar(st, byte);
                    xs = apps(st, cons, [e, x, xs]);
                }
                let fits = embed(st, &numeral_le(value.len() as u128, self.usize_max()));
                let length = list_len(st, bytes, xs);
                let width = c(st, &fits_name(self.usize(), false), &[]);
                let sized = app(st, width, length);
                let valid = text_valid(st, xs);
                let nat = c(st, "Nat", &[]);
                let zero = mk::nat(st, 0);
                let accept = refl(st, nat, zero);
                let both = c(st, "And.intro", &[]);
                let facts = apps(st, both, [sized, valid, fits, accept]);
                seq_mk(st, bytes, range, xs, facts)
            }
        }
    }

    pub fn fn_addr(&self, st: &mut Store, _g: &str) -> Tm {
        mk::unrepresented(st, "a function pointer")
    }

    pub fn part(&self, st: &mut Store, t: &Tm, j: &RProj) -> Tm {
        let view = st.tm_view(*t);
        match j {
            RProj::Field(f) => {
                if let View::Record { s, values } = view {
                    let name = st.sym(f);
                    let at = super::snaps::field_index(self.snaps(), st, s, name);
                    return match at.and_then(|i| st.tms_items(values).get(i).copied()) {
                        Some(v) => v,
                        None => mk::unrepresented(st, &format!("no field {f}")),
                    };
                }
                // a field of a value with a field replaced
                if let View::SetField { t: u, f: g, v } = view {
                    return if st.name(g) == f.as_str() {
                        v
                    } else {
                        self.part(st, &u, j)
                    };
                }
                mk::field(st, *t, f)
            }
            RProj::Elem(_) | RProj::Range(..) | RProj::Fixed(..) => {
                mk::unrepresented(st, "an element of a sequence, read by elem")
            }
            RProj::Payload(w) => {
                let View::Variant { s, v, values } = view else {
                    return mk::unrepresented(
                        st,
                        "the payload of a value whose variant no case has bound",
                    );
                };
                let Some(variants) = self.program.types().variants_of(st, s) else {
                    return mk::unrepresented(
                        st,
                        "the payload of a value whose variant no case has bound",
                    );
                };
                let another = st.name(v) != w.as_str();
                match variants.iter().find(|e| e.0 == v) {
                    Some(_) if another => mk::unrepresented(st, "the payload of another variant"),
                    Some(&(_, ps)) => st.tm(View::Record { s: ps, values }),
                    None => mk::unrepresented(st, "the payload of a variant"),
                }
            }
            RProj::Any => mk::unrepresented(st, "the payload of a trait value"),
        }
    }

    /// An array's or a slice's snapshot parts: the elements' snapshot type
    /// `E` and its level, what its proof states of its list `R`, the same as a predicate
    /// of the list's length, and an array's length (`Kernel.seqParts`).
    fn seq_parts(&self, st: &mut Store, t: &Ty) -> Option<(Elems, Tm, Tm, Option<Tm>)> {
        match t {
            Ty::Array { elem, len } => {
                let e = self.image(st, elem);
                let e = self.elems(st, e);
                let n = self.len_of(st, len);
                let r = array_range(st, e, n);
                let nat = c(st, "Nat", &[]);
                let b0 = mk::bound(st, 0);
                let body = eq(st, nat, b0, n);
                let l = mk::lam(st, nat, body);
                Some((e, r, l, Some(n)))
            }
            Ty::Slice { .. } | Ty::Str => {
                let e = if let Ty::Slice { elem } = t {
                    let e = self.image(st, elem);
                    self.elems(st, e)
                } else {
                    Elems::ordinary(int_ty(st, 8, false))
                };
                let r = if *t == Ty::Str {
                    text_range(st, self.usize())
                } else {
                    slice_range(st, self.usize(), e)
                };
                let l = c(st, &fits_name(self.usize(), false), &[]);
                Some((e, r, l, None))
            }
            _ => None,
        }
    }

    /// The term a write through the part of `t`, of type `ty`, at `j`
    /// replaces: the field itself, at an element the bound variable of the
    /// function [`Kernel::with_part`] applies to it, and at a payload the
    /// payload record of the variables its case arm binds.
    pub fn part_written(&self, st: &mut Store, ty: &Ty, t: &Tm, j: &RProj) -> Tm {
        match j {
            RProj::Elem(_) => mk::bound(st, 0),
            RProj::Fixed(width, proof) => {
                let Ty::Slice { elem } = ty else {
                    return mk::unrepresented(st, "an array loan requires a slice");
                };
                let e = self.image(st, elem);
                let e = self.elems(st, e);
                let sr = slice_range(st, self.usize(), e);
                let xs = seq_list(st, e, sr, *t);
                let n = len_term(st, width);
                let ar = array_range(st, e, n);
                seq_mk(st, e, ar, xs, *proof)
            }
            RProj::Range(lo, hi) => {
                let Some((e, r, _, _)) = self.seq_parts(st, ty) else {
                    return mk::unrepresented(st, "a range of a non-sequence");
                };
                // RProj omits the proof that hi fits usize. Re-cap the
                // prefix at usize::MAX as in Kernel.withPart, so nested
                // writes have a well-typed old subview.
                let l = seq_list(st, e, r, *t);
                let top = mk::nat(st, self.usize_max());
                let take = c(st, "List.take", &[e.level]);
                let prefix = apps(st, take, [e.ty, *hi, l]);
                let capped = apps(st, take, [e.ty, top, prefix]);
                let drop = c(st, "List.drop", &[e.level]);
                let sub = apps(st, drop, [e.ty, *lo, capped]);
                let bound = c(st, "List.range_le", &[e.level]);
                let h = apps(st, bound, [e.ty, *lo, top, prefix]);
                let sr = slice_range(st, self.usize(), e);
                seq_mk(st, e, sr, sub, h)
            }
            RProj::Payload(v) => match self.payload_shape(st, ty, v) {
                Some((_, ps)) => {
                    let n = record_fields(st, ps).len();
                    let ys = arm_binders(st, n);
                    mk::record(st, ps, &ys)
                }
                None => mk::unrepresented(st, "a payload of a value that is not an enum"),
            },
            _ => self.part(st, t, j),
        }
    }

    /// The snapshot shape of `ty`, an enum, with the record shape of the
    /// payload of its variant `v`.
    fn payload_shape(&self, st: &mut Store, ty: &Ty, v: &str) -> Option<(Shape, Shape)> {
        let s = self.shape_of_ty(st, ty)?;
        let variants = self.program.types().variants_of(st, s)?;
        let (_, ps) = *variants.iter().find(|e| st.name(e.0) == v)?;
        Some((s, ps))
    }

    /// `t`, of type `ty`, with its part at `j` replaced by `inner`, a term
    /// of [`Kernel::part_written`]: at a field `t{f := inner}`, at an
    /// element the list with that element `x` replaced by `inner` at `x`,
    /// and at a payload a case on `t` whose arm for that variant rebuilds it
    /// from `inner` and whose other arms rebuild theirs unchanged
    /// (`Logic.withPart`).
    pub fn with_part(&self, st: &mut Store, ty: &Ty, t: &Tm, j: &RProj, inner: Tm) -> Tm {
        match j {
            RProj::Field(f) => mk::set_field(st, *t, f, inner),
            RProj::Elem(i) => match self.seq_parts(st, ty) {
                Some((e, r, l, _)) => {
                    let xs = seq_list(st, e, r, *t);
                    let f = mk::lam(st, e.ty, inner);
                    let modify = c(st, "List.modify", &[e.level]);
                    let ys = apps(st, modify, [e.ty, xs, *i, f]);
                    let keeps = c(st, "List.modify_keeps", &[e.level]);
                    let h = seq_proof(st, e, r, *t);
                    let h = apps(st, keeps, [e.ty, l, xs, *i, f, h]);
                    seq_mk(st, e, r, ys, h)
                }
                None => {
                    mk::unrepresented(st, "an element of a value that is not an array or a slice")
                }
            },
            RProj::Payload(v) => {
                let Some((s, _)) = self.payload_shape(st, ty, v) else {
                    return mk::unrepresented(st, "a payload of a value that is not an enum");
                };
                let variants = self.program.types().variants_of(st, s);
                let mut arms = vec![];
                for (w, ps) in variants.expect("payload_shape gives an enum") {
                    let w = st.name(w).to_string();
                    let fs = record_fields(st, ps);
                    let ys = arm_binders(st, fs.len());
                    let mut body = if &w == v {
                        let parts: Vec<Tm> = fs
                            .iter()
                            .map(|(f, _)| self.part(st, &inner, &RProj::Field(f.clone())))
                            .collect();
                        mk::variant(st, s, &w, &parts)
                    } else {
                        mk::variant(st, s, &w, &ys)
                    };
                    for (_, u) in fs.iter().rev() {
                        let domain = mk::shape_ty(st, *u);
                        body = mk::lam(st, domain, body);
                    }
                    arms.push(body);
                }
                let r = mk::shape_ty(st, s);
                let body = super::terms::shift(st, r, 1);
                let family = mk::lam(st, r, body);
                let Some(level) = self.type_level(st, r) else {
                    return mk::unrepresented(st, "a payload of a type of no known universe");
                };
                mk::cases(st, s, *t, family, level, &arms)
            }
            RProj::Fixed(width, _) => {
                let Ty::Slice { elem } = ty else {
                    return mk::unrepresented(st, "an array loan requires a slice");
                };
                // Reconstruct the slice from the final array, including a
                // wholesale assignment. A surrounding range splices it back.
                let e = self.image(st, elem);
                let e = self.elems(st, e);
                let sr = slice_range(st, self.usize(), e);
                let n = len_term(st, width);
                let ar = array_range(st, e, n);
                let xs = seq_list(st, e, ar, inner);
                let had = seq_proof(st, e, ar, inner);
                let fits = match width {
                    Len::Lit { n } => embed(st, &numeral_le(u128::from(*n), self.usize_max())),
                    Len::Param { name } => mk::var(st, &fits_var(name)),
                };
                let max = mk::nat(st, self.usize_max());
                let h = whole_fits(st, max, e, xs, n, had, fits);
                seq_mk(st, e, sr, xs, h)
            }
            RProj::Range(lo, hi) => match self.seq_parts(st, ty) {
                Some((e, r, l, _)) => {
                    let parent = seq_list(st, e, r, *t);
                    let sr = slice_range(st, self.usize(), e);
                    let xs = seq_list(st, e, sr, inner);
                    let splice = c(st, "List.splice", &[e.level]);
                    let ys = apps(st, splice, [e.ty, parent, *lo, *hi, xs]);
                    let keeps = c(st, "List.splice_keeps", &[e.level]);
                    let h = seq_proof(st, e, r, *t);
                    let h = apps(st, keeps, [e.ty, l, parent, *lo, *hi, xs, h]);
                    seq_mk(st, e, r, ys, h)
                }
                None => mk::unrepresented(st, "a range of a value that is not an array or a slice"),
            },
            RProj::Any => mk::unrepresented(st, "the payload of a trait value"),
        }
    }

    /// `len(&p)` of a slice of content `t`: its length, a `usize`.
    pub fn len(&self, st: &mut Store, ty: &Ty, t: &Tm) -> Tm {
        match (ty, self.seq_parts(st, ty)) {
            (
                Ty::Array {
                    len: Len::Param { name },
                    ..
                },
                _,
            ) => self.const_param(st, name),
            (
                Ty::Array {
                    len: Len::Lit { n },
                    ..
                },
                _,
            ) => int_const(st, u128::from(*n).into(), self.usize(), false),
            (Ty::Slice { .. } | Ty::Str, Some((e, r, _, _))) => {
                match int_parts(self.usize(), false) {
                    Ok((domain, range)) => {
                        let xs = seq_list(st, e, r, *t);
                        let n = list_len(st, e, xs);
                        let h = seq_proof(st, e, r, *t);
                        let h = if *ty == Ty::Str {
                            let fit = c(st, &fits_name(self.usize(), false), &[]);
                            let bound = app(st, fit, n);
                            let valid = text_valid(st, xs);
                            let left = c(st, "And.left", &[]);
                            apps(st, left, [bound, valid, h])
                        } else {
                            h
                        };
                        let f = c(st, "PSigma.mk", &[1, 0]);
                        let (d, rg) = (embed(st, &domain), embed(st, &range));
                        apps(st, f, [d, rg, n, h])
                    }
                    Err(e) => mk::unrepresented(st, &e),
                }
            }
            _ => mk::unrepresented(st, "the length of text"),
        }
    }

    /// The number of elements of a slice of content `t`, the model of its
    /// `len`.
    pub fn count(&self, st: &mut Store, ty: &Ty, t: &Tm) -> Tm {
        match self.seq_parts(st, ty) {
            Some((e, r, _, _)) => {
                let xs = seq_list(st, e, r, *t);
                list_len(st, e, xs)
            }
            None => mk::unrepresented(st, "the length of text"),
        }
    }

    /// The element at the index model `i` of an array or a slice of
    /// content `t`, given `h : @(i < len)`.
    pub fn elem(&self, st: &mut Store, ty: &Ty, t: &Tm, i: &Tm, h: Tm) -> Tm {
        match self.seq_parts(st, ty) {
            Some((e, r, _, n)) => {
                let xs = seq_list(st, e, r, *t);
                // an array's bound is its type's length, which its proof
                // equates with its list's
                let h = match n {
                    Some(n) => {
                        let lt = c(st, "List.index_lt", &[e.level]);
                        let pf = seq_proof(st, e, r, *t);
                        apps(st, lt, [e.ty, xs, *i, n, h, pf])
                    }
                    None => h,
                };
                let get = c(st, "List.get", &[e.level]);
                apps(st, get, [e.ty, xs, *i, h])
            }
            None => mk::unrepresented(st, "an element of a value that is not an array or a slice"),
        }
    }

    /// The range `lo..hi` of an array or a slice of content `t`, a slice,
    /// given `f`, a proof that `hi` fits `usize`.
    pub fn range(&self, st: &mut Store, ty: &Ty, t: &Tm, lo: &Tm, hi: &Tm, f: Tm) -> Tm {
        match self.seq_parts(st, ty) {
            Some((e, r, _, n)) => {
                let xs = seq_list(st, e, r, *t);
                // a range of the whole array has the array's own list
                if let Some(n) = n.filter(|n| covers(st, *lo, *hi, *n)) {
                    let had = seq_proof(st, e, r, *t);
                    let max = mk::nat(st, self.usize_max());
                    let h = whole_fits(st, max, e, xs, n, had, f);
                    let sr = slice_range(st, self.usize(), e);
                    return seq_mk(st, e, sr, xs, h);
                }
                let (take, drop) = (
                    c(st, "List.take", &[e.level]),
                    c(st, "List.drop", &[e.level]),
                );
                let taken = apps(st, take, [e.ty, *hi, xs]);
                let sub = apps(st, drop, [e.ty, *lo, taken]);
                // the range is at most `hi` long, and `hi` fits `usize`
                let len = list_len(st, e, sub);
                let max = mk::nat(st, self.usize_max());
                let range_le = c(st, "List.range_le", &[e.level]);
                let le = apps(st, range_le, [e.ty, *lo, *hi, xs]);
                let trans = c(st, "Nat.le_trans", &[]);
                let h = apps(st, trans, [len, *hi, max, le, f]);
                let sr = slice_range(st, self.usize(), e);
                seq_mk(st, e, sr, sub, h)
            }
            None => mk::unrepresented(st, "a range of a value that is not an array or a slice"),
        }
    }

    /// The proof that the model of an index, a snapshot `t` of the unsigned
    /// type of width `w`, fits `usize`.
    pub fn index_fits(&self, st: &mut Store, w: u32, t: &Tm) -> Tm {
        let (domain, range) = match int_parts(w, false) {
            Ok(p) => p,
            Err(e) => return mk::unrepresented(st, &e),
        };
        let (d, r) = (embed(st, &domain), embed(st, &range));
        let snd = c(st, "PSigma.snd", &[1, 0]);
        let fits = apps(st, snd, [d, r, *t]);
        if w == self.usize() {
            return fits;
        }
        let max = (1u128 << w) - 1;
        let fst = c(st, "PSigma.fst", &[1, 0]);
        let value = apps(st, fst, [d, r, *t]);
        let (m, um) = (mk::nat(st, max), mk::nat(st, self.usize_max()));
        let le = embed(st, &numeral_le(max, self.usize_max()));
        let trans = c(st, "Nat.le_trans", &[]);
        apps(st, trans, [value, m, um, fits, le])
    }

    pub fn len_of(&self, st: &mut Store, n: &Len) -> Tm {
        len_term(st, n)
    }

    /// The content of the const parameter `n` as a value: the `usize` whose
    /// model is its variable (`core.check.const`, `Kernel.constArg`).
    pub fn const_param(&self, st: &mut Store, n: &str) -> Tm {
        let (domain, range) = match int_parts(self.usize(), false) {
            Ok(parts) => parts,
            Err(why) => return mk::unrepresented(st, &why),
        };
        let (domain, range) = (embed(st, &domain), embed(st, &range));
        let (value, fits) = (mk::var(st, n), mk::var(st, &fits_var(n)));
        let mk = c(st, "PSigma.mk", &[1, 0]);
        apps(st, mk, [domain, range, value, fits])
    }

    pub fn struct_(&self, st: &mut Store, t: &Ty, fs: &[(String, Tm)]) -> Tm {
        let s = self.shape_of_ty(st, t);
        match s.and_then(|s| Some((s, super::snaps::field_names(self.snaps(), st, s)?))) {
            Some((s, fields)) => {
                let values: Vec<Tm> = fields
                    .into_iter()
                    .map(|f| {
                        let f = st.name(f).to_string();
                        match lookup(fs, f.as_str()) {
                            Some(v) => *v,
                            None => mk::unrepresented(st, &format!("the missing field {f}")),
                        }
                    })
                    .collect();
                mk::record(st, s, &values)
            }
            _ => mk::unrepresented(st, "a struct value"),
        }
    }

    fn enum_shape_of(&self, st: &mut Store, t: &Ty) -> Option<Shape> {
        let s = self.shape_of_ty(st, t)?;
        let ShapeView::Named { name, .. } = st.shape_view(s) else {
            return None;
        };
        let d = self.program.types().snap(st.name(name))?;
        (!d.is_struct).then_some(s)
    }

    /// The enum type `ty` for the values its variants make.
    pub fn enum_at<'t>(&self, st: &mut Store, ty: &'t Ty) -> EnumAt<'t> {
        let shape = self.enum_shape_of(st, ty);
        EnumAt { ty, shape }
    }

    pub fn variant(&self, st: &mut Store, e: EnumAt, v: &str, ys: Vec<Tm>) -> Tm {
        if let Ty::Bool = e.ty {
            return c(
                st,
                if v == "true" {
                    "Bool.true"
                } else {
                    "Bool.false"
                },
                &[],
            );
        }
        match e.shape {
            Some(s) => mk::variant(st, s, v, &ys),
            None => mk::unrepresented(st, "an enum value"),
        }
    }

    /// `@(t === V(y..))` (`Logic.variantEq`).
    pub fn variant_eq(&self, st: &mut Store, e: EnumAt, t: &Tm, v: &str, ys: Vec<Tm>) -> LogicalTy {
        if let Ty::Bool = e.ty {
            return self.is_variant(st, e.ty, t, v);
        }
        match e.shape {
            Some(s) => {
                let a = mk::shape_ty(st, s);
                let Some(level) = self.type_level(st, a) else {
                    return LogicalTy::None;
                };
                let w = mk::variant(st, s, v, &ys);
                let equal = mk::c(st, "Eq", &[level]);
                LogicalTy::Ty {
                    r#type: mk::apps(st, equal, [a, *t, w]),
                }
            }
            None => LogicalTy::None,
        }
    }

    /// A tuple value of the tuple type `t`, from its components.
    pub fn tuple(&self, st: &mut Store, t: &Ty, ts: Vec<Tm>) -> Tm {
        // `()` is the unit value, as the constant `()` is (`Logic.tuple`)
        if ts.is_empty() {
            return c(st, "PUnit.unit", &[1]);
        }
        match self.shape_of_ty(st, t).map(|s| (s, st.shape_view(s))) {
            Some((s, ShapeView::Record { fields, .. })) => {
                if st.parts_items(fields).len() == ts.len() {
                    mk::record(st, s, &ts)
                } else {
                    mk::unrepresented(st, "a tuple value of another length")
                }
            }
            // the unit type is a scalar, and `()` its value
            Some((_, ShapeView::Scalar { .. })) if ts.is_empty() => c(st, "PUnit.unit", &[1]),
            _ => mk::unrepresented(st, "a tuple value"),
        }
    }

    /// An array value of the element type `u`, from its elements; the
    /// kernel computes the length of the list it is given.
    pub fn array(&self, st: &mut Store, u: &Ty, ts: &[Tm]) -> Tm {
        let e = self.image(st, u);
        let e = self.elems(st, e);
        let n = mk::nat(st, ts.len());
        let r = array_range(st, e, n);
        let nil = c(st, "List.Nil", &[e.level]);
        let mut xs = app(st, nil, e.ty);
        for x in ts.iter().rev() {
            let cons = c(st, "List.Cons", &[e.level]);
            xs = apps(st, cons, [e.ty, *x, xs]);
        }
        let nat = c(st, "Nat", &[]);
        let h = refl(st, nat, n);
        seq_mk(st, e, r, xs, h)
    }

    /// `@(t === V(..))`, for a value of the type given: for an enum or
    /// union, `cases` of `t` into `Bool`, `true` at `V` and `false`
    /// elsewhere, is `true` (`core.check.select`, `Logic.isVariant`).
    pub fn is_variant(&self, st: &mut Store, ty: &Ty, t: &Tm, v: &str) -> LogicalTy {
        if let Ty::Bool = ty {
            return LogicalTy::Ty {
                r#type: mk::is_bool(st, *t, v == "true"),
            };
        }
        let Some(s) = self.enum_shape_of(st, ty) else {
            return LogicalTy::None;
        };
        let Some(variants) = self.program.types().variants_of(st, s) else {
            return LogicalTy::None;
        };
        let arms: Vec<Tm> = variants
            .into_iter()
            .map(|(w, p)| {
                let comps: Vec<_> = match st.shape_view(p) {
                    ShapeView::Record { fields, .. } => {
                        st.parts_items(fields).into_iter().map(|e| e.1).collect()
                    }
                    _ => vec![],
                };
                let value = if st.name(w) == v {
                    "Bool.true"
                } else {
                    "Bool.false"
                };
                let mut body = c(st, value, &[]);
                for q in comps.into_iter().rev() {
                    let d = mk::shape_ty(st, q);
                    body = mk::lam(st, d, body);
                }
                body
            })
            .collect();
        let bool_ = c(st, "Bool", &[]);
        let snap = mk::shape_ty(st, s);
        let family = mk::lam(st, snap, bool_);
        let scrut = mk::cases(st, s, *t, family, 1, &arms);
        let tt = c(st, "Bool.true", &[]);
        LogicalTy::Ty {
            r#type: eq(st, bool_, scrut, tt),
        }
    }

    /// `[t; n]`, of the element type `u`.
    pub fn repeated(&self, st: &mut Store, u: &Ty, t: &Tm, n: &Len) -> Tm {
        let e = self.image(st, u);
        let e = self.elems(st, e);
        let n = len_term(st, n);
        let r = array_range(st, e, n);
        let rep = c(st, "List.replicate", &[e.level]);
        let xs = apps(st, rep, [e.ty, n, *t]);
        let len = c(st, "List.length_replicate", &[e.level]);
        let h = apps(st, len, [e.ty, n, *t]);
        seq_mk(st, e, r, xs, h)
    }

    /// `@False`, what `absurd` takes a proof of (`core.check.absurd`).
    pub fn false_prop(&self, st: &mut Store) -> LogicalTy {
        LogicalTy::Ty {
            r#type: c(st, "False", &[]),
        }
    }

    // The propositions of element access and of places apart, over the
    // models of unsigned indices, naturals (`core.check.element`).

    /// The model of a snapshot of the unsigned integer type of width `w`.
    pub fn index_model(&self, st: &mut Store, w: u32, t: &Tm) -> Tm {
        int_model_of(st, w, false, *t)
    }

    /// `@(i < len)`
    pub fn in_bounds(&self, st: &mut Store, i: &Tm, n: &Tm) -> LogicalTy {
        prop(nat_lt(st, *i, *n))
    }

    /// `@(lo <= hi && hi <= len)`
    pub fn range_in(&self, st: &mut Store, lo: &Tm, hi: &Tm, n: &Tm) -> LogicalTy {
        let (a, b) = (nat_le(st, *lo, *hi), nat_le(st, *hi, *n));
        prop(and_prop(st, a, b))
    }

    /// `@(i !== j)`
    pub fn ne(&self, st: &mut Store, i: &Tm, j: &Tm) -> LogicalTy {
        let nat = c(st, "Nat", &[]);
        let e = eq(st, nat, *i, *j);
        prop(not_prop(st, e))
    }

    /// `@(i < lo || hi <= i)`
    pub fn outside(&self, st: &mut Store, i: &Tm, lo: &Tm, hi: &Tm) -> LogicalTy {
        let (a, b) = (nat_lt(st, *i, *lo), nat_le(st, *hi, *i));
        prop(or_prop(st, a, b))
    }

    /// `@(hi1 <= lo2 || hi2 <= lo1)`
    pub fn ranges_apart(
        &self,
        st: &mut Store,
        lo1: &Tm,
        hi1: &Tm,
        lo2: &Tm,
        hi2: &Tm,
    ) -> LogicalTy {
        let (a, b) = (nat_le(st, *hi1, *lo2), nat_le(st, *hi2, *lo1));
        prop(or_prop(st, a, b))
    }

    // -- `Decls` ----------------------------------------------------------

    /// Begin recording only after global checks. The caller drains the
    /// worker's buffer at each body boundary, including on failure.
    pub(super) fn record_reads(&mut self) {
        self.reads = Some(Rc::default());
    }

    /// The signatures looked up since the last call, and the definitions
    /// whose bodies a proof strategy ran.
    pub(super) fn take_reads(&self) -> (Lookups, std::collections::BTreeSet<String>) {
        let Some(reads) = &self.reads else {
            return Default::default();
        };
        let mut signatures = reads.signatures.take();
        signatures.found.sort_unstable();
        signatures.found.dedup();
        (signatures, reads.bodies.take())
    }

    /// Every signature of the program: its functions, the trusted erased
    /// functions, and the erased
    /// functions with bodies (`Kernel.Program.sigs`).
    /// The signature of what a call names, a trait member's with `Self`'s
    /// dictionary the one the first piece of `evidence` gives
    /// (`Kernel.decls.sig`).
    pub fn sig(&self, st: &mut Store, f: &Callee, evidence: &[super::Ev]) -> Option<super::FnSig> {
        let g = match f {
            Callee::Fn { g } => g,
            Callee::Member {
                r#trait,
                args,
                m,
                indices,
            } => return self.member_sig(st, r#trait, args, m, indices, evidence),
        };
        let row = self.functions().get(g);
        if let Some(reads) = &self.reads {
            let mut reads = reads.signatures.borrow_mut();
            match &row {
                None => reads.missed = true,
                Some(row) => {
                    if let Some(index) = row.signature
                        && reads.found.last() != Some(&index)
                    {
                        reads.found.push(index);
                    }
                }
            }
        }
        Some(row?.sig.clone())
    }

    /// The machine instruction that a callee is (`asm.instr`). No member of a
    /// trait is one.
    pub(super) fn instruction(&self, f: &Callee) -> Option<&super::Instruction> {
        let Callee::Fn { g } = f else { return None };
        self.functions().get(g)?.sig.instruction.as_ref()
    }

    /// The register that a value of the type is in, in asm code (`asm.reg`):
    /// the one that the first type argument of a register's type names.
    pub(super) fn register(&self, st: &mut Store, t: &Ty) -> Option<&super::Register> {
        let Ty::Named { name, args, .. } = self.norm_ty(st, t) else {
            return None;
        };
        let Some(Ty::Named { name: r, .. }) = args.first() else {
            return None;
        };
        let p = &self.program;
        p.enums.iter().find(|d| d.name == name && d.in_register)?;
        p.structs.iter().find(|d| &d.name == r)?.register.as_ref()
    }

    /// Whether the type is that of a register, which one or not.
    pub(super) fn in_register(&self, st: &mut Store, t: &Ty) -> bool {
        let Ty::Named { name, .. } = self.norm_ty(st, t) else {
            return false;
        };
        (self.program.enums.iter()).any(|d| d.name == name && d.in_register)
    }

    /// What an operand in memory of the type holds, and the variant that says
    /// so (`core.asm.mem`).
    pub(super) fn memory(&self, st: &mut Store, t: &Ty) -> Option<(Ty, &str)> {
        let Ty::Named {
            name,
            args,
            indices,
            ..
        } = self.norm_ty(st, t)
        else {
            return None;
        };
        let ([held], []) = (&args[..], &indices[..]) else {
            return None;
        };
        let d = self.program.enums.iter().find(|d| d.name == name)?;
        let ([q], [(_, nothing), (v, payload)]) = (&d.type_params[..], &d.variants[..]) else {
            return None;
        };
        let [Ty::Param { name: x, .. }] = &payload[..] else {
            return None;
        };
        (d.in_memory && d.union && nothing.is_empty() && *x == q.name).then(|| (held.clone(), &**v))
    }

    /// The form of an operand as a value of the type `a`, which is declared as
    /// `foundation::arch::Operand` is: an inductive type of the constructors
    /// `Register`, `Memory` and `Constant`, each of one `Nat`
    /// (`core.asm.form`, `Logic.form`). `None` for another type.
    pub(super) fn form(&self, st: &mut Store, a: &LogicalTy, f: super::OperandForm) -> Option<Tm> {
        use super::OperandForm::{Constant, Memory, Register};
        let LogicalTy::Ty { r#type } = a else {
            return None;
        };
        let View::Const { name, .. } = st.tm_view(*r#type) else {
            return None;
        };
        let ind = self.inductive(st.name(name))?;
        let is = |t: &Term, x: &str| matches!(t, Term::Constant { name, levels } if name == x && levels.is_empty());
        let number = |t: &Term| matches!(t, Term::Pi { domain, body } if is(domain, "Nat") && is(body, &ind.name));
        let [register, memory, constant] = &ind.ctors[..] else {
            return None;
        };
        for (k, of) in [
            (register, "Register"),
            (memory, "Memory"),
            (constant, "Constant"),
        ] {
            let named = (k.name.strip_prefix(&ind.name)).and_then(|k| k.strip_prefix('.'));
            if ind.params != 0 || named != Some(of) || !number(&k.r#type) {
                return None;
            }
        }
        let (k, n) = match f {
            Register(n) => (register, mk::nat(st, u128::from(n))),
            Memory(a) => (memory, a),
            Constant(n) => (constant, mk::nat(st, n)),
        };
        let k = c(st, &k.name, &[]);
        Some(app(st, k, n))
    }

    // -- Addresses (`core.place.ptr`) ---------------------------------------

    /// `q.addr()`, the virtual address of the pointer `q`, a `u64`
    /// (`Logic.virtual`).
    pub fn virtual_address(&self, st: &mut Store, q: Tm) -> Tm {
        let f = c(st, "Ptr.virtual", &[]);
        app(st, f, q)
    }

    /// `q.addr()` for a value `q` of a pointer type: `Ptr<T>`, or an enum of
    /// nothing and one `Ptr`, whose address is 0 where it has none
    /// (`core.asm.mem.ptr`, `Logic.pointerAddress`).
    pub fn pointer_address(&self, st: &mut Store, t: &Ty, q: Tm) -> Option<Tm> {
        let t = self.norm_ty(st, t);
        if let Ty::Ptr { .. } = t {
            return Some(self.virtual_address(st, q));
        }
        let Ty::Named { .. } = t else { return None };
        let variants = self.variants(st, &t)?;
        let [(_, a), (_, b)] = &variants[..] else {
            return None;
        };
        let (([], [held]) | ([held], [])) = (&a[..], &b[..]) else {
            return None;
        };
        let Ty::Ptr { .. } = self.norm_ty(st, held) else {
            return None;
        };
        let s = self.enum_shape_of(st, &t)?;
        let mut arms = Vec::new();
        for (_, fields) in self.program.types().variants_of(st, s)? {
            let fields: Vec<_> = match st.shape_view(fields) {
                ShapeView::Record { fields, .. } => {
                    st.parts_items(fields).into_iter().map(|e| e.1).collect()
                }
                _ => vec![],
            };
            arms.push(match fields[..] {
                [] => int_const(st, 0u128.into(), 64, false),
                [f] => {
                    let d = mk::shape_ty(st, f);
                    let x = mk::bound(st, 0);
                    let at = self.virtual_address(st, x);
                    mk::lam(st, d, at)
                }
                _ => return None,
            });
        }
        let word = int_ty(st, 64, false);
        let snap = mk::shape_ty(st, s);
        let family = mk::lam(st, snap, word);
        Some(mk::cases(st, s, q, family, 1, &arms))
    }

    /// `@(t === a)`, for the addresses `t` and `a` (`core.rval.ptr`,
    /// `Logic.sameAddress`).
    pub fn same_address(&self, st: &mut Store, t: Tm, a: Tm) -> LogicalTy {
        let number = c(st, "Nat", &[]);
        let t = int_model_of(st, 64, false, t);
        let a = int_model_of(st, 64, false, a);
        prop(eq(st, number, t, a))
    }

    /// That address as a number (`Kernel.virtualOf`).
    pub fn address_number(&self, st: &mut Store, q: Tm) -> Tm {
        let v = self.virtual_address(st, q);
        int_model_of(st, 64, false, v)
    }

    /// `Ptr`, the type of a pointer in logic.
    pub fn ptr_ty(&self, st: &mut Store) -> LogicalTy {
        LogicalTy::Ty {
            r#type: c(st, "Ptr", &[]),
        }
    }

    /// `size_of<T>()` or `align_of<T>()`.
    fn layout_part(&self, st: &mut Store, part: &str, t: &Ty) -> Tm {
        let max = mk::nat(st, super::layout::max_size(self.usize()));
        let l = self.layout(st, t);
        let f = c(st, part, &[]);
        apps(st, f, [max, l])
    }

    fn size_of(&self, st: &mut Store, t: &Ty) -> Tm {
        self.layout_part(st, "Layout.size", t)
    }

    fn align_of(&self, st: &mut Store, t: &Ty) -> Tm {
        self.layout_part(st, "Layout.align", t)
    }

    /// The way of one step out of a value of type `t`, in bytes, with what
    /// is known of it (`core.place.offset`, `Kernel.stepWay`). A field's
    /// offset is an opaque function of the layouts of the fields that take
    /// bytes, in order, and of the field's number among them: nothing
    /// evaluates it.
    pub fn step_way(&self, st: &mut Store, t: &Ty, j: &RProj) -> Option<(Tm, Vec<Tm>)> {
        let t = self.norm_ty(st, t);
        match j {
            RProj::Fixed(..) => None,
            RProj::Elem(i) | RProj::Range(i, _) => {
                let size = self.size_of(st, &element_of(&t)?);
                Some((nat_op(st, "Nat.mul", *i, size), vec![]))
            }
            RProj::Field(f) => {
                let fields = self.fields_of(st, &t)?;
                let fields: Vec<_> = fields.iter().filter(|e| !e.1.is_logical()).collect();
                let k = fields.iter().position(|e| e.0 == *f)?;
                let max = mk::nat(st, super::layout::max_size(self.usize()));
                let mut shape = nat(st, 0);
                for (_, u) in &fields {
                    let l = self.layout(st, u);
                    let add = c(st, "Offset.field", &[]);
                    shape = apps(st, add, [max, shape, l]);
                }
                let k_ = nat(st, k as u128);
                let of = c(st, "Offset.of", &[]);
                let way = apps(st, of, [shape, k_]);
                let (inner, outer) = (self.size_of(st, &fields[k].1), self.size_of(st, &t));
                let end = nat_op(st, "Nat.add", way, inner);
                let inside = nat_le(st, end, outer);
                let align = self.align_of(st, &fields[k].1);
                let aligned = multiple(st, way, align);
                Some((way, vec![inside, aligned]))
            }
            RProj::Payload(_) | RProj::Any => None,
        }
    }

    /// A type that is known to have no bytes (`core.place.ptr`,
    /// `Kernel.knownEmpty`): a logical one, a tuple or a struct of only such.
    /// A block of memory that is counted in bytes has none of its own fields.
    fn known_empty(&self, st: &mut Store, t: &Ty) -> bool {
        let t = self.norm_ty(st, t);
        if t.is_logical() {
            return true;
        }
        self.memory(st, &t).is_none()
            && self
                .fields_of(st, &t)
                .is_some_and(|fields| fields.iter().all(|(_, u)| self.known_empty(st, u)))
    }

    /// What is known of the address of the pointer `q` of a place of type
    /// `t` and, for a slice, the content `content` (`core.place.ptr`,
    /// `Kernel.addressFacts`), as one conjunction to the right: for each of
    /// the pointers `named` for the same place that they are equal, for one
    /// around it the way from there; then the bounds and the alignment; then
    /// the facts `ways` of the ways.
    pub fn address_facts(
        &self,
        st: &mut Store,
        t: &Ty,
        content: Option<Tm>,
        q: Tm,
        named: &[(Tm, Option<Vec<Tm>>)],
        ways: Vec<Tm>,
    ) -> Option<LogicalTy> {
        let t = self.norm_ty(st, t);
        let (n, a) = match element_of(&t) {
            Some(u) => {
                let len = match &t {
                    Ty::Array { len, .. } => len_term(st, len),
                    _ => {
                        let (e, r, _, _) = self.seq_parts(st, &t)?;
                        let xs = seq_list(st, e, r, content?);
                        list_len(st, e, xs)
                    }
                };
                let size = self.size_of(st, &u);
                (nat_op(st, "Nat.mul", len, size), self.align_of(st, &u))
            }
            None if self.known_empty(st, &t) => return None,
            None => {
                let align = match self.memory(st, &t) {
                    Some(_) => nat(st, 1),
                    None => self.align_of(st, &t),
                };
                (self.size_of(st, &t), align)
            }
        };
        let at = self.address_number(st, q);
        let (ptr, number) = (c(st, "Ptr", &[]), c(st, "Nat", &[]));
        let mut facts = vec![];
        for (r, way) in named {
            facts.push(match way {
                None => eq(st, ptr, q, *r),
                Some(ks) => {
                    let mut sum = self.address_number(st, *r);
                    for k in ks {
                        sum = nat_op(st, "Nat.add", sum, *k);
                    }
                    eq(st, number, at, sum)
                }
            });
        }
        let (zero, page) = (nat(st, 0), nat(st, 4096));
        facts.push(nat_lt(st, zero, at));
        let end = nat_op(st, "Nat.add", at, n);
        let end = nat_op(st, "Nat.add", end, page);
        let top = nat(st, 1 << 64);
        facts.push(nat_le(st, end, top));
        let some = nat_lt(st, zero, n);
        let (past, aligned) = (nat_le(st, page, at), multiple(st, at, a));
        let mapped = and_prop(st, past, aligned);
        facts.push(mk::pi(st, some, mapped));
        facts.extend(ways);
        let mut facts = facts.into_iter().rev();
        let last = facts.next()?;
        Some(prop(facts.fold(last, |rest, a| and_prop(st, a, rest))))
    }

    /// `@((b + i * c + n) mod 2^64 === q.addr())`, with a negative `n`
    /// counted as `2^64 + n` (`core.asm.mem.at`, `Logic.addressIs`).
    pub fn address_is(
        &self,
        st: &mut Store,
        base: Tm,
        index: Option<(Tm, u64)>,
        disp: i64,
        q: Tm,
    ) -> LogicalTy {
        let sum = sum_of(st, base, index, disp);
        let (top, number) = (nat(st, 1 << 64), c(st, "Nat", &[]));
        let sum = nat_op(st, "Nat.mod", sum, top);
        let at = self.address_number(st, q);
        prop(eq(st, number, sum, at))
    }

    /// `b + i * c + n` modulo `2^64`, a `u64` (`core.asm.addr`,
    /// `Logic.addressSum`).
    pub fn address_sum(&self, st: &mut Store, base: Tm, index: Option<(Tm, u64)>, disp: i64) -> Tm {
        let sum = sum_of(st, base, index, disp);
        low_bits(st, 64, sum)
    }

    /// The field of `Address` (`core.asm.addr`, `Decls.address`).
    pub(super) fn address_field(&self, st: &mut Store, t: &Ty) -> Option<&str> {
        let t = self.norm_ty(st, t);
        let Ty::Named { name, .. } = &t else {
            return None;
        };
        let d = self.program.structs.iter().find(|d| &d.name == name)?;
        match &d.fields[..] {
            [
                (
                    f,
                    Ty::Int {
                        width: 64,
                        signed: false,
                        size: false,
                    },
                ),
            ] if d.address => Some(f),
            _ => None,
        }
    }

    /// `@(t < 2^b)`, for a `u64` `t` (`core.asm.part`, `Logic.fitsPart`).
    pub fn fits_part(&self, st: &mut Store, b: u32, t: Tm) -> LogicalTy {
        let (t, lim) = (int_model_of(st, 64, false, t), nat(st, 1 << b));
        prop(nat_lt(st, t, lim))
    }

    /// The unsigned integer of `b` bits that is the `u64` `t`, where the
    /// proof shows that it fits, or its lowest bits without one
    /// (`core.asm.part`, `Logic.partOf`).
    pub fn part_of(&self, st: &mut Store, b: u32, t: Tm, proof: Option<Tm>) -> Tm {
        let number = int_model_of(st, 64, false, t);
        match proof {
            Some(h) => fitting(st, b, number, h),
            None if b == 64 => t,
            None => low_bits(st, b, number),
        }
    }

    pub(super) fn functions(&self) -> &Functions<'p> {
        &self.functions
    }

    /// A type an erased function may take, give or hold (`fn.erase`):
    /// `Phantom`, which covers logical types.
    pub fn erasable(&self, st: &mut Store, t: &Ty) -> bool {
        self.phantom(st, t)
    }

    /// `Classes::copy` under the type parameters in scope.
    pub fn copy(&self, st: &mut Store, t: &Ty) -> bool {
        self.with_classes(st, |c| c.copy(t))
    }

    /// `Classes::phantom` under the type parameters in scope.
    pub fn phantom(&self, st: &mut Store, t: &Ty) -> bool {
        self.with_classes(st, |c| c.phantom(t))
    }

    /// `Classes::plain` under the type parameters in scope.
    pub fn plain(&self, st: &mut Store, t: &Ty) -> bool {
        self.with_classes(st, |c| c.plain(t))
    }

    fn with_classes<R>(&self, st: &mut Store, f: impl FnOnce(&Classes<'_>) -> R) -> R {
        self.impls().with_classes(st, f)
    }

    /// `core.ctx.drop`: a `drop` exists for the type: a type parameter in
    /// scope that is not marked `?Discard`, or a type that may be discarded
    /// and is not plain, one that implements `Drop` or holds one
    /// (`Kernel.isDroppable`).
    pub fn droppable(&self, st: &mut Store, t: &Ty) -> bool {
        match t {
            Ty::Param { name } => self
                .scope
                .iter()
                .any(|q| q.name == *name && !q.maybe_linear),
            _ => self.discard(st, 64, t) && !self.plain(st, t),
        }
    }

    /// `Merged<a, b>` for the two types given (`Decls.merged`).
    pub(super) fn merged_of(&self, sides: Vec<Ty>) -> Option<Ty> {
        let d = self.program.structs.iter().find(|d| d.merged)?;
        Some(Ty::Named {
            name: d.name.as_str().into(),
            args: <[Ty; 2]>::try_from(sides).ok()?.into(),
            indices: List::new(),
            evidence: Default::default(),
        })
    }

    /// The types of the sides, if the type is a `Merged` (`Decls.sides`).
    pub fn sides_of(&self, st: &mut Store, t: &Ty) -> Option<[Ty; 2]> {
        if !matches!(t, Ty::Named { .. } | Ty::Assoc { .. }) {
            return None;
        }
        match self.norm_ty(st, t) {
            Ty::Named { name, args, .. }
                if declared(&self.program.structs, &name).is_some_and(|d| d.merged) =>
            {
                args.to_vec().try_into().ok()
            }
            _ => None,
        }
    }

    /// The type is a `Merged`, holds one, or may
    /// (`Kernel.isLentOnly`, `core.check.merged`): its places are only lent.
    pub(super) fn lent_only(&self, st: &mut Store, t: &Ty) -> bool {
        // Normalizing replaces only associated types, so most types say it as
        // they stand.
        let projected = &mut false;
        if self.holds_merged(t, projected) {
            return true;
        }
        *projected && {
            let t = self.norm_ty(st, t);
            self.holds_merged(&t, &mut false) || self.lent_assoc(&t)
        }
    }

    /// `Merged` stands in the type outside the signature of a function
    /// pointer. `projected` is set if an associated type does.
    fn holds_merged(&self, t: &Ty, projected: &mut bool) -> bool {
        match t {
            Ty::Assoc { .. } => {
                *projected = true;
                false
            }
            Ty::Named { name, args, .. } => {
                args.iter().any(|t| self.holds_merged(t, projected))
                    || declared(&self.program.structs, name).is_some_and(|d| d.merged)
            }
            _ => held_in(t).iter().any(|t| self.holds_merged(t, projected)),
        }
    }

    /// An associated type that an implementation may define as a `Merged`
    /// stands in the normalized type (`TraitDecl::lent_assocs`).
    fn lent_assoc(&self, t: &Ty) -> bool {
        match t {
            Ty::Assoc { r#trait, name, .. } => declared(&self.program.traits, r#trait)
                .is_some_and(|tr| tr.lent_assocs.contains(name)),
            _ => held_in(t).iter().any(|t| self.lent_assoc(t)),
        }
    }

    /// [`Impls::discard`].
    pub(super) fn discard(&self, st: &mut Store, fuel: u32, t: &Ty) -> bool {
        self.impls().discard(st, fuel, t)
    }

    /// The type parameter `name` may stand for a foreign object
    /// (`foreign.object.foreign`).
    fn maybe_foreign(&self, name: &str) -> bool {
        self.scope.iter().any(|q| q.name == name && q.maybe_foreign)
    }

    /// `name` is an object that foreign code makes.
    fn is_foreign(&self, name: &str) -> bool {
        declared(&self.program.structs, name).is_some_and(|d| d.foreign)
    }

    /// A place of the type is only ever borrowed (`Kernel.isUnsized`): a
    /// slice, text, a struct that ends in one, an object that foreign code
    /// made, or a type parameter that may stand for one.
    pub fn is_unsized(&self, st: &mut Store, t: &Ty) -> bool {
        t.unsized_()
            || match t {
                Ty::Param { name } => self.maybe_foreign(name),
                Ty::Named { name, .. } => self.is_foreign(name) || self.unsized_tail(st, t, name),
                Ty::Assoc { .. } => match self.norm_ty(st, t) {
                    Ty::Assoc { .. } => false,
                    t => self.is_unsized(st, &t),
                },
                _ => false,
            }
    }

    /// The last field of the struct `t` is text or a slice. The fields are
    /// instantiated only where the last one could be a type parameter.
    fn unsized_tail(&self, st: &mut Store, t: &Ty, name: &str) -> bool {
        let Some((_, last)) = declared(&self.program.structs, name).and_then(|d| d.fields.last())
        else {
            return false;
        };
        if matches!(last, Ty::Param { .. } | Ty::Assoc { .. }) {
            return self
                .fields_of_named(st, t)
                .is_some_and(|fs| fs.last().is_some_and(|(_, t)| t.unsized_()));
        }
        last.unsized_()
    }

    /// The fields of a struct type, or the components of a tuple by position.
    pub fn fields_of(&self, st: &mut Store, t: &Ty) -> Option<Vec<(String, Ty)>> {
        match t {
            Ty::Tuple { elems, .. } => Some(
                (0..elems.len())
                    .map(|i| (i.to_string(), Ty::tuple_element(st, elems, i)))
                    .collect(),
            ),
            _ => self.fields_of_named(st, t),
        }
    }

    /// `T`, if `t` is the union `Slot<T>` (`mem.slot`): a variant without a
    /// payload, then one with a `T` (`Kernel.slotOf`).
    fn slot_of(&self, st: &mut Store, t: &Ty) -> Option<Ty> {
        let [(_, empty), (_, full)] = &self.union(st, t)?[..] else {
            return None;
        };
        match (empty.as_slice(), full.as_slice()) {
            ([], [t]) => Some(t.clone()),
            _ => None,
        }
    }

    /// `T`, if `t` is the content of a cell that holds a `T`
    /// (`cell.primitive`, `Kernel.cellOf`).
    pub fn cell_of(&self, t: &Ty) -> Option<Ty> {
        let Ty::Named { name, args, .. } = t else {
            return None;
        };
        let [content] = args.as_slice() else {
            return None;
        };
        declared(&self.program.structs, name)?.cell.as_ref()?;
        Some(content.clone())
    }

    /// Whether a value of type `t` has a cell in it (`cell.holds`), not
    /// behind a pointer (`Kernel.holdsCell`).
    pub fn holds_cell(&self, st: &mut Store, t: &Ty) -> bool {
        match t {
            Ty::Tuple { elems, .. } => elems.iter().any(|t| self.holds_cell(st, t)),
            Ty::Array { elem, .. } => self.holds_cell(st, elem),
            Ty::Named { .. } => {
                let fields = self.fields_of(st, t).unwrap_or_default();
                let variants = self.variants(st, t).unwrap_or_default();
                self.cell_of(t).is_some()
                    || fields.iter().any(|(_, t)| self.holds_cell(st, t))
                    || (variants.iter().flat_map(|(_, ts)| ts)).any(|t| self.holds_cell(st, t))
            }
            _ => false,
        }
    }

    /// `T`, if `t` is a `StaticMut<T>` (`static.mut.handle`): a struct of
    /// the static's key, a logical number, its storage, a `Slot<T>`, and the
    /// mark that says whether the storage is held, a `Slot<bool>`
    /// (`Kernel.staticMutOf`).
    pub fn static_mut_of(&self, st: &mut Store, t: &Ty) -> Option<Ty> {
        let fields = self.fields_of(st, t)?;
        let [
            (
                _,
                Ty::Logical {
                    ty: LogicalTy::Ty { r#type: key },
                    ..
                },
            ),
            (_, storage),
            (_, mark),
        ] = &fields[..]
        else {
            return None;
        };
        if *key != mk::c(st, "Nat", &[]) || self.slot_of(st, mark)? != Ty::Bool {
            return None;
        }
        self.slot_of(st, storage)
    }

    /// The value of `d` at the closed type `t`, or why it is none
    /// (`core.check.static`, `Kernel.datumValue`). Data has no logical part,
    /// and builds a sealed struct only where it is written in that struct's
    /// module. In a `shared` static a cell holds data too. No term says what,
    /// and none needs to, since no proof knows a shared static's value.
    pub(super) fn datum(
        &self,
        st: &mut Store,
        t: &Ty,
        d: &super::Datum,
        shared: bool,
    ) -> Result<Tm, &'static str> {
        self.datum_in(st, t, d, (None, shared), &mut Default::default())
    }

    /// [`datum`](Self::datum) for a part in the module `place.0`, of a shared
    /// static if `place.1`. `held` has the values
    /// found so far of statics whose addresses the data holds, so that two
    /// addresses of one static cost no more than one.
    fn datum_in<'a>(
        &'a self,
        st: &mut Store,
        t: &Ty,
        d: &'a super::Datum,
        place: (Option<&'a str>, bool),
        held: &mut std::collections::HashMap<&'a str, Tm>,
    ) -> Result<Tm, &'static str> {
        use super::Datum;
        const OTHER: &str = "the initializer has another type";
        let t = self.norm_ty(st, t);
        let mut each = |st: &mut Store, us: &[Ty], xs: &'a [Datum]| {
            if us.len() != xs.len() {
                return Err("the initializer has another number of parts than its type");
            }
            if us.iter().any(|u| matches!(u, Ty::Logical { .. })) {
                return Err("the initializer's type has a logical part");
            }
            us.iter()
                .zip(xs)
                .map(|(u, x)| self.datum_in(st, u, x, place, held))
                .collect()
        };
        match d {
            Datum::Const { c } => {
                let u = super::check::const_ty(c).map_err(|_| "the constant is out of range")?;
                if self.norm_ty(st, &u) != t {
                    return Err(OTHER);
                }
                Ok(self.const_(st, c))
            }
            Datum::Fields { xs } => {
                if let Some(u) = self.cell_of(&t) {
                    if !place.1 {
                        return Err("the initializer holds a cell");
                    }
                    if !self.destructible(&t, place.0) {
                        return Err("the initializer builds a sealed struct");
                    }
                    let _: Vec<Tm> = each(st, &[u], xs)?;
                    return Ok(mk::unrepresented(st, "the content of a cell"));
                }
                let fs = self.fields_of(st, &t).ok_or(OTHER)?;
                if matches!(t, Ty::Named { .. }) && !self.destructible(&t, place.0) {
                    return Err("the initializer builds a sealed struct");
                }
                let (names, us): (Vec<_>, Vec<_>) = fs.into_iter().unzip();
                let ts: Vec<Tm> = each(st, &us, xs)?;
                Ok(match t {
                    Ty::Tuple { .. } => self.tuple(st, &t, ts),
                    _ => {
                        let fs: Vec<_> = names.into_iter().zip(ts).collect();
                        self.struct_(st, &t, &fs)
                    }
                })
            }
            Datum::Variant { v, xs } => {
                if !matches!(t, Ty::Named { .. }) {
                    return Err(OTHER);
                }
                let vs = match self.variants(st, &t) {
                    Some(vs) => vs,
                    None => self.union(st, &t).ok_or(OTHER)?,
                };
                let (_, us) = vs
                    .iter()
                    .find(|(w, _)| w == v)
                    .ok_or("the initializer's type has no such variant")?;
                let ts = each(st, us, xs)?;
                let at = self.enum_at(st, &t);
                Ok(self.variant(st, at, v, ts))
            }
            Datum::Array { xs } => {
                let Ty::Array {
                    elem,
                    len: Len::Lit { n },
                } = &t
                else {
                    return Err(OTHER);
                };
                if *n != xs.len() as u64 {
                    return Err("the initializer has another number of parts than its type");
                }
                let ts = xs
                    .iter()
                    .map(|x| self.datum_in(st, elem, x, place, held))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(self.array(st, elem, &ts))
            }
            Datum::Repeated { x } => {
                let Ty::Array {
                    elem,
                    len: len @ Len::Lit { .. },
                } = &t
                else {
                    return Err(OTHER);
                };
                let x = self.datum_in(st, elem, x, place, held)?;
                Ok(self.repeated(st, elem, &x, len))
            }
            Datum::Within { m, x } => self.datum_in(st, &t, x, (Some(m), place.1), held),
            Datum::Address { x } => {
                let Ty::Static { target } = &t else {
                    return Err(OTHER);
                };
                let d = (self.program)
                    .static_position(x)
                    .map(|i| &self.program.statics[i])
                    .filter(|d| !d.mutable && !d.shared)
                    .ok_or("the initializer is not the address of an immutable static")?;
                let of = self.norm_ty(st, &d.ty);
                let mut value = |st: &mut Store| match held.get(&**x) {
                    Some(v) => Ok(*v),
                    None => {
                        let v = self.datum_in(st, &of, &d.init, (None, false), held)?;
                        held.insert(x, v);
                        Ok(v)
                    }
                };
                match (&**target, &of) {
                    (
                        Ty::Slice { elem },
                        Ty::Array {
                            elem: e,
                            len: Len::Lit { n },
                        },
                    ) if elem == e => {
                        let whole = value(st)?;
                        let (lo, hi) = (mk::nat(st, 0), mk::nat(st, *n));
                        let fits = embed(st, &numeral_le(u128::from(*n), self.usize_max()));
                        Ok(self.range(st, &of, &whole, &lo, &hi, fits))
                    }
                    (target, of) if target == of => value(st),
                    _ => Err(OTHER),
                }
            }
        }
    }

    /// The value of the static `d`: its initializer's, if it is not a
    /// `static mut` ([`static_mut_value`]).
    pub(super) fn static_value(&self, st: &mut Store, d: &super::StaticDecl) -> Tm {
        if !d.mutable {
            return self
                .datum(st, &d.ty, &d.init, false)
                .unwrap_or_else(|why| mk::unrepresented(st, why));
        }
        match self.static_mut_shapes(st, &d.ty) {
            Some((s, fields)) => super::tree::id(st, &static_mut_value(s, fields, &d.name)),
            None => mk::unrepresented(st, "a static mut"),
        }
    }

    /// The shape of the struct type `t` and what [`static_mut_value`] takes
    /// of its fields.
    #[expect(clippy::type_complexity)]
    fn static_mut_shapes(
        &self,
        st: &mut Store,
        t: &Ty,
    ) -> Option<(super::ShapeTree, Vec<(super::ShapeTree, Option<String>)>)> {
        let whole = self.shape_of_ty(st, t)?;
        let fields = (self.fields_of(st, t)?.iter())
            .map(|(_, u)| {
                let s = self.shape_of_ty(st, u)?;
                let first = self.union(st, u).and_then(|vs| Some(vs.first()?.0.clone()));
                Some((super::tree::shape_tree(st, s), first))
            })
            .collect::<Option<_>>()?;
        Some((super::tree::shape_tree(st, whole), fields))
    }

    /// The field `f` of `t` is mentioned by the type of a sibling, which
    /// names it (`values.open.dependent`): a write to it alone would leave
    /// that sibling's type about another value.
    pub fn depended_on(&self, st: &mut Store, t: &Ty, f: &str) -> bool {
        self.fields_of(st, t)
            .is_some_and(|fs| fs.iter().any(|(_, u)| u.mentions(st, &field_name(f))))
    }

    /// A struct type declared `!Discard`: an open place of it keeps an
    /// enclosing obligation until `destruct` (`Kernel.isLinearStruct`).
    pub fn linear(&self, t: &Ty) -> bool {
        match t {
            Ty::Named { name, .. } => {
                declared(&self.program.structs, name).is_some_and(|d| d.linear)
            }
            _ => false,
        }
    }

    /// A struct or enum type with a `drop` of its own that holds of it, which
    /// takes the whole value (`Kernel.hasDropImpl`). A type that its `drop`
    /// does not hold of is linear, and is taken apart as one.
    pub fn has_drop_impl(&self, st: &mut Store, t: &Ty) -> bool {
        let Ty::Named { name, args, .. } = t else {
            return false;
        };
        let own = |st: &mut Store, params: &[TyParam], derived: bool, drop: &Option<String>| {
            !derived
                && (drop.as_ref()).is_some_and(|f| self.impls().drop_applies(st, params, args, f))
        };
        if let Some(d) = declared(&self.program.structs, name) {
            own(st, &d.type_params, d.derived_drop, &d.drop)
        } else if let Some(d) = declared(&self.program.enums, name) {
            own(st, &d.type_params, d.derived_drop, &d.drop)
        } else {
            false
        }
    }

    /// Every part of a value of the type may be discarded, whatever the
    /// type's own `drop` does (`Kernel.partsDiscard`).
    pub fn parts_discard(&self, st: &mut Store, t: &Ty) -> bool {
        let t = self.norm_ty(st, t);
        let Ty::Named {
            name,
            args,
            evidence,
            ..
        } = &t
        else {
            return self.discard(st, 64, &t);
        };
        let mut all = |params: &[TyParam], parts: Vec<&Ty>| {
            let names = params.iter().map(|q| q.name);
            let types: Vec<(Name, Ty)> = names.zip(args.iter().cloned()).collect();
            parts.into_iter().all(|u| {
                let u = self.part_ty(st, params, &types, &evidence.0, u);
                self.discard(st, 64, &u)
            })
        };
        if let Some(d) = declared(&self.program.structs, name) {
            all(&d.type_params, d.parts().collect())
        } else if let Some(d) = declared(&self.program.enums, name) {
            all(
                &d.type_params,
                d.variants.iter().flat_map(|v| &v.1).collect(),
            )
        } else {
            false
        }
    }

    /// A sealed aggregate is visible only inside the declaring module
    /// or a descendant. Compare components so vault2 cannot open vault.
    pub fn destructible(&self, t: &Ty, module: Option<&str>) -> bool {
        match t {
            Ty::Tuple { .. } => true,
            Ty::Named { name, .. } => declared(&self.program.structs, name).is_some_and(|d| {
                d.sealed.as_deref().is_none_or(|m| {
                    !m.is_empty()
                        && module.is_some_and(|b| {
                            b == m || b.strip_prefix(m).is_some_and(|rest| rest.starts_with("::"))
                        })
                })
            }),
            _ => false,
        }
    }

    pub fn variants(&self, st: &mut Store, t: &Ty) -> Option<Vec<(String, Vec<Ty>)>> {
        match t {
            Ty::Never => Some(vec![]),
            Ty::Bool => Some(vec![("true".into(), vec![]), ("false".into(), vec![])]),
            Ty::Named {
                name,
                args,
                evidence,
                ..
            } => {
                let e = self
                    .program
                    .enums
                    .iter()
                    .find(|d| &d.name == name && !d.union)?;
                self.variants_at(st, Walk::TOP, e, args, &evidence.0)
            }
            _ => None,
        }
    }

    /// The variants of a union type (`types.union`), which has no `case`.
    pub fn union(&self, st: &mut Store, t: &Ty) -> Option<Vec<(String, Vec<Ty>)>> {
        match t {
            Ty::Named {
                name,
                args,
                evidence,
                ..
            } => {
                let e = self
                    .program
                    .enums
                    .iter()
                    .find(|d| &d.name == name && d.union)?;
                self.variants_at(st, Walk::TOP, e, args, &evidence.0)
            }
            _ => None,
        }
    }

    /// The callee is `enter` of a scope trait: a call of the trait's member,
    /// or of the function an implementation of it names for it
    /// (`Kernel.scopeMember`, `core.check.enter`).
    pub fn scope_enter(&self, f: &Callee) -> bool {
        match f {
            Callee::Member { r#trait, m, .. } => {
                m == "enter" && is_scope_trait(self.program, r#trait)
            }
            Callee::Fn { g } => (self.functions.scope_member(g)).is_some_and(|s| s.enter.is_some()),
        }
    }

    /// The callee is `exit` of a scope trait (`core.check.enter.pinned`).
    pub fn scope_exit(&self, f: &Callee) -> bool {
        match f {
            Callee::Member { r#trait, m, .. } => {
                m == "exit" && is_scope_trait(self.program, r#trait)
            }
            Callee::Fn { g } => self.functions.scope_member(g).is_some_and(|s| s.exit),
        }
    }

    /// For a target of `enter` of a scope trait and the logical results it
    /// gave, the `exit` of the same implementation: the member at the same
    /// receiver, or the function the implementation names, at the same
    /// arguments and evidence. The key is its last logical argument: one
    /// that `enter` gave (`Scope`), or was called at (`During`)
    /// (`Kernel.scopeExitOf`, `core.check.enter.pinned`,
    /// `core.check.enter.key`).
    pub fn exit_of(&self, f: &super::Target, keys: &[Tm]) -> Option<super::Target> {
        let callee = match &f.callee {
            Callee::Member {
                r#trait,
                args,
                m,
                indices,
            } if m == "enter" && is_scope_trait(self.program, r#trait) => Callee::Member {
                r#trait: *r#trait,
                args: args.clone(),
                m: "exit".into(),
                indices: indices.clone(),
            },
            Callee::Fn { g } => {
                let d = &self.program.impls[self.functions.scope_member(g)?.enter?];
                Callee::Fn {
                    g: (*lookup(&d.members, "exit")?),
                }
            }
            Callee::Member { .. } => return None,
        };
        Some(super::Target {
            callee,
            types: f.types.clone(),
            indices: f.indices.iter().chain(keys).copied().collect(),
            evidence: f.evidence.clone(),
        })
    }

    pub fn usize(&self) -> u32 {
        self.program.pointer_width.unwrap_or(64)
    }

    fn usize_max(&self) -> u128 {
        usize_max(self.usize())
    }

    /// The same full layout check as a defined C entry. Unit is allowed
    /// separately as a result, never as a parameter or a field.
    pub fn complete(&self, t: &Ty) -> bool {
        super::check::foreign_value(self.program, t, &mut std::collections::HashMap::new())
    }
}

/// A closed term of the logic as a term of the proof kernel: the type or
/// value of a definition.
pub fn lower_closed(st: &mut Store, t: Tm) -> Result<SharedTerm, String> {
    lower_closed_at(st, Program::default().types(), t)
}

/// [`lower_closed`] in a program that declares `types`: a runtime model at
/// one of its model inductives lowers to that inductive's constructors (a
/// model function passed for a run-time type parameter at a struct or enum).
pub fn lower_closed_at(st: &mut Store, types: TypeDecls<'_>, t: Tm) -> Result<SharedTerm, String> {
    let t = lower_in(st, types, &[], t)?;
    Ok(SharedTerm::alone(st, t).expect("lowering leaves kernel terms only"))
}

/// A term under binders named `names`, outermost first: a variable named
/// by one of them is that binder's index.
pub fn lower_under(st: &mut Store, names: &[String], t: Tm) -> Result<Term, String> {
    lower_under_at(st, Program::default().types(), names, t)
}

/// [`lower_under`] in a program that declares `types` ([`lower_closed_at`]).
pub fn lower_under_at(
    st: &mut Store,
    types: TypeDecls<'_>,
    names: &[String],
    t: Tm,
) -> Result<Term, String> {
    let t = lower_in(st, types, names, t)?;
    Ok(stored::unfold(st, t).expect("lowering leaves kernel terms only"))
}

fn lower_in(st: &mut Store, types: TypeDecls<'_>, names: &[String], t: Tm) -> Result<Id, String> {
    let scope = Scope {
        types,
        l: &[],
        names,
        vars: None,
    };
    lower_id(st, &scope, &mut Memo::default(), t)
}

/// `w`, a head normal form, with the definitions opened that take a value
/// apart ([`super::snaps::Eliminator`], [`super::snaps::CHECK`]), as long as
/// the value is a known variant.
fn at_known_variant(env: &mut CheckedLogicEnv, mut w: Id) -> Result<Id, String> {
    while let Some(head) = env.head_constant(w) {
        // what is left where the value is not known
        let (left, with) = match super::snaps::Eliminator::read(&head) {
            Some((ty, by)) if by.defined() => (format!("{ty}.rec"), &[][..]),
            None if head == super::snaps::CHECK => {
                ("Bool.rec".into(), &super::snaps::CHECK_READS[..])
            }
            _ => break,
        };
        let arm = env.whnf_unfolding_with_id_here(w, &head, with)?;
        if env.head_constant(arm).is_some_and(|h| h == left) {
            break;
        }
        w = arm;
    }
    Ok(w)
}

/// What [`embed_named_id`] writes of `t`, a term of the environment, in
/// `scope`.
fn written(env: &mut CheckedLogicEnv, scope: &Scope, t: Id) -> Tm {
    env.in_store(|st| embed_named_id(st, t, scope.names))
}

/// The terms lowered in one scope and the longer ones it grew to
/// ([`Telescope::ids`]).
#[derive(Default)]
struct Ids {
    /// By Core id, those the kernel took in.
    taken: proverb_store::fx::FxMap<Tm, Id>,
    /// The length of the scope now, and the terms taken at each length, in
    /// order.
    length: usize,
    order: Vec<(usize, Tm)>,
    memo: Memo,
}

impl Ids {
    fn at_length(&mut self, length: usize) {
        self.length = length;
        self.memo.at_length(length);
    }

    /// Forget what was lowered in a scope longer than `length`.
    fn cut(&mut self, length: usize) {
        while let Some((_, t)) = self.order.pop_if(|(at, _)| *at > length) {
            self.taken.remove(&t);
        }
        self.memo.cut(length);
    }
}

/// `t` lowered and interned under the kept telescope, once.
fn interned(ids: &mut Ids, env: &mut CheckedLogicEnv, scope: &Scope, t: Tm) -> Result<Id, String> {
    if let Some(&id) = ids.taken.get(&t) {
        return Ok(id);
    }
    let id = env.take_here(|st| lower_id(st, scope, &mut ids.memo, t))?;
    ids.taken.insert(t, id);
    ids.order.push((ids.length, t));
    Ok(id)
}

/// [`interned`] for a type.
fn interned_ty(
    ids: &mut Ids,
    env: &mut CheckedLogicEnv,
    scope: &Scope,
    a: &LogicalTy,
) -> Result<Id, String> {
    match a {
        LogicalTy::Ty { r#type } => interned(ids, env, scope, *r#type),
        _ => env.take_here(|st| lower_ty_id(st, scope, &mut ids.memo, a)),
    }
}

/// The record shape of a tuple or a payload: its components named by
/// position (`Kernel.positional`). Component `i`, written outside the
/// record, is moved under the binders of the `i` components before it.
pub fn positional(st: &mut Store, name: &str, shapes: Vec<Shape>) -> Shape {
    let fields: Vec<(String, Shape)> = shapes
        .into_iter()
        .enumerate()
        .map(|(i, s)| (i.to_string(), super::terms::shift_shape(st, s, i as u32)))
        .collect();
    mk::record_shape(st, name, &fields)
}

/// The variables a case arm binds over a payload of `n` components, the
/// first outermost.
fn arm_binders(st: &mut Store, n: usize) -> Vec<Tm> {
    (0..n).map(|i| mk::bound(st, (n - 1 - i) as u32)).collect()
}

/// The fields of a record shape; none for any other shape.
fn record_fields(st: &Store, s: Shape) -> Vec<(String, Shape)> {
    match st.shape_view(s) {
        ShapeView::Record { fields, .. } => mk::parts_named(st, fields),
        _ => vec![],
    }
}

/// The declaration with each field's mention of a field before it made the
/// bound variable of that field (`ShapeView::Record`), before any argument
/// is put in for a parameter: an argument's variable is never taken for a
/// field (`StructDecl.fieldsBound`).
fn fields_bound(st: &mut Store, d: &StructDecl) -> StructDecl {
    struct Bind<'a> {
        st: &'a mut Store,
        names: Vec<(proverb_store::terms::Sym, u32)>,
    }
    impl super::ids::Ids for Bind<'_> {
        fn tm(&mut self, t: Tm) -> Tm {
            super::terms::bind_names(self.st, t, &self.names, 0)
        }
        fn shape(&mut self, s: Shape) -> Shape {
            super::terms::bind_names_shape(self.st, s, &self.names, 0)
        }
    }
    let mut out = d.clone();
    for j in 1..out.fields.len() {
        let names = d.fields[..j]
            .iter()
            .rev()
            .enumerate()
            .map(|(i, (f, _))| (st.sym(f), i as u32))
            .collect();
        out.fields[j].1.ids(&mut Bind { st, names });
    }
    out
}

#[cfg(test)]
mod image_tests {
    use super::*;
    use crate::chapter13::{Ev, Evidence};

    #[test]
    fn call_arguments_substitute_simultaneously_under_binders() {
        let program = Program::default();
        let st = &mut Store::new();
        let k = Kernel::new(st, &program);
        let x = mk::var(st, "x");
        let y = mk::var(st, "y");
        let old = mk::var(st, "old");
        let inst = Inst {
            types: vec![("T".into(), Ty::Bool)],
            ..Inst::default()
        }
        .bind("x", old)
        .bind("y", x)
        .bind("x", y);
        // The newest value wins, and the two values are exchanged
        // before either substitution can rewrite the other.
        assert_eq!(k.subst_tm(st, &inst, &x), y);
        assert_eq!(k.subst_tm(st, &inst, &y), x);
        let mut body = mk::bound(st, 0);
        for name in ["x", "y", "T"] {
            let arg = mk::var(st, name);
            body = mk::app(st, body, arg);
        }
        let entries = k.terms_of_tm(st, &inst, &body);
        let ty = LogicalTy::Ty {
            r#type: mk::pi(st, x, body),
        };
        assert_eq!(k.subst(st, &inst, &ty), ty.subst(st, &entries));
    }

    #[test]
    fn interned_bindings_preserve_type_priority_and_storage_across_stores() {
        use super::super::tree as tr;
        let p = Program::default();
        let mut initial = Store::new();
        let k = Kernel::new(&mut initial, &p);
        for count in [0, 7, 1] {
            let mut st = Store::new();
            for i in 0..count {
                mk::var(&mut st, &format!("fresh{i}"));
            }
            let key = mk::var(&mut st, "T");
            let inst = Inst {
                types: vec![("T".into(), Ty::Bool)],
                ..Default::default()
            }
            .bind("T", mk::var(&mut st, "shadow"));
            let expected = k.image(&mut st, &Ty::Bool);
            assert_eq!(k.subst_tm(&mut st, &inst, &key), expected);
            let nat = tr::c("Nat", &[]);
            let bytes = tr::id(
                &mut st,
                &tr::list_ty(tr::Elems::ordinary(tr::int_ty(8, false))),
            );
            let tail = tr::id(&mut st, &tr::lam(nat.clone(), tr::lam(nat, tr::bound(3))));
            let rest = mk::lam(&mut st, expected, tail);
            let old = mk::lam(&mut st, bytes, rest);
            assert_eq!(k.storage_term(&mut st, &Ty::Bool), old);
        }
    }

    #[test]
    fn repeated_dictionary_checks_share_a_layout_only_in_the_same_store() {
        let p = Program::default();
        let mut st = Store::new();
        let k = Kernel::new(&mut st, &p);
        let array = |n| Ty::Array {
            elem: Box::new(Ty::Bool),
            len: Len::Lit { n },
        };
        let a = k.layout(&mut st, &array(7));
        for _ in 0..100 {
            assert_eq!(k.layout(&mut st, &array(7)), a);
        }
        let count = || {
            k.types
                .closed
                .borrow()
                .layouts
                .0
                .values()
                .map(Vec::len)
                .sum::<usize>()
        };
        assert_eq!(count(), 1);
        assert_ne!(k.layout(&mut st, &array(8)), a);
        assert_eq!(count(), 2);
        let mut next = Store::new();
        mk::var(&mut next, "other");
        let fresh = Kernel::new(&mut next, &p);
        let expected = fresh.layout(&mut next, &array(7));
        assert_eq!(k.layout(&mut next, &array(7)), expected);
        assert_eq!(count(), 1);
    }

    #[test]
    fn only_the_unchanged_prelude_reuses_admission() {
        let base = crate::chapter13::prelude();
        let p = Program::default().after(base);
        let empty = BTreeSet::new();
        assert_eq!(checked_prelude(&p, &empty), base.definitions.len());
        let mut st = crate::chapter13::new_store();
        admit(&mut st, &p).unwrap();

        let mut changed = p.clone();
        let mut d = changed.definitions.get(0).unwrap().clone();
        d.value = crate::proof_kernel::Term::Bound { index: 0 }.into();
        changed.definitions.set(0, d);
        assert_eq!(checked_prelude(&changed, &empty), 0);
        assert!(admit(&mut st, &changed).is_err());
        assert!(admit_prefix(&mut st, &changed, 1).is_err());

        let mut altered = p.clone();
        altered.inductives.make_mut().swap(0, 1);
        assert_eq!(checked_prelude(&altered, &empty), 0);
        let mut reserved = p.clone();
        reserved.reserved.push(base.inductives[0].name.clone());
        assert_eq!(checked_prelude(&reserved, &empty), 0);
        let waiting = BTreeSet::from([base.inductives[0].name.clone()]);
        assert_eq!(checked_prelude(&p, &waiting), 0);

        let mut extra = p;
        let mut d = extra.definitions.get(0).unwrap().clone();
        d.name = "not_in_the_prelude".into();
        d.value = crate::proof_kernel::Term::Bound { index: 0 }.into();
        extra.definitions.push(d);
        assert_eq!(checked_prelude(&extra, &empty), base.definitions.len());
        assert!(admit(&mut st, &extra).is_err());
    }

    fn named(name: &str, args: Vec<Ty>, evidence: Evidence) -> Ty {
        Ty::Named {
            name: name.into(),
            args: args.into(),
            indices: List::new(),
            evidence,
        }
    }

    /// `struct Two<T> { a: T, b: T }`, 40 deep: read once for each field, the
    /// innermost type would be read 2^40 times.
    #[test]
    fn a_nested_type_is_read_once_per_level() {
        let mut program = crate::chapter13::prelude().clone();
        let two = serde_json::json!({
            "name": "Two",
            "typeParams": [{ "name": "T", "bounds": [] }],
            "indices": [],
            "fields": [
                ["a", { "param": { "name": "T" } }],
                ["b", { "param": { "name": "T" } }],
            ],
            "plain": true,
        });
        program.structs.push(serde_json::from_value(two).unwrap());
        let st = &mut crate::chapter13::new_store();
        let library = crate::chapter13::prelude();
        let program = crate::chapter13::snaps::with_snapshots(st, &program, library);
        let k = Kernel::new(st, &program);
        let nested = (0..40).fold(Ty::Bool, |t, _| named("Two", vec![t], Evidence::default()));
        assert!(k.shape_of_ty(st, &nested).is_some());
    }

    /// Types that differ only in their evidence are equal, and still have an
    /// image each.
    #[test]
    fn an_image_is_kept_for_the_evidence_it_was_made_with() {
        let with = |by: &str| {
            let e = Ev::Impl {
                name: by.into(),
                types: List::new(),
                indices: List::new(),
                reqs: List::new(),
            };
            named("Two", vec![Ty::Bool], Evidence([e].into()))
        };
        let (one, other) = (with("one"), with("other"));
        assert_eq!(one, other);
        let program = crate::chapter13::prelude().clone();
        let st = &mut crate::chapter13::new_store();
        let k = Kernel::new(st, &program);
        let [a, b, c] = [1, 2, 3].map(|n| Some(mk::nat(st, n)));
        let mut once = |fuel, t, found| k.once(st, |k| &mut k.models, (fuel, 0), t, |_| found);
        assert_eq!(once(1, &one, a), a);
        assert_eq!(once(1, &other, b), b);
        assert_eq!(once(1, &one, None), a);
        assert_eq!(once(1, &other, None), b);
        assert_eq!(once(2, &one, c), c);
    }
}

#[cfg(test)]
mod graph_tests {
    use super::*;

    /// The kernel's variables for `names`, each a number, in a telescope of
    /// their own.
    fn numbers(env: &mut CheckedLogicEnv, names: &[String]) -> Vec<Id> {
        env.set_telescope(0, &[]).unwrap();
        let nat = env.in_store(|st| mk::c(st, "Nat", &[]).0);
        let bind = |_| env.bind_stored(nat, None).unwrap();
        names.iter().map(bind).collect()
    }

    /// `t` with its variables named directly is what the kernel makes of `t`
    /// with their indices.
    fn compare(env: &mut CheckedLogicEnv, st: &mut Store, names: &[String], t: Tm) {
        env.with_store(st, |env| {
            let program = Program::default();
            let vars = numbers(env, names);
            let at = |vars| Scope {
                types: program.types(),
                l: &[],
                names,
                vars,
            };
            let got = interned(&mut Ids::default(), env, &at(Some(&vars)), t);
            let expected = env.take_here(|st| lower_id(st, &at(None), &mut Memo::default(), t));
            assert_eq!(got, expected);
        });
    }

    /// Whatever contexts a kernel was asked about before, and in whatever
    /// order, it answers as a kernel does that is asked for the first time.
    #[test]
    fn answers_do_not_depend_on_the_contexts_asked_about_before() {
        let program = crate::chapter13::prelude();
        let st = &mut crate::chapter13::new_store();
        let used = Kernel::new(st, program);
        let (nat, bool) = (mk::c(st, "Nat", &[]), mk::c(st, "Bool", &[]));
        let zero = mk::nat(st, "0");
        let names: Vec<String> = (0..12).map(|i| format!("x{i}")).collect();
        let vars: Vec<Tm> = names.iter().map(|x| mk::var(st, x)).collect();
        let mut seed = 5u32;
        let mut draw = |n: usize| {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            (seed >> 8) as usize % n
        };
        let mut scopes = [vec![], vec![], vec![]];
        for _ in 0..600 {
            let l = &mut scopes[draw(3)];
            if draw(6) == 0 {
                l.truncate(draw(l.len() + 1));
            }
            while l.len() < 12 && draw(3) > 0 {
                let r#type = [nat, bool][draw(2)];
                let ty = LogicalTy::Ty { r#type };
                // a variable of an earlier entry, or of none, whose type may
                // be another: the context is then refused
                let value = [zero, vars[draw(l.len() + 1)]][draw(2)];
                let entry = match draw(8) {
                    0 => LogicalTy::Defined {
                        r#type: std::sync::Arc::new(ty),
                        value,
                    },
                    _ => ty,
                };
                l.push((names[l.len()].clone(), entry));
            }
            let t = vars[draw(12)];
            let new = used.shared().worker()();
            assert_eq!(used.type_of(st, l, &t), new.type_of(st, l, &t), "{l:?}");
            let a = LogicalTy::Ty { r#type: nat };
            assert_eq!(used.check(st, l, &t, &a), new.check(st, l, &t, &a));
        }
    }

    /// A program over a library is admitted, or refused for the same
    /// reason, as when all of its declarations are read in afresh, whatever
    /// inductive types it adds.
    #[test]
    fn a_program_over_a_library_is_admitted_as_it_is_afresh() {
        use crate::proof_kernel::{Ctor, Inductive};
        let c = |name: &str, level: &[u32]| Term::Constant {
            name: name.into(),
            levels: level.iter().copied().map(Into::into).collect(),
        };
        let over = |domain, body| Term::Pi {
            domain: Box::new(domain),
            body: Box::new(body),
        };
        // `name`, made from one value of `field`
        let holder = |name: &str, field: Term, after: Option<&str>| Inductive {
            level_params: 0,
            group: vec![],
            name: name.into(),
            params: 0,
            r#type: Term::Sort { level: 1.into() }.into(),
            ctors: vec![Ctor {
                name: format!("{name}.mk"),
                r#type: over(field, c(name, &[])).into(),
            }],
            after: after.map(str::to_string),
        };
        let define = |name: &str, r#type: Term, value: Term| Definition {
            level_params: 0,
            name: name.into(),
            r#type: r#type.into(),
            value: value.into(),
            opaque_body: false,
        };
        let is_type = |name: &str, value| define(name, Term::Sort { level: 1.into() }, value);
        let nat = || c("Nat", &[]);
        let mut library = crate::chapter13::prelude().clone();
        library.inductives.push(holder("Lib", nat(), None));
        library.definitions.push(is_type("Size", nat()));
        library.definitions.push(is_type("Wide", c("Size", &[])));
        library
            .inductives
            .push(holder("Late", c("Wide", &[]), Some("Wide")));
        library.freeze();
        let mut st = crate::chapter13::new_store();
        let kernel = LibraryKernel::admit(&mut st, &library).unwrap();
        let mut st = Store::over_sealed(std::sync::Arc::new(st));
        let uses = |of: &str| is_type("Uses", c(of, &[]));
        let (mut accepted, mut quick) = (0, 0);
        for (inductives, definitions) in [
            (vec![], vec![]),
            (vec![], vec![uses("Size")]),
            (vec![holder("A", nat(), None)], vec![uses("A")]),
            (vec![holder("A", c("Lib", &[]), None)], vec![uses("A")]),
            (
                vec![holder("A", nat(), None), holder("B", c("A", &[]), None)],
                vec![uses("B")],
            ),
            // a type that comes after a definition of the program
            (
                vec![holder("A", c("Uses", &[]), Some("Uses"))],
                vec![uses("Size"), is_type("Then", c("A", &[]))],
            ),
            (
                vec![holder("A", nat(), Some("Uses"))],
                vec![is_type("Uses", c("A", &[]))],
            ),
            (vec![holder("A", nat(), Some("Missing"))], vec![]),
            // one that rests on a definition of the library
            (vec![holder("A", c("Size", &[]), None)], vec![uses("A")]),
            (vec![holder("A", nat(), Some("Size"))], vec![uses("A")]),
            (vec![holder("A", c("Size", &[]), Some("Size"))], vec![]),
            (vec![holder("A", c("Late", &[]), Some("Wide"))], vec![]),
            (
                vec![
                    holder("A", c("B", &[]), Some("Wide")),
                    holder("B", c("Size", &[]), Some("Size")),
                ],
                vec![uses("A")],
            ),
            // one that rests on a declaration after its place
            (vec![holder("A", c("Wide", &[]), Some("Size"))], vec![]),
            (vec![holder("A", c("Late", &[]), Some("Size"))], vec![]),
            (vec![holder("A", c("Late", &[]), None)], vec![]),
            (
                vec![
                    holder("A", c("B", &[]), Some("Size")),
                    holder("B", nat(), Some("Wide")),
                ],
                vec![],
            ),
            // a name the library has
            (vec![holder("Lib", nat(), None)], vec![]),
            (vec![holder("Size", nat(), None)], vec![]),
            (vec![holder("Nat", nat(), None)], vec![]),
            (vec![holder("A", nat(), None)], vec![is_type("A", nat())]),
            (vec![], vec![is_type("Lib.mk", nat())]),
            // one that is no type
            (vec![holder("A", c("Nat.zero", &[]), None)], vec![]),
        ] {
            let mut p = library.clone();
            p.inductives.extend(inductives);
            p.definitions.extend(definitions);
            let nd = library.definitions.len();
            let afresh = admit_after(&mut st, &p, nd);
            let extended = kernel.extended(&mut st, &p, &BTreeSet::new());
            let at = format!(
                "{:?} {:?}",
                p.inductives.last(),
                p.definitions.iter().last().map(|d| &d.name)
            );
            match (afresh, extended) {
                (Ok(mut afresh), Ok(mut extended)) => {
                    accepted += 1;
                    let (is, rs) = (p.inductives.iter(), p.reserved.iter());
                    assert!(extended.declared_after(&st, is, rs), "{at}");
                    for d in p.definitions.iter() {
                        let [x, y] = [&mut afresh, &mut extended].map(|env| {
                            env.with_store(&mut st, |env| env.body_of(&d.name, &mut |_| ()))
                        });
                        assert_eq!(x, y, "{at}: {}", d.name);
                    }
                    let added = p.inductives.iter().skip(library.inductives.len());
                    let mut env = kernel.env.fork();
                    let declared = env.with_store(&mut st, |env| env.declare(added.cloned()));
                    quick += usize::from(declared.is_ok());
                }
                (Err(afresh), Err(extended)) => {
                    assert_eq!(format!("{afresh:?}"), format!("{extended:?}"), "{at}");
                }
                (afresh, extended) => {
                    panic!("{at}: {:?} but {:?}", afresh.err(), extended.err())
                }
            }
        }
        assert_eq!((accepted, quick), (10, 10));
    }

    #[test]
    fn shared_names_depend_on_the_telescope_and_depth() {
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let st = &mut Store::new();
        let x = mk::var(st, "x");
        let y = mk::var(st, "y");
        let inner = mk::lam(st, x, x);
        let term = mk::let_e(st, x, inner, inner);
        let mut terms = vec![
            term,
            x,
            y,
            mk::bound(st, 3),
            mk::nat(st, "003"),
            mk::c(st, "Nat", &[]),
        ];
        // Bounded random graphs. The same node can occur as a domain,
        // value and body, with different numbers of intervening binders.
        let mut seed = 17u32;
        let mut draw = |len: usize| {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            (seed >> 8) as usize % len
        };
        for _ in 0..100 {
            let mut next = || terms[draw(terms.len())];
            let (a, b, c) = (next(), next(), next());
            terms.push(match draw(4) {
                0 => mk::app(st, a, b),
                1 => mk::lam(st, a, b),
                2 => mk::pi(st, a, b),
                _ => mk::let_e(st, a, b, c),
            });
        }
        for names in [
            vec!["x".into(), "y".into()],
            vec!["x".into(), "y".into(), "x".into()],
        ] {
            for &t in &terms {
                compare(&mut env, st, &names, t);
            }
        }
        for bad in [
            mk::hole(st, 2),
            x,
            mk::c(st, "Nat", &[1]),
            mk::c(st, "Unknown", &[]),
        ] {
            compare(&mut env, st, &[], bad);
        }
    }

    /// A body's context whose terms are all the library's is still lowered to
    /// terms of the body's own store.
    #[test]
    fn a_lowered_context_goes_with_the_store_it_was_lowered_in() {
        let mut lib = crate::chapter13::new_store();
        let k = Kernel::new(&mut lib, crate::chapter13::prelude());
        let name = k.program.definitions.iter().next().unwrap().name.clone();
        let nat = mk::c(&mut lib, "Nat", &[]);
        let n = mk::var(&mut lib, "n");
        let many = mk::nat(&mut lib, "123456789");
        let prop = nat_lt(&mut lib, n, many);
        let h = mk::var(&mut lib, "h");
        let lib = std::sync::Arc::new(lib);
        let holds = LogicalTy::Ty { r#type: prop };
        let l = [
            ("n".to_string(), LogicalTy::Ty { r#type: nat }),
            ("h".to_string(), holds.clone()),
        ];
        for _ in 0..2 {
            let st = &mut Store::over_sealed(lib.clone());
            // another question comes first in the second body
            k.statement(st, &name);
            assert!(k.has_type(st, &l, &h, &holds));
        }
    }

    /// Two bodies each have a store over the library's, so an id one gave a
    /// term can be another term's in the other.
    #[test]
    fn a_context_goes_with_the_store_its_terms_were_made_in() {
        let mut lib = crate::chapter13::new_store();
        let k = Kernel::new(&mut lib, crate::chapter13::prelude());
        let nat = mk::c(&mut lib, "Nat", &[]);
        let n = mk::var(&mut lib, "n");
        let lib = std::sync::Arc::new(lib);
        let mut ids = vec![];
        // large, so that each is a symbol of its store
        for value in ["17000000000", "23000000000"] {
            let st = &mut Store::over_sealed(lib.clone());
            let value = mk::nat(st, value);
            let l = [(
                "n".to_string(),
                LogicalTy::Defined {
                    r#type: LogicalTy::Ty { r#type: nat }.into(),
                    value,
                },
            )];
            assert!(k.same(st, &l, &n, &value));
            ids.push(value);
        }
        assert_eq!(ids[0], ids[1], "the test needs one id for both values");
        // under the first body's `n` the second's value is another number
        let st = &mut Store::over_sealed(lib);
        let first = mk::nat(st, "17000000000");
        let second = mk::nat(st, "23000000000");
        let l = [(
            "n".to_string(),
            LogicalTy::Defined {
                r#type: LogicalTy::Ty { r#type: nat }.into(),
                value: first,
            },
        )];
        assert!(k.same(st, &l, &n, &first) && !k.same(st, &l, &n, &second));
    }

    /// A context of the library's own terms is lowered in the store of the
    /// body that first uses it, so the next body's cannot start from it.
    #[test]
    fn a_library_context_is_lowered_again_for_the_next_body() {
        let mut lib = crate::chapter13::new_store();
        let k = Kernel::new(&mut lib, crate::chapter13::prelude());
        let nat = mk::c(&mut lib, "Nat", &[]);
        let n = mk::var(&mut lib, "n");
        let eq = mk::c(&mut lib, "Eq", &[1]);
        // no term of the library's lowers to this one
        let own = mk::nat(&mut lib, "987654321");
        let add = mk::c(&mut lib, "Nat.add", &[]);
        let more = apps(&mut lib, add, [n, own]);
        let says = apps(&mut lib, eq, [nat, more, n]);
        let l = [
            ("n".to_string(), LogicalTy::Ty { r#type: nat }),
            ("h".to_string(), LogicalTy::Ty { r#type: says }),
        ];
        let h = mk::var(&mut lib, "h");
        let lib = std::sync::Arc::new(lib);
        for body in 0..3 {
            let st = &mut Store::over_sealed(lib.clone());
            assert_eq!(k.check(st, &l, &h, &l[1].1), Ok(()), "body {body}");
        }
    }

    /// The same for terms of the library's that name no variable, whatever
    /// the context: what they were lowered to went with the first body.
    #[test]
    fn a_library_term_is_lowered_again_for_the_next_body() {
        let mut lib = crate::chapter13::new_store();
        let k = Kernel::new(&mut lib, crate::chapter13::prelude());
        // the snapshot types of three tuples
        let [a, b, c] = [("Nat", "Bool"), ("Bool", "Nat"), ("Nat", "Nat")].map(|(x, y)| {
            let parts = [x, y].map(|t| {
                let t = mk::c(&mut lib, t, &[]);
                mk::scalar(&mut lib, t)
            });
            let s = positional(&mut lib, "", parts.to_vec());
            mk::shape_ty(&mut lib, s)
        });
        let lib = std::sync::Arc::new(lib);
        for (first, then) in [(a, b), (b, a), (c, b), (a, c)] {
            let st = &mut Store::over_sealed(lib.clone());
            assert!(!k.same(st, &[], &first, &then));
        }
    }

    #[test]
    fn repeated_subgraphs_stay_shared() {
        let st = &mut Store::new();
        let mut t = mk::var(st, "x");
        for _ in 0..32 {
            t = mk::app(st, t, t);
        }
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        env.with_store(st, |env| {
            let program = Program::default();
            let names = ["x".to_string()];
            let vars = numbers(env, &names);
            let expected = env.in_store(|st| (0..32).fold(vars[0], |e, _| st.app(e, e)));
            let scope = Scope {
                types: program.types(),
                l: &[],
                names: &names,
                vars: Some(&vars),
            };
            let out = interned(&mut Ids::default(), env, &scope, t);
            assert_eq!(out, Ok(expected));
        });
    }

    #[test]
    fn the_same_id_in_an_unrelated_store_is_new_input() {
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let mut a = Store::new();
        let mut b = Store::new();
        let good = mk::c(&mut a, "Nat", &[]);
        let bad = mk::c(&mut b, "Unknown", &[]);
        assert_eq!(good, bad);
        compare(&mut env, &mut a, &[], good);
        compare(&mut env, &mut b, &[], bad);
    }
}
