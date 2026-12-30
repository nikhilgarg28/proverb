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
use super::lookup::declared;
use super::lower::{Closed, Memo, Scope, lower_id, lower_ty_id};
use super::terms::{ShapeId, ShapeView, Terms, TmId, View, mk};
use super::{
    Bound, Callee, Const, EnumDecl, Ev, Integer, Len, List, LogicalTy, Name, Program, Shape,
    StructDecl, Tm, Ty, TyParam, exactly,
};
use crate::layered::LayeredVec;
use crate::proof_kernel::{AdmissionReuse, CheckedLogicEnv, Definition, Inductive, Term, stored};
use crate::runtime_model;
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Store, Sym};
use std::borrow::Cow;
use std::cell::RefCell;
use std::rc::Rc;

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

impl Len {
    /// The parameter the length is, if it is one.
    pub fn param(&self) -> Option<&str> {
        match self {
            Self::Word { name, .. } | Self::Param { name } => Some(name),
            Self::Lit { .. } => None,
        }
    }

    /// The length with the parameters `s` names replaced (`Len.subst`).
    /// An index that is no length leaves the name, which could then be
    /// read as another variable of the scope the index is from, so
    /// whoever puts indices in asks [`lens_given`] first.
    fn subst(&self, st: &Store, s: &[(String, Tm)]) -> Self {
        self.param()
            .and_then(|x| lookup(s, x))
            .and_then(|&t| self.at_index(st, t))
            .unwrap_or_else(|| self.clone())
    }

    /// Decode a checked array index. A word literal is a bounded
    /// natural, the value field of a PSigma constructor.
    pub fn at_index(&self, st: &Store, t: Tm) -> Option<Self> {
        if let Self::Word { width, .. } = self {
            if let Some(x) = mk::as_var(st, t) {
                return Some(Self::Word {
                    name: x.to_owned(),
                    width: *width,
                });
            }
            let View::App { f, .. } = st.tm_view(t) else {
                return None;
            };
            let View::App { f, a } = st.tm_view(f) else {
                return None;
            };
            let View::App { f, .. } = st.tm_view(f) else {
                return None;
            };
            let View::App { f, .. } = st.tm_view(f) else {
                return None;
            };
            if mk::as_const(st, f)? != "PSigma.mk" {
                return None;
            }
            let View::Nat { n } = st.tm_view(a) else {
                return None;
            };
            let n: u64 = st.name(n).parse().ok()?;
            return (*width == 64 || (*width == 32 && u32::try_from(n).is_ok()))
                .then_some(Self::Lit { n });
        }
        match st.tm_view(t) {
            View::Nat { n } => Some(Self::Lit {
                n: st.name(n).parse().ok()?,
            }),
            View::Var { x } => Some(Self::Param {
                name: st.name(x).to_owned(),
            }),
            _ => None,
        }
    }
}

/// Each array length in `tys` that is a parameter `s` names has an index
/// there that is itself a length: a literal or a parameter
/// (`core.syntax.types`, `lensGiven`).
pub fn lens_given<'t>(
    st: &Store,
    s: &[(String, Tm)],
    tys: impl IntoIterator<Item = &'t Ty>,
) -> bool {
    s.is_empty()
        || tys.into_iter().all(|t| {
            t.all_lens(&mut |n| {
                n.param()
                    .and_then(|x| lookup(s, x))
                    .is_none_or(|&t| n.at_index(st, t).is_some())
            })
        })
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
    pub fn bind(&self, x: &str, t: Tm) -> Inst {
        let mut terms = Vec::with_capacity(self.terms.len() + 1);
        terms.push((x.to_string(), t));
        terms.extend(self.terms.iter().cloned());
        Inst {
            types: self.types.clone(),
            terms,
            params: self.params.clone(),
            evidence: self.evidence.clone(),
        }
    }
}

/// The type parameters a trait's member signatures are written over:
/// `Self`, bounded by the trait at its own parameters, then those
/// parameters (`Kernel.TraitDecl.lead`).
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
    apps(
        st,
        t.interface,
        std::iter::once(me).chain(args).chain(assocs).chain(dicts),
    )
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
        name: name.to_string(),
        type_params: (0..n)
            .map(|j| TyParam {
                name: format!("A{j}").into(),
                bounds: vec![Bound::new(i)],
                maybe_linear: false,
                copy: false,
                phantom: false,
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
        assoc_evidence: vec![],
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
        types: i
            .type_params
            .iter()
            .map(|q| Ty::Param { name: q.name })
            .collect(),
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
        name: "Self".into(),
        bounds: vec![Bound {
            r#trait: t.name.clone().into(),
            args: t.params.iter().map(|p| Ty::Param { name: (*p) }).collect(),
            indices: indices.into(),
            bindings: List::new(),
        }],
        // Any type may implement a trait, linear ones included: a default
        // body never drops a `Self` value.
        maybe_linear: true,
        copy: false,
        phantom: false,
    })
    .chain(t.params.iter().map(|p| TyParam {
        name: (*p),
        bounds: vec![],
        maybe_linear: false,
        copy: false,
        phantom: false,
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
        .chain(sig.needs.iter_mut().map(|n| &mut n.name))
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

fn is_final(x: &str) -> bool {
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

/// A closed kernel term as a term of the logic: the same nodes.
pub fn embed(st: &mut Store, t: &Term) -> Tm {
    Tm::from(crate::proof_kernel::stored::intern(st, t).expect("a kernel term fits the store"))
}

/// An open kernel term under the binders `names` (the last innermost) as
/// a term of the logic: its free indices name those binders. A part the
/// term repeats is read once.
fn embed_named_id(st: &mut Store, t: Tm, names: &[String]) -> Tm {
    fn go(
        st: &mut Store,
        t: Tm,
        names: &[String],
        depth: u32,
        memo: &mut FxMap<(Tm, u32), Tm>,
    ) -> Tm {
        if st.info(t.0).loose() <= depth {
            return t;
        }
        let view = st.tm_view(t);
        if let View::Bound { i } = view {
            // looser than `depth`, so free
            let j = (i - depth) as usize;
            return match names.len().checked_sub(j + 1) {
                Some(k) => mk::var(st, &names[k]),
                None => t,
            };
        }
        if let Some(&r) = memo.get(&(t, depth)) {
            return r;
        }
        let r = match view {
            View::App { f, a } => {
                let f = go(st, f, names, depth, memo);
                let a = go(st, a, names, depth, memo);
                app(st, f, a)
            }
            View::Lam { domain, body } => {
                let d = go(st, domain, names, depth, memo);
                let b = go(st, body, names, depth + 1, memo);
                mk::lam(st, d, b)
            }
            View::Pi { domain, body } => {
                let d = go(st, domain, names, depth, memo);
                let b = go(st, body, names, depth + 1, memo);
                mk::pi(st, d, b)
            }
            View::LetE { ty, value, body } => {
                let ty = go(st, ty, names, depth, memo);
                let v = go(st, value, names, depth, memo);
                let b = go(st, body, names, depth + 1, memo);
                mk::let_e(st, ty, v, b)
            }
            _ => t,
        };
        memo.insert((t, depth), r);
        r
    }
    go(st, t, names, 0, &mut FxMap::default())
}

pub(crate) fn kc(name: &str, levels: &[u32]) -> Term {
    Term::Constant {
        name: name.to_string(),
        levels: levels.to_vec(),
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

/// `value <= max` for two numerals, by the recursor at `d := max - value`.
pub(super) fn numeral_le(value: u128, max: u128) -> Term {
    let v = knat(value);
    let le = |hi: Term| kapps(kc("Nat.le", &[]), [v.clone(), hi]);
    let add = |d: Term| kapps(kc("Nat.add", &[]), [v.clone(), d]);
    let motive = Term::Lam {
        domain: Box::new(kc("Nat", &[])),
        body: Box::new(le(add(Term::Bound { index: 0 }))),
    };
    let step = Term::Lam {
        domain: Box::new(kc("Nat", &[])),
        body: Box::new(Term::Lam {
            domain: Box::new(le(add(Term::Bound { index: 0 }))),
            body: Box::new(kapps(
                kc("Nat.le.step", &[]),
                [
                    v.clone(),
                    add(Term::Bound { index: 1 }),
                    Term::Bound { index: 0 },
                ],
            )),
        }),
    };
    kapps(
        kc("Nat.rec", &[0]),
        [
            motive,
            Term::App {
                r#fn: Box::new(kc("Nat.le.refl", &[])),
                arg: Box::new(v.clone()),
            },
            step,
            knat(max.saturating_sub(value)),
        ],
    )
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

/// `List E`.
pub fn list_ty(st: &mut Store, e: Tm) -> Tm {
    let l = c(st, "List", &[]);
    app(st, l, e)
}

/// `len E xs`.
pub fn list_len(st: &mut Store, e: Tm, xs: Tm) -> Tm {
    let f = c(st, "List.length", &[]);
    apps(st, f, [e, xs])
}

/// What an array's snapshot proves of its list: `fun l => len E l = n`.
pub fn array_range(st: &mut Store, e: Tm, n: Tm) -> Tm {
    let domain = list_ty(st, e);
    let (nat, b0) = (c(st, "Nat", &[]), mk::bound(st, 0));
    let len = list_len(st, e, b0);
    let body = eq(st, nat, len, n);
    mk::lam(st, domain, body)
}

/// A sequence's snapshot type: its list of elements of snapshot type `E`
/// with the proof that `R` holds of it, as an integer's snapshot is its
/// value with the proof of its range (`Kernel.seqTy`).
pub fn seq_ty(st: &mut Store, e: Tm, r: Tm) -> Tm {
    let f = c(st, "PSigma", &[1, 0]);
    let l = list_ty(st, e);
    apps(st, f, [l, r])
}

/// The two parts of a sequence's snapshot written as a pair.
fn seq_pair(st: &Store, x: Tm) -> Option<(Tm, Tm)> {
    let app = |t: Tm| match st.tm_view(t) {
        View::App { f, a } => Some((f, a)),
        _ => None,
    };
    let (f, h) = app(x)?;
    let (f, l) = app(f)?;
    let (f, _) = app(f)?;
    let (f, _) = app(f)?;
    match st.tm_view(f) {
        View::Const { name, .. } if st.name(name) == "PSigma.mk" => Some((l, h)),
        _ => None,
    }
}

/// The list of a sequence's snapshot `x`: of a pair its first part, so that
/// the content of a place written over and over holds each earlier one once
/// and not once for every projection of it.
pub fn seq_list(st: &mut Store, e: Tm, r: Tm, x: Tm) -> Tm {
    if let Some((l, _)) = seq_pair(st, x) {
        return l;
    }
    let f = c(st, "PSigma.fst", &[1, 0]);
    let l = list_ty(st, e);
    apps(st, f, [l, r, x])
}

/// The proof a sequence's snapshot `x` carries, of `R` at its list.
pub fn seq_proof(st: &mut Store, e: Tm, r: Tm, x: Tm) -> Tm {
    if let Some((_, h)) = seq_pair(st, x) {
        return h;
    }
    let f = c(st, "PSigma.snd", &[1, 0]);
    let l = list_ty(st, e);
    apps(st, f, [l, r, x])
}

/// A sequence's snapshot from its list `l` and a proof `h` of `R l`.
pub fn seq_mk(st: &mut Store, e: Tm, r: Tm, l: Tm, h: Tm) -> Tm {
    let f = c(st, "PSigma.mk", &[1, 0]);
    let lt = list_ty(st, e);
    apps(st, f, [lt, r, l, h])
}

/// The snapshot type of an array of `n` elements of snapshot type `E`: its
/// list with the proof of its length.
pub fn array_ty(st: &mut Store, e: Tm, n: Tm) -> Tm {
    let r = array_range(st, e, n);
    seq_ty(st, e, r)
}

/// The list of an array's snapshot `x`.
pub fn array_list(st: &mut Store, e: Tm, n: Tm, x: Tm) -> Tm {
    let r = array_range(st, e, n);
    seq_list(st, e, r, x)
}

/// What a slice's snapshot proves of its list: its length fits `usize`
/// (`core.check.len`), so that `len(&p)` has a `usize` content.
pub fn slice_range(st: &mut Store, width: u32, e: Tm) -> Tm {
    let domain = list_ty(st, e);
    let fits = c(st, &fits_name(width, false), &[]);
    let b0 = mk::bound(st, 0);
    let len = list_len(st, e, b0);
    let body = app(st, fits, len);
    mk::lam(st, domain, body)
}

/// An index model as written: of a constant's, `PSigma.fst (PSigma.mk n _)`,
/// the numeral `n` (`indexNumeral`).
fn index_numeral(st: &Store, t: Tm) -> Tm {
    let app = |t: Tm| match st.tm_view(t) {
        View::App { f, a } => Some((f, a)),
        _ => None,
    };
    let value = || {
        let (f, pair) = app(t)?;
        let (f, _) = app(f)?;
        let (f, _) = app(f)?;
        match st.tm_view(f) {
            View::Const { name, .. } if st.name(name) == "PSigma.fst" => seq_pair(st, pair),
            _ => None,
        }
    };
    value().map_or(t, |(n, _)| n)
}

/// The range `lo..hi` covers an array of length `n` (`rangeCovers`,
/// `core.check.element`): `lo` is the numeral 0 and `hi` is `n`, by their
/// form.
pub fn covers(st: &mut Store, lo: Tm, hi: Tm, n: Tm) -> bool {
    index_numeral(st, lo) == mk::nat(st, 0) && index_numeral(st, hi) == index_numeral(st, n)
}

/// `fits (len xs)` from `had : len xs = n` and `f : fits n`, by the
/// prelude's lemmas, so that the proof holds `xs` only in its length.
fn whole_fits(st: &mut Store, max: Tm, e: Tm, xs: Tm, n: Tm, had: Tm, f: Tm) -> Tm {
    let len = list_len(st, e, xs);
    let of_eq = c(st, "Nat.le_of_eq'", &[]);
    let le = apps(st, of_eq, [len, n, had]);
    let trans = c(st, "Nat.le_trans", &[]);
    apps(st, trans, [len, n, max, le, f])
}

/// The snapshot type of a slice of elements of snapshot type `E`.
pub fn slice_ty(st: &mut Store, width: u32, e: Tm) -> Tm {
    let r = slice_range(st, width, e);
    seq_ty(st, e, r)
}

/// `f` applied to each element of `xs : List E`, a `List M`, by the list's
/// recursor. `E`, `M` and `f` are closed under the binders it adds.
pub fn list_map(st: &mut Store, e: Tm, m: Tm, f: Tm, xs: Tm) -> Tm {
    let (le, lm) = (list_ty(st, e), list_ty(st, m));
    let motive = mk::lam(st, le, lm);
    let nil = c(st, "List.Nil", &[]);
    let nil = app(st, nil, m);
    let cons = c(st, "List.Cons", &[]);
    let (b2, b0) = (mk::bound(st, 2), mk::bound(st, 0));
    let fx = app(st, f, b2);
    let step = apps(st, cons, [m, fx, b0]);
    let step = mk::lam(st, lm, step);
    let step = mk::lam(st, le, step);
    let step = mk::lam(st, e, step);
    let rec = c(st, "List.rec", &[1]);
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
        super::terms::fill(st, self, fs)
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

    fn fill(self, st: &mut Store, fs: &[(u32, Tm)]) -> Shape {
        ShapeId(TmId(self.0).fill(st, fs).0)
    }

    fn any_var(self, st: &Store, p: &dyn Fn(&str) -> bool) -> bool {
        TmId(self.0).any_var(st, p)
    }

    /// The snapshot type as a term.
    pub fn as_type(st: &mut Store, shape: Option<Shape>) -> Tm {
        match shape {
            Some(s) => match st.shape_view(s) {
                ShapeView::Scalar { r#type } | ShapeView::Proof { prop: r#type } => r#type,
                _ => mk::shape_ty(st, s),
            },
            None => mk::unrepresented(st, "the snapshot type of this type"),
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
        match self {
            LogicalTy::Ty { r#type } => LogicalTy::Ty {
                r#type: r#type.fill(st, fs),
            },
            LogicalTy::Snap { s } => LogicalTy::Snap { s: s.fill(st, fs) },
            LogicalTy::Defined { r#type, value } => LogicalTy::Defined {
                r#type: std::sync::Arc::new(r#type.fill(st, fs)),
                value: value.fill(st, fs),
            },
            t => t.clone(),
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
            Ty::ExternFn { params, ret } => Ty::ExternFn {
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
            Ty::Logical { ty } => Ty::Logical {
                ty: ty.map_free(st, d, f),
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
                            .map(|(i, args)| {
                                (*i, args.iter().map(|u| u.map_free(st, d, f)).collect())
                            })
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
        let n = i as u32;
        elems[i].map_free(st, 0, &mut |st, j, d| {
            if j < n {
                mk::var(st, &field_name(&(i - 1 - j as usize).to_string()))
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
            Ty::ExternFn { params, ret } => Ty::ExternFn {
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
                        let bounds = bounds
                            .iter()
                            .map(|(i, args)| (*i, all(st, args, f).into()))
                            .collect();
                        (bounds, *d)
                    })
                    .collect(),
                logicals: logicals.clone(),
                body: Box::new(body.map_ev(st, f)),
            },
            _ => self.clone(),
        }
    }

    /// The type with type parameters replaced and the terms in it substituted.
    /// The type with type parameters replaced, its terms and array lengths
    /// as they are.
    pub fn subst_types(&self, types: &[(Name, Ty)]) -> Ty {
        if types.is_empty() {
            return self.clone();
        }
        self.subst_types_lens(types, &Len::clone)
    }

    /// The type with type parameters replaced and `ln` applied to its array
    /// lengths, its terms as they are. A type put in for a parameter is the
    /// caller's own, so nothing in it is replaced.
    pub fn subst_types_lens(&self, types: &[(Name, Ty)], ln: &dyn Fn(&Len) -> Len) -> Ty {
        let one = |t: &Ty| Box::new(t.subst_types_lens(types, ln));
        let all = |ts: &[Ty]| {
            ts.iter()
                .map(|t| t.subst_types_lens(types, ln))
                .collect::<Vec<_>>()
        };
        match self {
            Ty::Ptr { target } => Ty::Ptr {
                target: one(target),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: one(elem),
                len: ln(len),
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
            Ty::ExternFn { params, ret } => Ty::ExternFn {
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
                        let bounds = bounds.iter().map(|(i, args)| (*i, all(args).into()));
                        (bounds.collect(), *d)
                    })
                    .collect(),
                logicals: logicals.clone(),
                body: one(body),
            },
            _ => self.clone(),
        }
    }

    /// `p` holds of every array length the type mentions, at every depth
    /// (`CTy.lens`).
    pub fn all_lens(&self, p: &mut dyn FnMut(&Len) -> bool) -> bool {
        match self {
            Ty::Array { elem, len } => p(len) && elem.all_lens(p),
            Ty::Ptr { target: t } | Ty::Slice { elem: t } => t.all_lens(p),
            Ty::Tuple { elems: ts, .. }
            | Ty::Named { args: ts, .. }
            | Ty::Assoc { args: ts, .. } => ts.iter().all(|t| t.all_lens(p)),
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
                params.iter().all(|t| t.all_lens(p)) && ret.all_lens(p)
            }
            Ty::Any { binders, body, .. } => {
                binders
                    .iter()
                    .flat_map(|b| &b.0)
                    .flat_map(|e| &e.1)
                    .all(|t| t.all_lens(p))
                    && body.all_lens(p)
            }
            _ => true,
        }
    }

    /// The type with type parameters replaced, and the terms and array
    /// lengths in it substituted. A type put in for a parameter is the
    /// caller's own, so nothing in it is replaced.
    pub fn subst(&self, st: &mut Store, types: &[(Name, Ty)], s: &[(String, Tm)]) -> Ty {
        if s.is_empty() {
            return self.subst_types(types);
        }
        let one = |st: &mut Store, t: &Ty| Box::new(t.subst(st, types, s));
        let all = |st: &mut Store, ts: &[Ty]| {
            ts.iter().map(|t| t.subst(st, types, s)).collect::<Vec<_>>()
        };
        let terms =
            |st: &mut Store, ts: &[Tm]| ts.iter().map(|t| t.subst(st, s)).collect::<Vec<_>>();
        match self {
            Ty::Ptr { target } => Ty::Ptr {
                target: one(st, target),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: one(st, elem),
                len: len.subst(st, s),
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
            Ty::ExternFn { params, ret } => Ty::ExternFn {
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
            Ty::Logical { ty } => Ty::Logical {
                ty: ty.subst(st, s),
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
                            .map(|(i, args)| (*i, all(st, args).into()))
                            .collect();
                        (bounds, *d)
                    })
                    .collect(),
                logicals: logicals.iter().map(|a| a.subst(st, s)).collect(),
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

/// The logical variable for the bound `a: I`.
pub fn dict_name(a: &str, i: &str) -> String {
    format!("{a}::{i}")
}

/// The logical variable for the snapshot type of the associated type
/// `a::N` of the bound `a: I` (`Kernel.assocName`, `core.ty.assoc`).
pub fn assoc_name(a: &str, i: &str, n: &str) -> String {
    format!("{a}::{i}::{n}")
}

/// The logical variable for the model type of the type variable `a`, a
/// type parameter or an associated type of one (`Kernel.modelName`).
pub fn model_name(a: &str) -> String {
    format!("{a}::model")
}

/// The logical variable for the function from `a`'s snapshots to its
/// models (`Kernel.modelFnName`).
pub fn model_fn_name(a: &str) -> String {
    format!("{a}::model_of")
}

/// Whether `x` is a [`model_fn_name`].
pub fn is_model_fn_name(x: &str) -> bool {
    x.ends_with("::model_of")
}

/// A type variable's snapshot type, model type and model function
/// (`Kernel.typeVarContext`).
fn type_var_context(st: &mut Store, v: &str) -> [(String, LogicalTy); 3] {
    let sort = mk::sort(st, 1);
    let (dom, body) = (mk::var(st, v), mk::var(st, &model_name(v)));
    let f = mk::pi(st, dom, body);
    [
        (v.to_string(), LogicalTy::Ty { r#type: sort }),
        (model_name(v), LogicalTy::Ty { r#type: sort }),
        (model_fn_name(v), LogicalTy::Ty { r#type: f }),
    ]
}

/// The variables of an associated type of a type variable that takes
/// logical parameters of types `As` (`gen.assoc`): each a function of the
/// indices, the model function taking them before the snapshot
/// (`Kernel.indexedVarContext`).
fn indexed_var_context(st: &mut Store, v: &str, as_: &[Tm]) -> [(String, LogicalTy); 3] {
    let n = as_.len() as u32;
    let pis = |st: &mut Store, body: Tm| as_.iter().rev().fold(body, |b, a| mk::pi(st, *a, b));
    let args = |st: &mut Store, lift: u32| -> Vec<Tm> {
        (0..n).rev().map(|j| mk::bound(st, j + lift)).collect()
    };
    let sort = mk::sort(st, 1);
    let ty = pis(st, sort);
    let model_ty = pis(st, sort);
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
    ]
}

const FUEL: u32 = 64;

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
    let mut env = declared_types(st, program)?;
    env.with_store(st, |env| {
        for d in program.definitions.iter().take(count) {
            admit_definition(env, d)?;
        }
        Ok(())
    })
}

/// The environment of a program's inductive types, with no definitions.
fn declared_types(st: &mut Store, program: &Program) -> Result<CheckedLogicEnv, Unadmitted> {
    let mut env = CheckedLogicEnv::with_inductives_in(st, &program.inductives, vec![])
        .map_err(Unadmitted::inductive)?;
    env.reserve(program.reserved.iter());
    Ok(env)
}

/// Admit all definitions after the checked prefix.
fn admit_after(
    st: &mut Store,
    program: &Program,
    prefix_len: usize,
) -> Result<CheckedLogicEnv, Unadmitted> {
    let mut env = declared_types(st, program)?;
    env.with_store(st, |env| {
        for (index, d) in program.definitions.0.iter().enumerate() {
            if index < prefix_len {
                env.admit_checked_shared(d.clone())
                    .map_err(|e| Unadmitted::definition(d.name(), e, None))?;
                env.admit_following().map_err(Unadmitted::inductive)?;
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

/// A checked library image and its admitted environment. The image is
/// trusted by the toolchain. Reuse requires the same declarations and
/// the same term ids, including in bodies and implementation witnesses.
pub struct LibraryKernel {
    primitives: super::check::PrimitiveChecks,
    founded: std::sync::OnceLock<super::check::Chk<()>>,
    body_types: std::sync::OnceLock<super::any::BodyTypes>,
    env: CheckedLogicEnv,
    prefix: Program,
    lineage: Vec<proverb_store::terms::Layer>,
}

impl LibraryKernel {
    /// Load an already checked library. Its proofs may have been stripped.
    /// This is the trust boundary for library images, not a program check.
    pub fn admit(st: &mut Store, library: &Program) -> Result<LibraryKernel, Unadmitted> {
        Ok(LibraryKernel {
            primitives: Default::default(),
            founded: Default::default(),
            body_types: Default::default(),
            env: {
                let mut env = admit_after(st, library, library.definitions.len())?;
                env.share();
                env
            },
            prefix: library.clone(),
            lineage: st.lineage(),
        })
    }

    /// How many nodes of the store are the library's.
    pub(super) fn nodes(&self) -> u32 {
        self.lineage.last().map_or(0, |layer| layer.counts.0)
    }

    /// Return the library declarations only for an exact extension in
    /// the same store lineage. This does not check client declarations.
    pub fn prefix(&self, st: &Store, program: &Program) -> Option<&Program> {
        let same_store = st
            .lineage()
            .iter()
            .map(|l| l.serial)
            .take(self.lineage.len())
            .eq(self.lineage.iter().map(|l| l.serial));
        (same_store && program.extends_library(&self.prefix)).then_some(&self.prefix)
    }

    /// The caller has already established the exact prefix and store
    /// lineage. Preparing trait objects can add definitions. Only reuse
    /// conversions when the complete logical environment matches, with
    /// the inductive declarations compared separately by value.
    pub(super) fn primitive_checks(
        &self,
        p: &Program,
    ) -> Option<(&super::check::PrimitiveChecks, usize)> {
        // Never copy an owned client declaration graph into the library.
        (p.pointer_width == self.prefix.pointer_width
            && (p.inductives.shared_clients()
                || p.inductives.len() == self.prefix.inductives.len())
            && p.definitions.len() == self.prefix.definitions.len()
            && p.reserved.len() == self.prefix.reserved.len())
        .then_some((&self.primitives, self.prefix.fns.len()))
    }

    pub(super) fn founded_ok(&self, st: &Store, client: &Program) -> super::check::Chk<()> {
        // Each termination judgment reads one implementation. Reuse
        // only the decisions derived from this exact immutable prefix.
        // The finite-type graph still needs the whole client program.
        if !client.impls.starts_with(&self.prefix.impls) {
            return super::founded::founded_ok(st, client);
        }
        self.founded
            .get_or_init(|| super::founded::founded_ok(st, &self.prefix))
            .clone()?;
        super::founded::check_impls(st, client.impls.iter().skip(self.prefix.impls.len()))
    }

    /// Only for an extension accepted by `prefix`. The index is derived
    /// from the immutable library in memory, never from a client verdict.
    pub(super) fn body_types(&self) -> &super::any::BodyTypes {
        self.body_types
            .get_or_init(|| super::any::BodyTypes::index(&self.prefix))
    }

    /// The environment of `program`, whose prefix was validated before.
    /// The library's declarations are not read in again. Fresh admission
    /// takes all inductive types before the definitions, and says which of
    /// two declarations is refused. So a program that adds one which cannot
    /// come after the library's, or that reserves more names, is admitted
    /// afresh.
    fn extended(&self, st: &mut Store, program: &Program) -> Result<CheckedLogicEnv, Unadmitted> {
        let nd = self.prefix.definitions.len();
        let ni = self.prefix.inductives.len();
        if program.reserved.len() != self.prefix.reserved.len() {
            return admit_after(st, program, nd);
        }
        let mut env = self.env.fork();
        if program.inductives.len() > ni {
            let added = program.inductives.iter().skip(ni).cloned();
            if env.with_store(st, |env| env.declare(added)).is_err() {
                return admit_after(st, program, nd);
            }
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

/// How the types of a declaration's fields name the fields before them.
#[derive(Clone, Copy)]
enum Siblings {
    /// By [`field_name`].
    Named,
    /// Already bound inside the declaration (`fields_bound`).
    Bound,
}

/// How a type argument is read by the logical part of a declaration.
struct ArgImages<'a> {
    /// Its snapshot, which its own name stands for.
    snapshot: &'a dyn Fn(&mut Store, &Ty) -> Tm,
    /// Its model, which `ModelOf` of it stands for.
    model: &'a dyn Fn(&mut Store, &Ty) -> Tm,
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
    /// Each implementation's head as the kernel spells its model, its
    /// parameters free, by the implementation's index, found when the
    /// search first reads a logical type by them ([`Kernel::logical_witness`]).
    head_images: Rc<RefCell<std::collections::HashMap<usize, Option<Rc<super::TmTree>>>>>,
    /// The context of the last judgement, lowered, which `env` keeps
    /// checked: shared with `env`.
    tele: Rc<RefCell<[Telescope; 2]>>,
    /// The scalar constants built so far, shared as `tele` is.
    constants: Rc<RefCell<Constants>>,
    /// What the types met so far are in the logic.
    types: Known,
    scope: Vec<TyParam>,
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
        self.0.entry(hash).or_default().push((question, answer));
    }
}

/// The variables of what a substitution goes into. A type argument stands
/// for a dozen logical variables, each with a term that takes work to find,
/// and most signatures name one or two of them.
#[derive(Default)]
struct Asked(RefCell<Vec<String>>);

impl Asked {
    /// Those that `walk` tells the function it is given.
    fn by(walk: impl FnOnce(&dyn Fn(&str) -> bool)) -> Self {
        let asked = Self::default();
        walk(&|x| {
            let mut names = asked.0.borrow_mut();
            if !names.iter().any(|y| y == x) {
                names.push(x.to_owned());
            }
            false
        });
        asked
    }
    fn has(&self, x: &str) -> bool {
        self.0.borrow().iter().any(|y| y == x)
    }
    /// Whether one of them can stand for something of the type parameter
    /// `a`: it is spelled `a`, or `a::` and more.
    fn of(&self, a: &str) -> bool {
        self.0.borrow().iter().any(|y| is_of(y, a))
    }
}

/// Whether `x` names the type parameter `a` or one of its logical variables
/// ([`model_name`], [`dict_name`], [`assoc_name`]).
fn is_of(x: &str, a: &str) -> bool {
    x.strip_prefix(a)
        .is_some_and(|r| r.is_empty() || r.starts_with("::"))
}

/// Answers about a type, looking through so many layers of it.
type OfType<A> = Answers<(u32, Ty), A>;

/// The types met so far as the logic sees them, in the store numbered
/// `store`. A call puts the same arguments into each type and term of a
/// signature, and a body uses few types many times.
#[derive(Default)]
struct KnownTypes {
    store: u64,
    /// [`Kernel::shape_of_ty_fuel`].
    shapes: OfType<Option<Shape>>,
    /// [`Kernel::model_of_ty_fuel`].
    models: OfType<Option<Tm>>,
    /// [`Kernel::model_fn_fuel`].
    model_fns: OfType<Tm>,
    /// The projections replaced by what implementations give
    /// ([`Impls::norm_ty`]).
    norms: Answers<Ty, Ty>,
    /// The terms of the logical variables of type parameters at types, of
    /// those asked for so far, `None` for a name that is none of theirs
    /// ([`Kernel::type_terms_ev`]).
    args: Answers<TypeArgs, Vec<(String, Option<Tm>)>>,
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

/// The types met by a kernel and the kernels that [`Kernel::scoped`]
/// makes of it.
#[derive(Default)]
struct Known {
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
            closed: Rc::clone(&self.closed),
            scoped: RefCell::default(),
        }
    }
}

/// An enum type with the shape of its snapshots, if it has one, which names
/// the types of all its variants: a `case` builds it once for its arms.
#[derive(Clone, Copy)]
pub struct EnumAt<'t> {
    ty: &'t Ty,
    shape: Option<Shape>,
}

/// The snapshots of the scalar constants met so far, each built once in the
/// store numbered `store`. An integer or a `char` carries the proof that it
/// is in range, which is large next to the constant it is for, and the same
/// few constants stand in most bodies.
#[derive(Default)]
struct Constants {
    store: u64,
    ids: crate::intern::FxMap<Scalar, Tm>,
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

/// The logical context of the last judgement the kernel checked, lowered:
/// the proof kernel keeps its entries checked
/// ([`CheckedLogicEnv::set_telescope`]), and a judgement under a context
/// sharing a prefix with it lowers and checks only the rest. The checker
/// and the search check many judgements in one context that grows a
/// variable at a time (each primitive result defined there); without this,
/// each judgement lowered and checked every definition before it.
#[derive(Default)]
struct Telescope {
    /// The context, entry by entry.
    full: Vec<(String, LogicalTy)>,
    /// The names of the entries whose types the kernel represents: those
    /// it binds, outermost first.
    names: Vec<String>,
    /// For each entry of `full`, how many of `names` come before it.
    before: Vec<usize>,
    /// Terms lowered and interned, by their Core id, one table per length
    /// of the telescope they were lowered under ([`Kernel::same`],
    /// [`Kernel::first_same`]): a search compares one term many times,
    /// and comes back to a shorter telescope after each step it tries. A
    /// table goes when its telescope does; what the store's lineage no
    /// longer keeps goes from all of them.
    ids: Vec<Ids>,
    /// What was lowered whatever the telescope.
    closed: Rc<RefCell<Closed>>,
    lineage: Vec<proverb_store::terms::Layer>,
}

impl Telescope {
    /// The first `p` entries, `keep` of them bound.
    fn part(&self, p: usize, keep: usize) -> Telescope {
        Telescope {
            full: self.full[..p].to_vec(),
            names: self.names[..keep].to_vec(),
            before: self.before[..p].to_vec(),
            ids: vec![],
            closed: Rc::clone(&self.closed),
            lineage: self.lineage.clone(),
        }
    }

    /// Make the tables for up to `n` entries. What they hold of closed
    /// terms they share.
    fn tables(&mut self, n: usize) {
        if self.ids.len() <= n {
            self.ids.resize_with(n + 1, || Ids::beside(&self.closed));
        }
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
}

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

    /// The fields of a struct, or the payloads of an enum, at `args`,
    /// with whether it is declared plain and Copy.
    fn parts(&self, name: &str, args: &[Ty]) -> Option<(Vec<Ty>, bool, bool)> {
        let sigma = |ps: &[TyParam]| {
            ps.iter()
                .map(|q| q.name)
                .zip(args.iter().cloned())
                .collect::<Vec<_>>()
        };
        if let Some(d) = declared(self.structs, name) {
            let s = sigma(&d.type_params);
            let us = d.fields.iter().map(|f| f.1.subst_types(&s)).collect();
            Some((us, d.plain, d.copy))
        } else if let Some(d) = declared(self.enums, name) {
            let s = sigma(&d.type_params);
            let us = d
                .variants
                .iter()
                .flat_map(|v| v.1.iter().map(|u| u.subst_types(&s)))
                .collect();
            Some((us, d.plain, d.copy))
        } else {
            None
        }
    }
}

fn copy_fuel(c: &Classes, fuel: u32, t: &Ty) -> bool {
    let Some(n) = fuel.checked_sub(1) else {
        return false;
    };
    let copy = |u: &Ty| copy_fuel(c, n, u);
    match (c.norm)(t) {
        Ty::Bool
        | Ty::Int { .. }
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Ptr { .. }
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
        Ty::Named { name, args, .. } => c
            .parts(&name, &args)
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
        Ty::Named { name, args, .. } => {
            c.declared_phantom(&name)
                && c.parts(&name, &args)
                    .is_some_and(|(us, _, _)| us.iter().all(phantom))
        }
        _ => false,
    }
}

fn plain_fuel(c: &Classes, fuel: u32, t: &Ty) -> bool {
    let Some(n) = fuel.checked_sub(1) else {
        return false;
    };
    let plain = |u: &Ty| plain_fuel(c, n, u);
    match (c.norm)(t) {
        Ty::Bool
        | Ty::Int { .. }
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Ptr { .. }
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
        Ty::Named { name, args, .. } => c
            .parts(&name, &args)
            .is_some_and(|(us, declared, _)| declared && us.iter().all(plain)),
        _ => false,
    }
}

/// `t` is the pattern `p` with each of `vars` replaced, extending `s`
/// (`Kernel.matchTy`, first-order matching).
pub fn match_ty(vars: &[&str], s: &mut Vec<(Name, Ty)>, p: &Ty, t: &Ty) -> Option<()> {
    match (p, t) {
        (Ty::Param { name: a }, _) if vars.contains(&a.as_str()) => match lookup(&*s, a.as_str()) {
            Some(u) => (u == t).then_some(()),
            None => {
                s.push((*a, t.clone()));
                Some(())
            }
        },
        (Ty::Ptr { target: p }, Ty::Ptr { target: t }) => match_ty(vars, s, p, t),
        (Ty::Slice { elem: p }, Ty::Slice { elem: t }) => match_ty(vars, s, p, t),
        (Ty::Array { elem: p, len: n }, Ty::Array { elem: t, len: m }) if n == m => {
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
        (Ty::ExternFn { params: ps, ret: r }, Ty::ExternFn { params: ts, ret: q }) => {
            match_ty(vars, s, r, q)?;
            match_tys(vars, s, ps, ts)
        }
        _ => (p == t).then_some(()),
    }
}

/// Matches the model `p` of an implementation's head, its parameters free
/// variables named by `vars`, against the logical type `t`, under `depth`
/// binders: a parameter takes the subterm at its place, which names none of
/// the binders, the same one at each place.
fn match_image(
    vars: &[&str],
    s: &mut Vec<(String, super::TmTree)>,
    p: &super::TmTree,
    t: &super::TmTree,
    depth: u32,
) -> bool {
    use super::TmTree as T;
    match (p, t) {
        (T::Var { x }, _) if vars.contains(&x.as_str()) => {
            if !closed_under(t, depth) {
                return false;
            }
            match s.iter().find(|(a, _)| a == x) {
                Some((_, u)) => u == t,
                None => {
                    s.push((x.clone(), t.clone()));
                    true
                }
            }
        }
        (T::App { f: f1, a: a1 }, T::App { f: f2, a: a2 }) => {
            match_image(vars, s, f1, f2, depth) && match_image(vars, s, a1, a2, depth)
        }
        (
            T::Lam {
                domain: d1,
                body: b1,
            },
            T::Lam {
                domain: d2,
                body: b2,
            },
        )
        | (
            T::Pi {
                domain: d1,
                body: b1,
            },
            T::Pi {
                domain: d2,
                body: b2,
            },
        ) => match_image(vars, s, d1, d2, depth) && match_image(vars, s, b1, b2, depth + 1),
        _ => p == t,
    }
}

/// `t` names none of the `depth` binders it sits under.
fn closed_under(t: &super::TmTree, depth: u32) -> bool {
    use super::TmTree as T;
    fn go(t: &super::TmTree, depth: u32, d: u32) -> bool {
        match t {
            T::Bound { i } => *i < d || *i >= d + depth,
            T::App { f, a } => go(f, depth, d) && go(a, depth, d),
            T::Lam { domain, body } | T::Pi { domain, body } => {
                go(domain, depth, d) && go(body, depth, d + 1)
            }
            T::LetE { ty, value, body } => {
                go(ty, depth, d) && go(value, depth, d) && go(body, depth, d + 1)
            }
            T::Field { t, .. } => go(t, depth, d),
            T::SetField { t, v, .. } => go(t, depth, d) && go(v, depth, d),
            T::Record { values, .. } | T::Variant { values, .. } => {
                values.iter().all(|v| go(v, depth, d))
            }
            T::IsBool { t, .. } => go(t, depth, d),
            T::Var { .. }
            | T::Sort { .. }
            | T::Const { .. }
            | T::Nat { .. }
            | T::ShapeTy { .. } => true,
            // anything else is taken as naming a binder
            _ => depth == 0,
        }
    }
    go(t, depth, 0)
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
    pub(super) fn is_closed(&self) -> bool {
        match self {
            Ty::Param { .. } | Ty::Any { .. } => false,
            Ty::Ptr { target: t } | Ty::Slice { elem: t } | Ty::Array { elem: t, .. } => {
                t.is_closed()
            }
            Ty::Tuple { elems, .. } => elems.iter().all(Ty::is_closed),
            Ty::Named { args, evidence, .. } | Ty::Assoc { args, evidence, .. } => {
                args.iter().all(Ty::is_closed) && evidence.0.iter().all(Ev::is_closed)
            }
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
                ret.is_closed() && params.iter().all(Ty::is_closed)
            }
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

/// The type parameters a type mentions (`Kernel.tyParamsOf`).
pub fn ty_params_of(t: &Ty, out: &mut Vec<Name>) {
    match t {
        Ty::Param { name } => out.push(*name),
        Ty::Ptr { target: t } | Ty::Slice { elem: t } | Ty::Array { elem: t, .. } => {
            ty_params_of(t, out)
        }
        Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            ts.iter().for_each(|t| ty_params_of(t, out))
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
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
        Ty::Ptr { target: t } | Ty::Slice { elem: t } | Ty::Array { elem: t, .. } => {
            ty_params_in(st, vars, t, out)
        }
        Ty::Tuple { elems: ts, .. } | Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            ts.iter().for_each(|t| ty_params_in(st, vars, t, out))
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
            ty_params_in(st, vars, ret, out);
            params.iter().for_each(|t| ty_params_in(st, vars, t, out))
        }
        Ty::Logical { ty } => {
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

/// A most general substitution of `vars` making two types equal
/// (`Kernel.unifyTy`, first-order unification with the occurs check).
pub fn unify_ty(vars: &[Name], s: &mut Vec<(Name, Ty)>, a: &Ty, b: &Ty) -> Option<()> {
    let is_var = |x: &str| vars.iter().any(|v| v == x);
    let walk = |t: &Ty, s: &Vec<(Name, Ty)>| match t {
        Ty::Param { name } if is_var(name) => lookup(s, name.as_str())
            .cloned()
            .unwrap_or_else(|| t.clone()),
        _ => t.clone(),
    };
    let (a, b) = (walk(a, s), walk(b, s));
    match (&a, &b) {
        (Ty::Param { name: x }, t) | (t, Ty::Param { name: x })
            if is_var(x) && lookup(&*s, x.as_str()).is_none() =>
        {
            if *t == (Ty::Param { name: *x }) {
                return Some(());
            }
            let t = t.subst_types(s);
            let mut ps = vec![];
            ty_params_of(&t, &mut ps);
            if ps.contains(x) {
                return None;
            }
            let one = [(*x, t.clone())];
            for e in s.iter_mut() {
                e.1 = e.1.subst_types(&one);
            }
            s.push((*x, t));
            Some(())
        }
        (Ty::Ptr { target: p }, Ty::Ptr { target: t }) => unify_ty(vars, s, p, t),
        (Ty::Slice { elem: p }, Ty::Slice { elem: t }) => unify_ty(vars, s, p, t),
        (Ty::Array { elem: p, len: n }, Ty::Array { elem: t, len: m }) if n == m => {
            unify_ty(vars, s, p, t)
        }
        (Ty::Tuple { elems: ps, .. }, Ty::Tuple { elems: ts, .. }) => unify_tys(vars, s, ps, ts),
        // indices are disregarded: an implementation is selected by types
        // alone (`gen.impl.coherence`), its index constraints checked after
        (
            Ty::Named {
                name: n, args: ps, ..
            },
            Ty::Named {
                name: m, args: ts, ..
            },
        ) if n == m => unify_tys(vars, s, ps, ts),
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
            unify_ty(vars, s, r, q)?;
            unify_tys(vars, s, ps, ts)
        }
        (Ty::ExternFn { params: ps, ret: r }, Ty::ExternFn { params: ts, ret: q }) => {
            unify_ty(vars, s, r, q)?;
            unify_tys(vars, s, ps, ts)
        }
        _ => (a == b).then_some(()),
    }
}

pub fn unify_tys(vars: &[Name], s: &mut Vec<(Name, Ty)>, ps: &[Ty], ts: &[Ty]) -> Option<()> {
    if ps.len() != ts.len() {
        return None;
    }
    for (p, t) in ps.iter().zip(ts) {
        unify_ty(vars, s, p, t)?;
    }
    Some(())
}

/// Match the length of a direct receiver against the implementation's
/// Nat binder. Other array lengths remain rigid (Kernel.arrayReceiver).
fn array_receiver(m: &super::Impl, actual: Option<&Ty>) -> Ty {
    if let (
        Ty::Array {
            elem,
            len: Len::Word { width, .. },
        },
        Some(Ty::Array { len, .. }),
    ) = (&m.ty, actual)
        && match len {
            Len::Lit { n } => *width == 64 || (*width == 32 && u32::try_from(*n).is_ok()),
            Len::Word { width: v, .. } => width == v,
            _ => false,
        }
    {
        return Ty::Array {
            elem: elem.clone(),
            len: len.clone(),
        };
    }
    m.ty.clone()
}

/// Two implementations of one trait could apply to one type: their heads,
/// with the parameters of each renamed apart, unify (`Kernel.Impl.overlaps`).
pub fn impls_overlap(i: &super::Impl, j: &super::Impl) -> bool {
    if i.r#trait != j.r#trait {
        return false;
    }
    let ren: Vec<(Name, Ty)> = j
        .type_params
        .iter()
        .map(|q| {
            (
                q.name,
                Ty::Param {
                    name: format!("{}'", q.name).into(),
                },
            )
        })
        .collect();
    let vars: Vec<Name> = i
        .type_params
        .iter()
        .map(|q| q.name)
        .chain(j.type_params.iter().map(|q| format!("{}'", q.name).into()))
        .collect();
    let head = |m: &super::Impl| -> Vec<Ty> {
        std::iter::once(m.ty.clone())
            .chain(m.args.iter().cloned())
            .collect()
    };
    let (mut ih, mut jh) = (head(i), head(j));
    if matches!(
        &i.ty,
        Ty::Array {
            len: Len::Word { .. },
            ..
        }
    ) {
        ih[0] = array_receiver(i, Some(&j.ty));
    } else {
        jh[0] = array_receiver(j, Some(&i.ty));
    }
    let jh: Vec<Ty> = jh.iter().map(|t| t.subst_types(&ren)).collect();
    unify_tys(&vars, &mut vec![], &ih, &jh).is_some()
}

/// Types for type parameters.
pub type TySubst = Vec<(Name, Ty)>;
/// Terms for logical variables.
pub type TmSubst = Vec<(String, Tm)>;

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
        | (Ty::ExternFn { params: ps, ret: r }, Ty::ExternFn { params: ts, ret: q }) => {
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
/// in `ts` are read and none is required to agree.
pub fn impl_indices(
    st: &mut Store,
    m: &super::Impl,
    ts: &[Ty],
    idx: Option<&[Tm]>,
) -> Option<Vec<(String, Tm)>> {
    let mut pairs = vec![];
    if let (
        Ty::Array {
            len: Len::Word { name, width },
            ..
        },
        Some(Ty::Array { len, .. }),
    ) = (&m.ty, ts.first())
    {
        let actual = match len {
            Len::Lit { n } => int_const(st, u128::from(*n).into(), *width, false),
            Len::Word { name, .. } => mk::var(st, name),
            _ => return None,
        };
        pairs.push((mk::var(st, name), actual));
    }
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
        if !all || !pairs.iter().all(|(p, t)| p.subst(st, &s) == *t) {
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
}

impl<'p, 's> Impls<'p, 's> {
    /// Resolution that keeps no answers.
    pub fn new(program: &'p Program, scope: &'s [TyParam]) -> Self {
        Self {
            program,
            scope,
            known: None,
        }
    }
}

impl<'p> Impls<'p, '_> {
    /// The same implementations under a declaration's own type parameters.
    fn under<'t>(&self, scope: &'t [TyParam]) -> Impls<'p, 't> {
        Impls {
            program: self.program,
            scope,
            known: None,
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
    pub fn search_evidence(&self, t: &Ty, i: &str, args: &[Ty]) -> Option<super::Ev> {
        if let Ty::Param { name } = t {
            let q = self.scope.iter().find(|q| &q.name == name)?;
            let (k, via) = self.path_to(t, &q.bounds, &mut |b| b.r#trait == i && b.args == args)?;
            return Some(super::Ev::Bound {
                recv: t.clone(),
                k,
                via: via.into(),
            });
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
                    .map(|u| self.search_evidence(u, i, &[]))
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
                        reqs.push(self.search_evidence(u, &b.r#trait, &b.args)?);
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
                } if indices.is_empty() && matches!(ts.first(), Some(Ty::Param { .. })) => {
                    let recv = &ts[0];
                    let js = &ts[1..];
                    declared(&self.program.traits, r#trait).is_some_and(|tr| {
                        tr.indices.is_empty()
                            && tr.params.len() == js.len()
                            && self.implements_at(st, recv, r#trait, js, Some(&[]))
                            && self
                                .assoc_requirements(st, tr, name, recv, js, &[])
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
    /// (`Kernel.Program.closureAt`).
    pub fn closure_at(&self, st: &mut Store, t: &Ty, b: &Bound) -> Vec<Bound> {
        let mut seen: Vec<Bound> = vec![];
        let mut todo = std::collections::VecDeque::from([b.clone()]);
        while let Some(c) = todo.pop_front() {
            if seen.contains(&c) {
                continue;
            }
            if let Some(tr) = declared(&self.program.traits, &c.r#trait) {
                let mut sigma = vec![(Name::new("Self"), t.clone())];
                sigma.extend(tr.params.iter().cloned().zip(c.args.iter().cloned()));
                // the trait's indices are the bound's
                let iota = index_names(&tr.indices, &c.indices);
                todo.extend(tr.supers.iter().map(|s| {
                    let mut s = s.subst(&sigma);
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
    pub(super) fn assoc_requirements(
        &self,
        st: &mut Store,
        tr: &super::TraitDecl,
        name: &str,
        recv: &Ty,
        args: &[Ty],
        indices: &[Tm],
    ) -> Vec<Bound> {
        if tr.assoc_bounds.is_empty() {
            return vec![];
        }
        let mut sigma = vec![(Name::new("Self"), recv.clone())];
        sigma.extend(tr.params.iter().cloned().zip(args.iter().cloned()));
        let iota = index_names(&tr.indices, indices);
        tr.assoc_bounds
            .iter()
            .filter(|(n, _)| n == name)
            .map(|(_, b)| {
                let mut b = b.subst(&sigma);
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

    /// The traits a bound on `i` brings, by name
    /// (`Kernel.Program.boundClosure`).
    pub fn bound_closure(&self, st: &mut Store, i: &str) -> Vec<Name> {
        let me = Ty::Param {
            name: "Self".into(),
        };
        self.closure_at(st, &me, &Bound::new(i))
            .into_iter()
            .map(|b| b.r#trait)
            .collect()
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
    /// `core.check.evidence`): one the program declares, or the built-in one
    /// for tuples of scopes.
    pub fn impl_named(&self, st: &mut Store, name: &str) -> Option<Cow<'p, super::Impl>> {
        if let Some(m) = tuple_scope_impl(self.program, name, Some(st)) {
            return Some(Cow::Owned(m));
        }
        declared(&self.program.impls, name).map(Cow::Borrowed)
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
            } if indices.is_empty() && matches!(ts.first(), Some(Ty::Param { .. })) => {
                let (a, js) = ts.split_first()?;
                let tr = declared(&self.program.traits, r#trait)?;
                if !(tr.indices.is_empty()
                    && tr.params.len() == js.len()
                    && self.implements_at(st, a, r#trait, js, Some(&[])))
                {
                    return None;
                }
                self.assoc_requirements(st, tr, name, a, js, &[])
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
            let mut next = sup.subst(&sigma);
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
                    let (si, ii) = impl_subst(&m, types, indices);
                    let b = Bound {
                        r#trait: m.r#trait.clone().into(),
                        args: m.args.iter().map(|u| u.subst(st, &si, &ii)).collect(),
                        indices: List::new(),
                        bindings: List::new(),
                    };
                    let at = |c: &Bound| c.r#trait == *j && c.args[..] == js[..];
                    let (_, path) = self.path_to(t, &[b], &mut { at })?;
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
                let (si, mut ii) = impl_subst(&m, &types, &indices);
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
                let sigma: Vec<(Name, Ty)> = m
                    .type_params
                    .iter()
                    .map(|q| q.name)
                    .zip(types.iter().cloned())
                    .collect();
                let iota: Vec<(String, Tm)> = m
                    .indices
                    .iter()
                    .map(|(x, _)| x.clone())
                    .zip(indices.iter().copied())
                    .collect();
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
    /// `Kernel.Program.closureAt`, a cycle of supertraits stops at the fuel
    /// (`Kernel.Program.pathTo`, `core.check.evidence`).
    pub fn path_to(
        &self,
        recv: &Ty,
        bs: &[Bound],
        found: &mut dyn FnMut(&Bound) -> bool,
    ) -> Option<(usize, Vec<usize>)> {
        bs.iter().enumerate().find_map(|(k, b)| {
            let mut todo = std::collections::VecDeque::from([(b.clone(), vec![])]);
            let mut seen: Vec<Bound> = vec![];
            for _ in 0..self.program.traits.len() + 1 {
                let (b, via) = todo.pop_front()?;
                if found(&b) {
                    return Some((k, via));
                }
                if seen.contains(&b) {
                    continue;
                }
                if let Some(tr) = declared(&self.program.traits, &b.r#trait) {
                    let mut sigma = vec![(Name::new("Self"), recv.clone())];
                    sigma.extend(tr.params.iter().cloned().zip(b.args.iter().cloned()));
                    for (n, sup) in tr.supers.iter().enumerate() {
                        let mut via = via.clone();
                        via.push(n);
                        todo.push_back((sup.subst(&sigma), via));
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
        found: &mut dyn FnMut(&Bound) -> bool,
    ) -> Option<super::Ev> {
        let me = Ty::Param { name: p.name };
        let (k, via) = self.path_to(&me, &p.bounds, found)?;
        let mut e = es.get(k)?.clone();
        for j in via {
            e = self.follow_ev(st, &e, j)?;
        }
        Some(e)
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
        let mut iota: Vec<(String, Tm)> = m
            .indices
            .iter()
            .map(|(x, _)| x.clone())
            .zip(indices.iter().copied())
            .collect();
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
        let sigma: Vec<(Name, Ty)> = m
            .type_params
            .iter()
            .map(|q| q.name)
            .zip(types.iter().cloned())
            .collect();
        iota.extend(assoc_iota(&m, n, own));
        if !lens_given(st, &iota, [d]) {
            return None;
        }
        let evs = evidence_for(&m.type_params, reqs);
        Some(self.subst_ty_ev(st, &sigma, &iota, &evs, &m.type_params, d))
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
            .annotate_ev(&mut |u| self.under(params).norm_ty(st, u), params, evs, t)
            .map_ev(st, &mut |st, e| {
                self.subst_ev(st, sigma, iota, evs, params, e)
                    .unwrap_or_else(|| e.clone())
            });
        u.subst(st, sigma, iota)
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
    pub fn annotate_ev(
        &self,
        read: &mut dyn FnMut(&Ty) -> Ty,
        params: &[TyParam],
        evs: &[(Name, Vec<super::Ev>)],
        t: &Ty,
    ) -> Ty {
        if params.is_empty() || evs.is_empty() {
            return t.clone();
        }
        let all = |read: &mut dyn FnMut(&Ty) -> Ty, ts: &[Ty]| {
            ts.iter()
                .map(|t| self.annotate_ev(read, params, evs, t))
                .collect::<Vec<_>>()
        };
        match t {
            Ty::Ptr { target } => Ty::Ptr {
                target: Box::new(self.annotate_ev(read, params, evs, target)),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: Box::new(self.annotate_ev(read, params, evs, elem)),
                len: len.clone(),
            },
            Ty::Slice { elem } => Ty::Slice {
                elem: Box::new(self.annotate_ev(read, params, evs, elem)),
            },
            Ty::Tuple { elems, proofs } => Ty::Tuple {
                elems: all(read, elems).into(),
                proofs: proofs.clone(),
            },
            Ty::Named {
                name,
                args,
                indices,
                evidence,
            } => Ty::Named {
                name: *name,
                args: all(read, args).into(),
                indices: indices.clone(),
                evidence: evidence.clone(),
            },
            Ty::FnPtr {
                modes,
                params: ps,
                ret,
            } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(read, ps).into(),
                ret: Box::new(self.annotate_ev(read, params, evs, ret)),
            },
            Ty::ExternFn { params: ps, ret } => Ty::ExternFn {
                params: all(read, ps).into(),
                ret: Box::new(self.annotate_ev(read, params, evs, ret)),
            },
            Ty::Any {
                binders,
                logicals,
                body,
            } => Ty::Any {
                binders: binders.clone(),
                logicals: logicals.clone(),
                body: Box::new(self.annotate_ev(read, params, evs, body)),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
                evidence,
            } => {
                let ts = all(read, args);
                let found = match (ts.first(), evidence.is_empty()) {
                    (Some(Ty::Param { name: a }), true) => params
                        .iter()
                        .find(|q| &q.name == a)
                        .and_then(|q| {
                            // `F: J<I::Item>` where `I: Src<Item = u32>` is a
                            // bound at `u32`
                            let at: Vec<Ty> = args[1..].iter().map(&mut *read).collect();
                            self.path_to(&ts[0], &q.bounds, &mut |b| {
                                b.r#trait == *r#trait
                                    && b.args.len() == at.len()
                                    && b.args.iter().zip(&at).all(|(x, y)| read(x) == *y)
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
    /// requirement has one dictionary.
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
                let abstract_ = match &t {
                    Ty::Param { .. } => true,
                    Ty::Assoc { args: ts, .. } => matches!(ts.first(), Some(Ty::Param { .. })),
                    _ => false,
                };
                let Some(m) = self.impl_named(st, name) else {
                    return false;
                };
                if abstract_
                    || m.r#trait != b.r#trait
                    || types.len() != m.type_params.len()
                    || idx.len() != m.indices.len()
                {
                    return false;
                }
                let sigma: Vec<(Name, Ty)> = m
                    .type_params
                    .iter()
                    .map(|q| q.name)
                    .zip(types.iter().cloned())
                    .collect();
                let iota: Vec<(String, Tm)> = m
                    .indices
                    .iter()
                    .map(|(x, _)| x.clone())
                    .zip(idx.iter().copied())
                    .collect();
                // an index standing for an array's length is itself a length
                let bounds = m.type_params.iter().flat_map(|q| &q.bounds);
                let written = std::iter::once(&m.ty)
                    .chain(&m.args)
                    .chain(m.assoc_tys.iter().map(|a| &a.1))
                    .chain(bounds.flat_map(Bound::types));
                if !lens_given(st, &iota, written) {
                    return false;
                }
                // a projection of one of the implementation's parameters is
                // read by the evidence for that parameter's bound
                let evs = evidence_for(&m.type_params, reqs);
                let under = |st: &mut Store, u: &Ty| {
                    self.subst_ty_ev(st, &sigma, &iota, &evs, &m.type_params, u)
                };
                let inst = |st: &mut Store, u: &Ty| {
                    let u = under(st, u);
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
                let Some(taken) = impl_indices(st, &m, &ts, Some(&b.indices)) else {
                    return false;
                };
                if !iota.iter().all(|(x, u)| lookup(&taken, x) == Some(u)) {
                    return false;
                }
                let mut req_bounds = vec![];
                for q in &m.type_params {
                    let u = lookup(&sigma, q.name.as_str())
                        .cloned()
                        .unwrap_or(Ty::Param { name: q.name });
                    for j in &q.bounds {
                        let j = Bound {
                            r#trait: j.r#trait,
                            args: j.args.iter().map(|a| under(st, a)).collect(),
                            indices: j.indices.iter().map(|x| x.subst(st, &iota)).collect(),
                            bindings: j.bindings.iter().map(|(n, a)| (*n, under(st, a))).collect(),
                        };
                        req_bounds.push((u.clone(), j));
                    }
                }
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
            Ty::ExternFn { params, ret } => Ty::ExternFn {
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
                        match self.fixed(st, recv, r#trait, rest, name, &seen) {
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

/// Admission during elaboration, for the search. Search receives only the
/// current kernel view. The checker may start from the logic it leaves
/// ([`Admission::logic`]), after establishing for itself that the program
/// declares the same, or build its own.
pub struct Admission<'p>(Kernel<'p>);

impl<'p> Admission<'p> {
    /// Elaboration's search environment. Only the exact logical
    /// declarations of its base can be taken as already checked.
    pub fn new_after(st: &mut Store, program: &'p Program, base: &Program) -> Self {
        let prefix_len = if program.definitions.starts_with(&base.definitions)
            && program.inductives.starts_with(&base.inductives)
            && program.reserved.starts_with(&base.reserved)
        {
            base.definitions.len()
        } else {
            0
        };
        Self(Kernel::from_admission(
            program,
            admit_after(st, program, prefix_len),
            Functions::new(program),
        ))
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
        match &mut *self.0.env.borrow_mut() {
            Ok(env) => env.with_store(st, |env| admit_definition(env, &d)),
            Err(e) => Err(Unadmitted::definition(&d.name, e.why.clone(), None)),
        }
    }

    /// Admit one more inductive declaration after what is admitted, for the
    /// search of the definitions after it.
    pub fn admit_inductive(&mut self, st: &mut Store, i: Inductive) -> Result<(), String> {
        match &mut *self.0.env.borrow_mut() {
            Ok(env) => env.with_store(st, |env| env.admit_inductive(i)),
            Err(e) => Err(e.why.clone()),
        }
    }

    pub fn view(&self) -> &Kernel<'p> {
        &self.0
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
            (None, Some(l)) => l.extended(st, program),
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
            head_images: Rc::default(),
            tele: Rc::default(),
            constants: Rc::default(),
            types: Known::default(),
            scope: vec![],
        }
    }

    pub(super) fn held_params(&self) -> &super::founded::Held {
        self.held
            .get_or_init(|| super::founded::held_params(self.program))
    }

    /// The logical variables a type parameter of that name with those
    /// bounds brings into `L` (`core.check.trait`): what `open` adds for
    /// each type it binds (`core.any.kernel`).
    pub fn type_var_context(
        &self,
        st: &mut Store,
        v: &str,
        bounds: Vec<Bound>,
    ) -> Vec<(String, LogicalTy)> {
        self.scoped(vec![TyParam {
            name: v.into(),
            bounds,
            maybe_linear: false,
            copy: false,
            phantom: false,
        }])
        .scope_context(st)
    }

    /// Keep the admitted declarations, with a fresh telescope. No
    /// function or initializer index is carried across programs.
    pub(super) fn fork_logic(&self) -> CheckedLogicEnv {
        let mut env = self.env.borrow_mut();
        let env = env.as_mut().expect("admission checked before dispatch");
        env.share();
        env.fork()
    }

    /// Fork only after global checks. Construct the non-Send telescope
    /// and scoped views on the worker that owns them.
    pub(super) fn worker(&self) -> impl FnOnce() -> Self + Send + use<'p> {
        let program = self.program;
        let functions = self.functions.clone();
        let logic = self.fork_logic();
        move || Kernel {
            program,
            functions,
            env: Rc::new(RefCell::new(Ok(logic))),
            reads: None,
            held: Rc::default(),
            head_images: Rc::default(),
            tele: Rc::default(),
            constants: Rc::default(),
            types: Known::default(),
            scope: vec![],
        }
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
            head_images: Rc::clone(&self.head_images),
            tele: Rc::clone(&self.tele),
            constants: Rc::clone(&self.constants),
            types: self.types.rescoped(),
            scope,
        }
    }

    /// This kernel under the type parameters `added` beside its own.
    pub fn scoped_with(&self, added: Vec<TyParam>) -> Kernel<'p> {
        self.scoped(self.scope.iter().cloned().chain(added).collect())
    }

    /// Go on under the type parameters `scope`.
    pub fn rescope(&mut self, scope: Vec<TyParam>) {
        self.scope = scope;
        self.types.scoped = RefCell::default();
    }

    /// Whether `name` is one of the type parameters this kernel is under.
    fn has_type_param(&self, name: &str) -> bool {
        self.scope.iter().any(|q| q.name == name)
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
            program: self.program,
            l,
            names: &names,
        };
        let id = lower_id(st, &scope, &mut Memo::default(), t)?;
        Ok(tree(st, id))
    }

    /// The implementation-resolution view of this kernel, which needs no
    /// logic environment ([`Impls`]).
    pub(super) fn impls(&self) -> Impls<'p, '_> {
        Impls {
            program: self.program,
            scope: &self.scope,
            known: Some(&self.types),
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
    pub fn bound_closure(&self, st: &mut Store, i: &str) -> Vec<Name> {
        self.impls().bound_closure(st, i)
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
                    let recv = Ty::Param {
                        name: y.clone().into(),
                    };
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
        let image = |st: &mut Store, t: &Ty| self.image(st, t);
        let mut s = self.type_terms_ev(st, &image, types, params, true, evs, &asked);
        s.extend(indices.iter().cloned());
        let impls = self.impls();
        // substitution carries evidence (`core.check.evidence`)
        let ty = |st: &mut Store, t: &Ty| {
            let u = impls
                .annotate_ev(&mut |u| impls.under(params).norm_ty(st, u), params, evs, t)
                .map_ev(st, &mut |st, e| {
                    impls
                        .subst_ev(st, types, indices, evs, params, e)
                        .unwrap_or_else(|| e.clone())
                });
            let u = u.subst(st, types, &s);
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
                    *index = index.subst(st, &s);
                }
                for (_, value) in &mut bound.bindings {
                    *value = ty(st, value);
                }
            }
        }
        out.generic = sig
            .generic
            .iter()
            .map(|(x, a)| (x.clone(), a.subst(st, &s)))
            .collect();
        out.params = sig
            .params
            .iter()
            .map(|(x, (m, t))| (x.clone(), (*m, ty(st, t))))
            .collect();
        for n in &mut out.needs {
            n.ty = n.ty.subst(st, &s);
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
            .map(|(x, a)| (x.clone(), a.subst(st, &s)))
            .collect();
        if !captured.is_empty() {
            rename_binders(&mut out, |x| lookup(&captured, x).cloned());
        }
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
        this: Option<&super::Ev>,
    ) -> Option<super::FnSig> {
        let t = declared(&self.program.traits, i)?;
        let ts: Vec<Ty> = ts.iter().map(|t| self.norm_ty(st, t)).collect();
        let (recv, args) = ts.split_first()?;
        if args.len() != t.params.len() || idx.len() != t.indices.len() {
            return None;
        }
        let sig = lookup(&t.members, m)?;
        let given = index_names(&t.indices, idx);
        if !lens_given(st, &given, sig.types()) {
            return None;
        }
        // that the receiver implements the trait is the call's first piece
        // of evidence (`core.check.evidence`); every implementation names a
        // function for `m` or the trait a default (`core.check.trait`)
        let mut types = vec![(Name::new("Self"), recv.clone())];
        types.extend(t.params.iter().cloned().zip(args.iter().cloned()));
        let lead = lead(st, t);
        let evs = vec![(Name::new("Self"), this.into_iter().cloned().collect())];
        Some(self.subst_sig(st, &types, &lead, sig, &given, &evs))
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
        if ts.len() != n {
            return false;
        }
        let refined = default.filter(|fs| fs.type_params.get(..n) != Some(&trait_lead[..]));
        let Some(fs) = refined else {
            // nothing but the receiver's `Self: I`
            let b = Bound {
                r#trait: *r#trait,
                args: ts[1..].to_vec().into(),
                indices: idx.clone(),
                bindings: List::new(),
            };
            return matches!(es, [e] if self.impls().check_evidence(st, e, &ts[0], &b));
        };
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
                .all(|((u, b), e)| self.impls().check_evidence(st, e, u, b))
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

    /// The dictionary of the logical type `x` for the trait `i`, which has
    /// no parameters: the witness of the implementation that applies
    /// (`logic.hole.laws`); or the variable of a
    /// bound in scope; `None` when there is neither.
    pub fn logical_witness(&self, st: &mut Store, x: Tm, i: &str) -> Option<Tm> {
        let t = self.ty_of_model(st, x, i, FUEL);
        let image = |st: &mut Store, u: &Ty| self.image(st, u);
        // the dictionary of the evidence elaboration's search finds
        let e = self.impls().search_evidence(&t, i, &[])?;
        self.ev_dict(st, &image, true, &e)
    }

    /// The logical type `x`, as the kernel spells it, as programs write it:
    /// the model of the type [`Kernel::logical_witness`] finds it to be.
    pub fn written_type(&self, st: &mut Store, x: Tm, i: &str) -> Tm {
        match self.ty_of_model(st, x, i, FUEL) {
            Ty::Logical {
                ty: LogicalTy::Ty { r#type },
            } => r#type,
            t => self.model_image(st, &t),
        }
    }

    /// The type whose model is the logical type `x`, as far as the heads of
    /// `i`'s implementations without trait arguments spell it: the head of
    /// the one implementation whose model matches `x`, at the types its
    /// parameters' models match, found the same way; a type parameter in
    /// scope by its name; `x` itself as a logical type where none matches.
    /// A relation is over its type's model, not its snapshot: `[T]`'s model
    /// is the plain list.
    fn ty_of_model(&self, st: &mut Store, x: Tm, i: &str, fuel: u32) -> Ty {
        let logical = Ty::Logical {
            ty: LogicalTy::Ty { r#type: x },
        };
        if fuel == 0 {
            return logical;
        }
        let xt = super::tree::tree(st, x);
        match &xt {
            super::TmTree::Var { x: v } if self.has_type_param(v) => {
                return Ty::Param {
                    name: v.clone().into(),
                };
            }
            super::TmTree::App { .. }
            | super::TmTree::Const { .. }
            | super::TmTree::ShapeTy { .. } => {}
            // any other variable, or a type no implementation's head spells
            _ => return logical,
        }
        let mut found = None;
        // `i`'s implementations first; then any other's, the type being
        // the same whichever spells it
        let all = || self.program.impls.iter().enumerate();
        let impls = all().filter(|(_, m)| m.r#trait == i);
        let others = all().filter(|(_, m)| m.r#trait != i);
        for (at, m) in impls.chain(others) {
            if !m.args.is_empty() || !m.indices.is_empty() || matches!(m.ty, Ty::Param { .. }) {
                continue;
            }
            let vars: Vec<&str> = m.type_params.iter().map(|q| q.name.as_str()).collect();
            let models: Vec<String> = vars.iter().map(|v| model_name(v)).collect();
            let cached = self.head_images.borrow().get(&at).cloned();
            let head = match cached {
                Some(h) => h,
                None => {
                    // the head's model as the kernel spells types, its
                    // parameters types in its context
                    let head = self.model_image(st, &m.ty);
                    let sort = mk::sort(st, 1);
                    let ctx: Vec<(String, LogicalTy)> = vars
                        .iter()
                        .map(|v| v.to_string())
                        .chain(models.iter().cloned())
                        .map(|v| (v, LogicalTy::Ty { r#type: sort }))
                        .collect();
                    let h = self
                        .lowered(st, &ctx, head)
                        .map(|h| Rc::new(super::tree::tree(st, h)));
                    self.head_images.borrow_mut().insert(at, h.clone());
                    h
                }
            };
            let Some(head) = head else {
                continue;
            };
            let mut s = vec![];
            let pattern: Vec<&str> = models.iter().map(|m| &**m).collect();
            if !match_image(&pattern, &mut s, &head, &xt, 0) {
                continue;
            }
            // each parameter at what its model matched
            let at = |(v, a): (&&str, &String)| {
                let (_, u) = s.iter().find(|(b, _)| b == a)?;
                Some((Name::new(v), u.clone()))
            };
            let Some(s) = vars.iter().zip(&models).map(at).collect::<Option<Vec<_>>>() else {
                continue;
            };
            found = Some((m, s));
            break;
        }
        let Some((m, s)) = found else {
            return logical;
        };
        let mut sigma = vec![];
        for (a, u) in s {
            let u = super::tree::id(st, &u);
            sigma.push((a, self.ty_of_model(st, u, i, fuel - 1)));
        }
        m.ty.subst_types(&sigma)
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
        let (_, path) = self.impls().path_to(&i.ty, &[me], &mut { at })?;
        let (j, rest) = path.split_first()?;
        let mut e = i.supers.get(*j)?.clone();
        for &n in rest {
            e = self.impls().follow_ev(st, &e, n)?;
        }
        let image = |st: &mut Store, u: &Ty| self.image(st, u);
        self.ev_dict(st, &image, true, &e)
    }

    /// The dictionary evidence gives (`Kernel.evDict`,
    /// `core.check.evidence`): a bound's one dictionary variable for its
    /// trait at the end of the path, whatever the path; or the
    /// implementation's witness with its parameters' logical variables
    /// replaced as [`Self::type_terms_ev`] gives them, its bounds'
    /// dictionaries by its requirements' evidence.
    fn ev_dict(
        &self,
        st: &mut Store,
        image: &dyn Fn(&mut Store, &Ty) -> Tm,
        models: bool,
        e: &super::Ev,
    ) -> Option<Tm> {
        match e {
            super::Ev::Bound { recv, k, via } => {
                let Ty::Param { name } = recv else {
                    return None;
                };
                let b = self.impls().bound_along(st, recv, *k, via)?;
                let key = self.bound_key(st, name, &b.r#trait, &b.args);
                Some(mk::var(st, &dict_name(name, &key)))
            }
            super::Ev::Impl {
                name, types, reqs, ..
            } => {
                let m = self.impls().impl_named(st, name)?;
                if m.type_params.is_empty() {
                    return Some(m.witness);
                }
                let sigma: Vec<(Name, Ty)> = m
                    .type_params
                    .iter()
                    .map(|q| q.name)
                    .zip(types.iter().cloned())
                    .collect();
                let evs = evidence_for(&m.type_params, reqs);
                let asked = Asked::by(|note| {
                    m.witness.any_var(st, note);
                });
                let terms =
                    self.type_terms_ev(st, image, &sigma, &m.type_params, models, &evs, &asked);
                Some(m.witness.subst(st, &terms))
            }
        }
    }

    /// Type arguments as terms for the logical variables of the type
    /// parameters `params` (`Kernel.typeTermsWith`): snapshot types, and with
    /// `models` model types and model functions (`Kernel.typeModelTerms`),
    /// for each parameter and each associated type of a bound it brings;
    /// and the bounds' dictionaries, by `evs`, the evidence of each
    /// parameter's bounds: a declared bound's dictionary is its evidence's,
    /// and a supertrait's that of a bound's evidence along the way. Of all
    /// these, those `asked` for.
    #[allow(clippy::too_many_arguments)]
    fn type_terms_ev(
        &self,
        st: &mut Store,
        image: &dyn Fn(&mut Store, &Ty) -> Tm,
        types: &[(Name, Ty)],
        params: &[TyParam],
        models: bool,
        evs: &[(Name, Vec<super::Ev>)],
        asked: &Asked,
    ) -> Vec<(String, Tm)> {
        type Read<'a> = (String, &'a dyn Fn(&mut Store, &Ty) -> Tm);
        let model = |st: &mut Store, t: &Ty| self.model_image(st, t);
        let model_fn = |st: &mut Store, t: &Ty| self.model_fn(st, t);
        // the variables of the type variable `v`, and what each is of its type
        let vars = |v: String| -> Vec<Read> {
            let mut out: Vec<Read> = vec![];
            if models {
                out.push((model_name(&v), &model));
                out.push((model_fn_name(&v), &model_fn));
            }
            out.push((v, image));
            out.retain(|(x, _)| asked.has(x));
            out
        };
        let mut out = vec![];
        for (a, t) in types.iter().filter(|(a, _)| asked.of(a)) {
            for (x, read) in vars(a.to_string()) {
                out.push((x, read(st, t)));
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
                // the dictionary of a brought bound: a declared bound's
                // evidence's; a supertrait's that of a declared bound's
                // evidence along the first path of supertraits to it; at a
                // type parameter with no evidence, the bound's one variable
                // for the trait in scope. No implementation is looked for
                // (`core.check.evidence`).
                let at = |c: &Bound| c.r#trait == formal.r#trait && c.args == formal.args;
                let declared = q
                    .bounds
                    .iter()
                    .zip(es)
                    .find(|(d, _)| at(d))
                    .map(|(_, e)| e.clone())
                    .or_else(|| self.impls().brought_ev(st, q, es, &mut { at }));
                let dict = match (&declared, t) {
                    (Some(e), _) => self.ev_dict(st, image, models, e),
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
                    let these = vars(assoc_name(a, &key, n));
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
                                self.model_image(st, u)
                            } else {
                                image(st, u)
                            }
                        })
                        .collect();
                    let indices = (0..as_.len() as u32)
                        .rev()
                        .map(|j| mk::bound(st, j))
                        .collect();
                    let assoc = Ty::Assoc {
                        r#trait: tr.name.clone().into(),
                        name: (*n),
                        args: std::iter::once(t.clone())
                            .chain(b.args.iter().cloned())
                            .collect(),
                        indices,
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

    /// A declaration's type parameters at `types` meet their bounds
    /// (`Kernel.boundsMetBy`, `core.check.instance`): by the evidence `es`
    /// the type instance carries, one per bound in order
    /// (`core.check.evidence`).
    fn bounds_met_by(
        &self,
        st: &mut Store,
        params: &[TyParam],
        types: &[Ty],
        es: &[super::Ev],
    ) -> bool {
        let sigma: Vec<(Name, Ty)> = params
            .iter()
            .map(|q| q.name)
            .zip(types.iter().cloned())
            .collect();
        let bounds: Vec<(&Ty, Bound)> = params
            .iter()
            .zip(types)
            .flat_map(|(q, t)| {
                let sigma = &sigma;
                q.bounds.iter().map(move |b| (t, b.subst(sigma)))
            })
            .collect();
        es.len() == bounds.len()
            && es
                .iter()
                .zip(&bounds)
                .all(|(e, (t, b))| self.impls().check_evidence(st, e, t, b))
    }

    #[allow(clippy::too_many_arguments)]
    fn fields_at(
        &self,
        st: &mut Store,
        images: ArgImages,
        d: &StructDecl,
        types: &[Ty],
        indices: &[Tm],
        es: &[super::Ev],
        siblings: Siblings,
    ) -> Option<Vec<(String, Ty)>> {
        let mut iota: Vec<(String, Tm)> = d
            .indices
            .iter()
            .cloned()
            .zip(indices.iter().cloned())
            .collect();
        let fits = indices.len() == d.indices.len()
            && types.len() == d.type_params.len()
            && lens_given(st, &iota, d.fields.iter().map(|f| &f.1))
            && self.bounds_met_by(st, &d.type_params, types, es);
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
        let mut s = self.type_terms_ev(st, images.snapshot, &types, params, false, &evs, &asked);
        // a logical field of type `ModelOf<a>` names `a::model`, the type
        // argument's model type (`types.logical.model`)
        for (a, t) in &types {
            if asked.has(&model_name(a)) {
                let m = (images.model)(st, t);
                s.push((model_name(a), m));
            }
        }
        s.extend(iota.iter().cloned());
        let mut fields = Vec::with_capacity(d.fields.len());
        for (f, t) in &d.fields {
            let t = self.decl_ty_at(st, &d.type_params, &types, &evs, &iota, &s, t);
            fields.push((f.clone(), t));
            if let Siblings::Named = siblings {
                // in the same substitution as the arguments, which it must
                // not reach into; a field hides a parameter spelled as it
                let name = mk::var(st, &field_name(f));
                iota.insert(0, (f.to_string(), name));
                s.insert(0, (f.to_string(), name));
            }
        }
        Some(fields)
    }

    /// A type a declaration writes over its type parameters `params`, at
    /// `types`, its logical variables and indices as `s` gives them:
    /// substitution carries evidence, each bounded type and projection
    /// taking what meets its bounds at `types` from `evs`
    /// (`Kernel.Program.declTyAt`, `core.check.evidence`).
    #[allow(clippy::too_many_arguments)]
    fn decl_ty_at(
        &self,
        st: &mut Store,
        params: &[TyParam],
        types: &[(Name, Ty)],
        evs: &[(Name, Vec<super::Ev>)],
        iota: &[(String, Tm)],
        s: &[(String, Tm)],
        t: &Ty,
    ) -> Ty {
        let impls = self.impls();
        let u = impls
            .annotate_ev(&mut |u| impls.under(params).norm_ty(st, u), params, evs, t)
            .map_ev(st, &mut |st, e| {
                impls
                    .subst_ev(st, types, iota, evs, params, e)
                    .unwrap_or_else(|| e.clone())
            });
        u.subst(st, types, s)
    }

    /// The variants of an enum at type arguments (`EnumDecl.variantsAt`).
    fn variants_at(
        &self,
        st: &mut Store,
        image: &dyn Fn(&mut Store, &Ty) -> Tm,
        d: &super::EnumDecl,
        types: &[Ty],
        es: &[super::Ev],
    ) -> Option<Vec<(String, Vec<Ty>)>> {
        let fits =
            types.len() == d.type_params.len() && self.bounds_met_by(st, &d.type_params, types, es);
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
        let s = self.type_terms_ev(st, image, &types, &d.type_params, false, &evs, &asked);
        Some(
            d.variants
                .iter()
                .map(|(v, us)| {
                    let us = us
                        .iter()
                        .map(|u| self.decl_ty_at(st, &d.type_params, &types, &evs, &[], &s, u))
                        .collect();
                    (v.clone(), us)
                })
                .collect(),
        )
    }

    fn shape_of_ty_fuel(&self, st: &mut Store, fuel: u32, t: &Ty) -> Option<Shape> {
        if !matches!(t, Ty::Named { .. } | Ty::Assoc { .. } | Ty::Any { .. }) {
            return self.find_shape(st, fuel, t);
        }
        self.once(
            st,
            |k| &mut k.shapes,
            fuel,
            t,
            |st| self.find_shape(st, fuel, t),
        )
    }

    /// Answer a question about a type once.
    fn once<A: Copy>(
        &self,
        st: &mut Store,
        table: fn(&mut KnownTypes) -> &mut OfType<A>,
        fuel: u32,
        t: &Ty,
        find: impl FnOnce(&mut Store) -> A,
    ) -> A {
        let hash = crate::intern::hash_of(&(fuel, t));
        let known = self.types.about(t.is_closed());
        if let Some(a) = table(known.borrow_mut().within(st))
            .get(hash, |(f, u)| *f == fuel && exactly(|| u == t))
        {
            return *a;
        }
        let a = find(st);
        table(known.borrow_mut().within(st)).put(hash, (fuel, t.clone()), a);
        a
    }

    fn find_shape(&self, st: &mut Store, fuel: u32, t: &Ty) -> Option<Shape> {
        let scalar = |st: &mut Store, t: Tm| Some(mk::scalar(st, t));
        match t {
            Ty::Bool => {
                let b = bool_ty(st);
                scalar(st, b)
            }
            Ty::Char => {
                let ty = super::tree::id(st, &super::tree::char_ty());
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
            } => scalar(st, *r#type),
            Ty::Param { name } => {
                let v = mk::var(st, name);
                scalar(st, v)
            }
            Ty::Ptr { target } if fuel > 0 => {
                let inner = self.shape_of_ty_fuel(st, fuel - 1, target);
                let inner = Shape::as_type(st, inner);
                let ptr = c(st, "Ptr", &[]);
                let t = app(st, ptr, inner);
                scalar(st, t)
            }
            // the telescope of its elements: element `i`, already under the
            // binders of the elements before it, is not moved; a proof's
            // snapshot is the proof (`types.tuple.dependent`)
            Ty::Tuple { elems, proofs } if fuel > 0 => {
                let mut fields = Vec::with_capacity(elems.len());
                for (i, u) in elems.iter().enumerate() {
                    let s = self.shape_of_ty_fuel(st, fuel - 1, u)?;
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
            } if fuel > 0 => {
                let image = |st: &mut Store, t: &Ty| {
                    let s = self.shape_of_ty_fuel(st, fuel - 1, t);
                    Shape::as_type(st, s)
                };
                if let Some(e) = declared(&self.program.enums, name) {
                    let vs = self.variants_at(st, &image, e, args, &evidence.0)?;
                    let mut variants = vec![];
                    for (v, us) in &vs {
                        let ps = us
                            .iter()
                            .map(|u| self.shape_of_ty_fuel(st, fuel - 1, u))
                            .collect::<Option<Vec<_>>>()?;
                        let p = positional(st, &format!("{name}::{v}"), ps);
                        variants.push((v.clone(), p));
                    }
                    return Some(mk::enum_shape(st, name, &variants));
                }
                let d = declared(&self.program.structs, name)?;
                let model = |st: &mut Store, t: &Ty| match self.model_of_ty_fuel(st, fuel - 1, t) {
                    Some(m) => m,
                    None => image(st, t),
                };
                let d = &fields_bound(st, d);
                let images = ArgImages {
                    snapshot: &image,
                    model: &model,
                };
                let bound = Siblings::Bound;
                let fields = self.fields_at(st, images, d, args, indices, &evidence.0, bound)?;
                let shapes = fields
                    .iter()
                    .map(|(f, t)| {
                        let s = self.shape_of_ty_fuel(st, fuel - 1, t)?;
                        Some((
                            f.clone(),
                            match st.shape_view(s) {
                                ShapeView::Scalar { r#type } if d.proofs.contains(f) => {
                                    st.shape(ShapeView::Proof { prop: r#type })
                                }
                                _ => s,
                            },
                        ))
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(mk::record_shape(st, name, &shapes))
            }
            Ty::Assoc { .. } if fuel > 0 => match self.norm_ty(st, t) {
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
                u => self.shape_of_ty_fuel(st, fuel - 1, &u),
            },
            // RFC 0031: a slice's contents are a list of its elements'
            // snapshots with the proof that its length fits `usize`, an
            // array's that list with the proof of its length
            Ty::Str if fuel > 0 => {
                let byte = int_ty(st, 8, false);
                let text = slice_ty(st, self.usize(), byte);
                scalar(st, text)
            }
            Ty::Slice { elem } if fuel > 0 => {
                let e = self.shape_of_ty_fuel(st, fuel - 1, elem)?;
                let e = Shape::as_type(st, Some(e));
                let l = slice_ty(st, self.usize(), e);
                scalar(st, l)
            }
            Ty::Array { elem, len } if fuel > 0 => {
                let e = self.shape_of_ty_fuel(st, fuel - 1, elem)?;
                let e = Shape::as_type(st, Some(e));
                let n = self.len_of(st, len);
                let a = array_ty(st, e, n);
                scalar(st, a)
            }
            Ty::Any { .. } if t.is_logical() || fuel > 0 => {
                self.any_shape(st, t, &|st: &mut Store, h: &Ty| {
                    let s = self.shape_of_ty_fuel(st, fuel.saturating_sub(1), h);
                    Shape::as_type(st, s)
                })
            }
            _ => None,
        }
    }

    /// The snapshot type of a runtime type, where it is represented.
    pub fn shape_of_ty(&self, st: &mut Store, t: &Ty) -> Option<Shape> {
        self.shape_of_ty_fuel(st, FUEL, t)
    }

    pub(crate) fn image(&self, st: &mut Store, t: &Ty) -> Tm {
        let s = self.shape_of_ty(st, t);
        Shape::as_type(st, s)
    }

    /// The model type of a runtime type (`types.logical.model.structural`),
    /// where it is represented: an integer's is `Nat` or `Int`, any other
    /// scalar and a logical type are their own, a permission's is `()`, a
    /// struct or enum's is the inductive type its declaration names as its model at its type
    /// arguments' models. A type parameter, and an associated type of one,
    /// stands for itself: a run-time parameter's model is not yet a
    /// variable of its own.
    pub fn model_of_ty(&self, st: &mut Store, t: &Ty) -> Option<Tm> {
        self.model_of_ty_fuel(st, FUEL, t)
    }

    fn model_of_ty_fuel(&self, st: &mut Store, fuel: u32, t: &Ty) -> Option<Tm> {
        if !matches!(t, Ty::Named { .. } | Ty::Assoc { .. }) {
            return self.find_model(st, fuel, t);
        }
        self.once(
            st,
            |k| &mut k.models,
            fuel,
            t,
            |st| self.find_model(st, fuel, t),
        )
    }

    fn find_model(&self, st: &mut Store, fuel: u32, t: &Ty) -> Option<Tm> {
        match t {
            Ty::Char => Some(c(st, "Nat", &[])),
            Ty::Bool => Some(bool_ty(st)),
            Ty::Tuple { elems, .. } if elems.is_empty() => Some(unit_ty(st)),
            Ty::Int { signed, .. } => Some(c(st, if *signed { "Int" } else { "Nat" }, &[])),
            Ty::Logical {
                ty: LogicalTy::Ty { r#type },
            } => Some(*r#type),
            Ty::Param { name } => Some(mk::var(st, &model_name(name))),
            Ty::Named { name, args, .. } if fuel > 0 => {
                // a struct's own model, at its type arguments' snapshot and
                // model types (`types.logical.model.replace`)
                if let Some(d) = declared(&self.program.structs, name)
                    && let Some(o) = &d.own
                {
                    let mut sigma = vec![];
                    for (a, u) in d.type_params.iter().zip(args) {
                        let s = self.shape_of_ty_fuel(st, fuel - 1, u);
                        let image = Shape::as_type(st, s);
                        let m = match self.model_of_ty_fuel(st, fuel - 1, u) {
                            Some(m) => m,
                            None => image,
                        };
                        sigma.push((a.name.to_string(), image));
                        sigma.push((model_name(&a.name), m));
                    }
                    return Some(o.ty.subst(st, &sigma));
                }
                let m = declared(&self.program.structs, name)
                    .and_then(|d| d.model.clone())
                    .or_else(|| {
                        declared(&self.program.enums, name).and_then(|d| d.model.clone())
                    })?;
                let args = args
                    .iter()
                    .map(|u| self.model_of_ty_fuel(st, fuel - 1, u))
                    .collect::<Option<Vec<_>>>()?;
                let f = c(st, &m, &[]);
                Some(apps(st, f, args))
            }
            Ty::Assoc { .. } if fuel > 0 => match self.norm_ty(st, t) {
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
                u => self.model_of_ty_fuel(st, fuel - 1, &u),
            },
            // a tuple's is the tuple of its components' models, each a
            // component's snapshot type where it has no model of its own,
            // its proofs left out, each component named by its position;
            // none where no component has one, or where one mentions a
            // component before it, the tuple then being seen by its
            // snapshot type (`types.tuple.dependent`)
            Ty::Tuple { elems, proofs } if fuel > 0 => {
                let kept: Vec<usize> = (0..elems.len()).filter(|i| !proofs.contains(i)).collect();
                let ms: Vec<Option<Tm>> = kept
                    .iter()
                    .map(|&i| self.model_of_ty_fuel(st, fuel - 1, &elems[i]))
                    .collect();
                if ms.iter().all(Option::is_none) {
                    return None;
                }
                let mut parts = vec![];
                for (&i, m) in kept.iter().zip(ms) {
                    let s = self.shape_of_ty_fuel(st, fuel - 1, &elems[i]);
                    if s.is_some_and(|s| super::terms::shape_bound_below(st, s, i as u32, 0)) {
                        return None;
                    }
                    let r = match m {
                        Some(m) => m,
                        None => Shape::as_type(st, s),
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
            Ty::Str if fuel > 0 => {
                let byte = c(st, "Nat", &[]);
                Some(list_ty(st, byte))
            }
            Ty::Array { elem, .. } | Ty::Slice { elem } if fuel > 0 => {
                let m = match self.model_of_ty_fuel(st, fuel - 1, elem) {
                    Some(m) => m,
                    None => {
                        let s = self.shape_of_ty_fuel(st, fuel - 1, elem)?;
                        Shape::as_type(st, Some(s))
                    }
                };
                Some(list_ty(st, m))
            }
            _ => None,
        }
    }

    /// The model type of a type argument, as a term; a type whose
    /// declaration names no model, or that holds one, is seen by its
    /// snapshot type.
    pub(crate) fn model_image(&self, st: &mut Store, t: &Ty) -> Tm {
        match self.model_of_ty(st, t) {
            Some(m) => m,
            None => self.image(st, t),
        }
    }

    /// The function from a type argument's snapshots to its models
    /// (`Kernel.modelFn`): a type variable's is its model function
    /// variable, a type with a model `fun x => model x : M`, and any other
    /// the identity.
    fn model_fn(&self, st: &mut Store, t: &Ty) -> Tm {
        self.model_fn_fuel(st, FUEL, t)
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

    // Mirrors composedModel in CoreSpec.Kernel. Shape-only conversion
    // cannot recover the model function of a nested type argument.
    fn has_own_arg(&self, fuel: u32, ty: &Ty) -> bool {
        if let Ty::Tuple { elems, proofs } = ty {
            return fuel != 0
                && proofs.is_empty()
                && elems.iter().any(|u| self.has_own_arg(fuel - 1, u));
        }
        let Ty::Named { name, args, .. } = ty else {
            return false;
        };
        fuel != 0
            && (declared(&self.program.structs, name).is_some_and(|d| d.own.is_some())
                || args.iter().any(|u| self.has_own_arg(fuel - 1, u)))
    }

    fn composed_model(&self, st: &mut Store, fuel: u32, ty: &Ty) -> Option<Tm> {
        // Tuple fields retain their own models under generic wrappers, too.
        if let Ty::Tuple { elems, proofs } = ty {
            if !proofs.is_empty() || !elems.iter().any(|u| self.has_own_arg(FUEL, u)) {
                return None;
            }
            let domain = self.shape_of_ty(st, ty)?;
            let domain = mk::shape_ty(st, domain);
            let model = self.model_of_ty(st, ty)?;
            let View::ShapeTy { s } = st.tm_view(model) else {
                return None;
            };
            let x = mk::bound(st, 0);
            let mut parts = vec![];
            for (i, u) in elems.iter().enumerate() {
                let f = self.model_fn_fuel(st, fuel, u);
                let at = mk::field(st, x, &i.to_string());
                parts.push(app(st, f, at));
            }
            let body = mk::record(st, s, &parts);
            return Some(mk::lam(st, domain, body));
        }
        let Ty::Named {
            name,
            args,
            indices,
            evidence,
        } = ty
        else {
            return None;
        };
        if !args.iter().any(|u| self.has_own_arg(FUEL, u)) {
            return None;
        }
        let s = self.shape_of_ty(st, ty)?;
        let domain = mk::shape_ty(st, s);
        let args_m = args
            .iter()
            .map(|u| self.model_of_ty(st, u))
            .collect::<Option<Vec<_>>>()?;
        let value = mk::bound(st, 0);
        let image = |st: &mut Store, u: &Ty| self.image(st, u);
        let body = if let Some(e) = declared(&self.program.enums, name) {
            let m = e.model.as_ref()?;
            let mut arms = vec![];
            for (v, us) in self.variants_at(st, &image, e, args, &evidence.0)? {
                let mut parts = args_m.clone();
                for (i, u) in us.iter().rev().enumerate().rev() {
                    let f = self.model_fn_fuel(st, fuel, u);
                    let x = mk::bound(st, i as u32);
                    parts.push(app(st, f, x));
                }
                let ctor = c(st, &format!("{m}.{v}"), &[]);
                let mut arm = apps(st, ctor, parts);
                for u in us.iter().rev() {
                    let dom = self.image(st, u);
                    arm = mk::lam(st, dom, arm);
                }
                arms.push(arm);
            }
            let head = c(st, m, &[]);
            let result = apps(st, head, args_m);
            let motive = mk::lam(st, domain, result);
            mk::cases(st, s, value, motive, 1, &arms)
        } else {
            let d = declared(&self.program.structs, name)?;
            let m = d.model.as_ref()?;
            let model = |st: &mut Store, u: &Ty| self.model_image(st, u);
            let bound = fields_bound(st, d);
            let images = ArgImages {
                snapshot: &image,
                model: &model,
            };
            let siblings = Siblings::Bound;
            let es = &evidence.0;
            let fields = self.fields_at(st, images, &bound, args, indices, es, siblings)?;
            let mut parts = args_m;
            for (name, u) in fields {
                let f = self.model_fn_fuel(st, fuel, &u);
                let x = mk::field(st, value, &name);
                parts.push(app(st, f, x));
            }
            let ctor = c(st, &format!("{m}.mk"), &[]);
            apps(st, ctor, parts)
        };
        Some(mk::lam(st, domain, body))
    }

    fn model_fn_fuel(&self, st: &mut Store, fuel: u32, t: &Ty) -> Tm {
        self.once(
            st,
            |k| &mut k.model_fns,
            fuel,
            t,
            |st| self.find_model_fn(st, fuel, t),
        )
    }

    fn find_model_fn(&self, st: &mut Store, fuel: u32, t: &Ty) -> Tm {
        // an array's or a slice's: its list, each element mapped to its
        // model, or the list itself where an element is its own model
        // (RFC 0031)
        let seq = |st: &mut Store, u: &Ty, xs: Tm| {
            let body = match (fuel, self.model_of_ty(st, u)) {
                (1.., Some(m)) => {
                    let e = self.image(st, u);
                    let f = self.model_fn_fuel(st, fuel - 1, u);
                    list_map(st, e, m, f, xs)
                }
                _ => xs,
            };
            let domain = self.image(st, t);
            mk::lam(st, domain, body)
        };
        match self.norm_ty(st, t) {
            Ty::Char => {
                use super::tree as tr;
                return tr::id(
                    st,
                    &tr::lam(tr::char_ty(), tr::char_model(super::TmTree::Bound { i: 0 })),
                );
            }
            Ty::Array { elem, len } => {
                let e = self.image(st, &elem);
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
                let e = int_ty(st, 8, false);
                let r = slice_range(st, self.usize(), e);
                let b0 = mk::bound(st, 0);
                let xs = seq_list(st, e, r, b0);
                return seq(st, &byte, xs);
            }
            Ty::Slice { elem } => {
                let e = self.image(st, &elem);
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
            normalized @ Ty::Tuple { .. } if fuel > 0 => {
                if let Some(f) = self.composed_model(st, fuel - 1, &normalized) {
                    return f;
                }
            }
            // a struct's own model: its definition at the type arguments'
            // logical variables, applied to the snapshot
            // (`types.logical.model.replace`)
            Ty::Named { name, args, .. } if fuel > 0 => {
                if let Some(d) = declared(&self.program.structs, &name)
                    && let Some(o) = &d.own
                {
                    let mut xs = vec![];
                    for (_, u) in d.type_params.iter().zip(&args) {
                        xs.push(self.image(st, u));
                        xs.push(self.model_image(st, u));
                        xs.push(self.model_fn_fuel(st, fuel - 1, u));
                    }
                    xs.push(mk::bound(st, 0));
                    let f = c(st, &o.r#fn, &[]);
                    let body = apps(st, f, xs);
                    let domain = match self.shape_of_ty(st, t) {
                        Some(s) => mk::shape_ty(st, s),
                        None => self.image(st, t),
                    };
                    return mk::lam(st, domain, body);
                }
                let normalized = self.norm_ty(st, t);
                if let Some(f) = self.composed_model(st, fuel - 1, &normalized) {
                    return f;
                }
            }
            _ => {}
        }
        let b0 = mk::bound(st, 0);
        let body = match self.model_of_ty(st, t) {
            Some(r) => mk::model(st, b0, r),
            None => b0,
        };
        // the binder's domain is the snapshot type as a shape, so that the
        // model reads it (`KTm.shape?`)
        let domain = match self.shape_of_ty(st, t) {
            Some(s) => mk::shape_ty(st, s),
            None => self.image(st, t),
        };
        mk::lam(st, domain, body)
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
                let d = declared(&self.program.structs, name)?;
                self.fields_at(
                    st,
                    ArgImages {
                        snapshot: &|st, t| self.image(st, t),
                        model: &|st, t| self.model_image(st, t),
                    },
                    d,
                    args,
                    indices,
                    &evidence.0,
                    Siblings::Named,
                )
            }
            _ => None,
        }
    }

    /// `bs` with each bound after the bounds whose dictionaries its trait's
    /// interface takes (`TraitDecl::super_dicts`), otherwise in order, so
    /// that each dictionary's type names only dictionaries before it
    /// (`Kernel.dictOrder`).
    fn dict_order(&self, bs: Vec<(Name, Bound)>) -> Vec<(Name, Bound)> {
        fn visit(
            k: &Kernel<'_>,
            bs: &[(Name, Bound)],
            b: &(Name, Bound),
            fuel: usize,
            out: &mut Vec<(Name, Bound)>,
        ) {
            if out.iter().any(|o| o.0 == b.0) {
                return;
            }
            if fuel > 0
                && let Some(t) = declared(&k.program.traits, &b.1.r#trait)
            {
                // a super-dictionary is the trait's first slot
                for n in &t.super_dicts {
                    if let Some(c) = bs.iter().find(|c| c.0 == n.r#trait) {
                        visit(k, bs, c, fuel - 1, out);
                    }
                }
            }
            if !out.iter().any(|o| o.0 == b.0) {
                out.push(b.clone());
            }
        }
        let mut out = vec![];
        for b in &bs {
            visit(self, &bs, b, bs.len(), &mut out);
        }
        out
    }

    /// The logical variables of the type parameters in scope. What is asked
    /// in a context is asked with these before it.
    pub fn scope_context(&self, st: &mut Store) -> Vec<(String, LogicalTy)> {
        let mut out = vec![];
        // Bounds can mention later parameters, as in T: IndexMut<I>.
        // Bind all carriers before lowering any dictionary type.
        for a in &self.scope {
            out.extend(type_var_context(st, &a.name));
        }
        for a in &self.scope {
            let me = Ty::Param { name: a.name };
            let slots = self.impls().bound_slots(st, a);
            for (key, b) in self.dict_order(slots.clone()) {
                let i = &b.r#trait;
                if let Some(t) = declared(&self.program.traits, i) {
                    let at = |c: &Bound| c.r#trait == b.r#trait && c.args == b.args;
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
                    for (as_, v) in index_tys.iter().zip(&assocs) {
                        if as_.is_empty() {
                            out.extend(type_var_context(st, v));
                        } else {
                            out.extend(indexed_var_context(st, v, as_));
                        }
                    }
                    let args = b.args.iter().map(|u| self.model_image(st, u)).collect();
                    // at each associated type: its variables, or the
                    // model type of the type the bound binds it to
                    let assocs = t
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
                    // each super-dictionary is the slot of its application
                    let dicts = super_dicts_at(t, &me, &b.args)
                        .iter()
                        .map(|s| {
                            let key = slots
                                .iter()
                                .find(|(_, o)| o.r#trait == s.r#trait && o.args == s.args)
                                .map_or(s.r#trait.as_str(), |(k, _)| k.as_str());
                            mk::var(st, &dict_name(&a.name, key))
                        })
                        .collect();
                    let model = mk::var(st, &model_name(&a.name));
                    out.push((
                        dict_name(&a.name, &key),
                        LogicalTy::Ty {
                            r#type: dict_ty(st, t, model, args, assocs, dicts),
                        },
                    ));
                }
            }
        }
        out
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
        let scope = self.scope_context(st);
        let wanted = scope.iter().chain(l);
        let lineage = st.lineage();
        let mut teles = self.tele.borrow_mut();
        let [tele, aside] = &mut *teles;
        let shared = |tele: &Telescope| {
            let both = tele.full.iter().zip(wanted.clone());
            both.take_while(|(a, b)| a == b).count()
        };
        let mut p = shared(tele);
        if p < tele.full.len().min(scope.len() + l.len()) {
            // an id of another store may name another term here
            let q = match proverb_store::terms::grown(&aside.lineage, &lineage) {
                true => shared(aside),
                false => 0,
            };
            if q > p {
                std::mem::swap(tele, aside);
                self.with_env(st, |env| {
                    env.swap_telescope();
                    Ok(())
                })?;
                p = q;
            } else if tele.full.len() - p > p {
                // most of it would go: it is kept beside the new one
                let keep = tele.before.get(p).copied().unwrap_or(tele.names.len());
                self.with_env(st, |env| {
                    env.part_telescope(keep);
                    Ok(())
                })?;
                *aside = tele.part(p, keep);
                std::mem::swap(tele, aside);
            }
        }
        let keep = tele.before.get(p).copied().unwrap_or(tele.names.len());
        // the tables of the telescopes `wanted` shares
        tele.ids.truncate(p + 1);
        if !proverb_store::terms::grown(&tele.lineage, &lineage) {
            // what the store's new lineage keeps of the old keeps its id
            let (nodes, ..) = proverb_store::terms::kept(&tele.lineage, &lineage);
            for ids in &mut tele.ids {
                ids.taken.retain(|t, id| t.0.0 < nodes && id.0 < nodes);
                ids.memo = Memo::beside(&tele.closed);
            }
            tele.closed.borrow_mut().keep(nodes);
        }
        tele.lineage = lineage;
        tele.full.truncate(p);
        tele.before.truncate(p);
        tele.names.truncate(keep);
        let mut more = vec![];
        for (x, a) in wanted.skip(p) {
            tele.before.push(tele.names.len());
            tele.full.push((x.clone(), a.clone()));
            let before = tele.full.len() - 1;
            tele.tables(before);
            // an entry is lowered under those before it, as `telescope`
            let scope = Scope {
                program,
                l: &tele.full,
                names: &tele.names,
            };
            let memo = &mut tele.ids[before].memo;
            if let Ok(t) = lower_ty_id(st, &scope, memo, a) {
                let value = match a {
                    LogicalTy::Defined { value, .. } => lower_id(st, &scope, memo, *value).ok(),
                    _ => None,
                };
                tele.names.push(x.clone());
                more.push((t, value));
            }
        }
        let mut bad = false;
        let result = self.with_env(st, |env| {
            if let Err(why) = env.set_stored_telescope(keep, &more) {
                bad = true;
                return Err(why);
            }
            let at = tele.full.len();
            tele.tables(at);
            let scope = Scope {
                program,
                l: &tele.full,
                names: &tele.names,
            };
            f(&scope, &mut tele.ids[at], env)
        });
        if bad {
            // forget the context: the kernel kept only part of it
            tele.full.truncate(p);
            tele.before.truncate(p);
            tele.names.truncate(keep);
            tele.ids.truncate(p + 1);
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
        let _p = if crate::study::in_hole() { if crate::study::lin_check() { crate::phase!("lin:check") } else { crate::phase!("kernel:check") } } else { crate::phase!("final:check") };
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
        self.under(st, l, |scope, ids, env| match (a, b) {
            (LogicalTy::Ty { r#type: a }, LogicalTy::Ty { r#type: b }) => {
                let a = interned(ids, env, scope, *a)?;
                let b = interned(ids, env, scope, *b)?;
                if env.equal_types_here(a, b)? {
                    Ok(())
                } else {
                    Err("inferred and claimed types differ".into())
                }
            }
            _ => {
                let a = interned_ty(ids, env, scope, a)?;
                let b = env.take_here(|st| {
                    let b = lower_ty_id(st, scope, &mut ids.memo, b)?;
                    Ok(super::terms::shift(st, b.into(), 1).0)
                })?;
                let (a, b) = (tree(env.store(), a), tree(env.store(), b));
                env.check_here(&[(a, None)], &Term::Bound { index: 0 }, &b)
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
        let _p = if crate::study::in_hole() { crate::phase!("kernel:first_same") } else { crate::phase!("final:first_same") };
        crate::count!("n:candidates", candidates.len());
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
        let _p = if crate::study::in_hole() { crate::phase!("kernel:same") } else { crate::phase!("final:same") };
        self.under(st, l, |scope, ids, env| {
            let t = interned(ids, env, scope, *t)?;
            let u = interned(ids, env, scope, *u)?;
            env.equal_ids_here(t, u)
        })
        .unwrap_or(false)
    }

    /// `t` with its head reduced by beta, let, iota and primitive steps,
    /// unfolding no named definition; `None` when the kernel does not
    /// represent it or it is already in that form. A proof-search
    /// convenience: a proof of the result is checked against `t`.
    pub fn reduce_head(&self, st: &mut Store, l: &[(String, LogicalTy)], t: &Tm) -> Option<Tm> {
        let _p = if crate::study::in_hole() { crate::phase!("kernel:reduce_head") } else { crate::phase!("final:reduce_head") };
        let (w, names) = self
            .under(st, l, |scope, ids, env| {
                let lowered = interned(ids, env, scope, *t)?;
                let w = env.whnf_opaque_id_here(lowered)?;
                Ok(((w != lowered).then_some(w), scope.names.to_vec()))
            })
            .ok()?;
        Some(embed_named_id(st, w?.into(), &names))
    }

    /// `t` as the kernel reads it, written back: a tuple's model as the
    /// tuple of its components' models, a type parameter's model as its
    /// model function applied (`core.model`). `None` when the kernel does
    /// not represent it. A proof-search convenience: it states a term the
    /// way the facts in scope state it.
    pub fn as_read(&self, st: &mut Store, l: &[(String, LogicalTy)], t: &Tm) -> Option<Tm> {
        let _p = if crate::study::in_hole() { crate::phase!("kernel:as_read") } else { crate::phase!("final:as_read") };
        let (w, names) = self
            .under(st, l, |scope, ids, env| {
                let lowered = interned(ids, env, scope, *t)?;
                Ok((lowered, scope.names.to_vec()))
            })
            .ok()?;
        Some(embed_named_id(st, w.into(), &names))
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
        let (w, names) = self
            .under(st, l, |scope, ids, env| {
                let lowered = interned(ids, env, scope, *t)?;
                let w = env.whnf_unfolding_id_here(lowered, name)?;
                Ok((w, scope.names.to_vec()))
            })
            .ok()?;
        Some(embed_named_id(st, w.into(), &names))
    }

    /// `t` as the kernel spells it, snapshot types as their runtime models.
    pub fn lowered(&self, st: &mut Store, l: &[(String, LogicalTy)], t: Tm) -> Option<Tm> {
        let (a, names) = self
            .under(st, l, |scope, ids, env| {
                Ok((interned(ids, env, scope, t)?, scope.names.to_vec()))
            })
            .ok()?;
        Some(embed_named_id(st, a.into(), &names))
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
        let (a, w, names) = self
            .under(st, l, |scope, ids, env| {
                let lowered = interned(ids, env, scope, *t)?;
                let (a, w) = read(env, lowered)?;
                Ok((a, w, scope.names.to_vec()))
            })
            .ok()?;
        Some((embed_named_id(st, a.into(), &names), w))
    }

    /// The weak head normal form of `t` under `l`, named definitions
    /// unfolded; `None` when the kernel does not type `t`. A proof-building
    /// convenience: what is built from it is checked when admitted.
    pub fn whnf(&self, st: &mut Store, l: &[(String, LogicalTy)], t: &Tm) -> Option<Tm> {
        let (w, names) = self
            .under(st, l, |scope, ids, env| {
                let lowered = interned(ids, env, scope, *t)?;
                Ok((env.whnf_id_here(lowered)?, scope.names.to_vec()))
            })
            .ok()?;
        Some(embed_named_id(st, w.into(), &names))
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
        // the motive's body, lowered under `l`, then `z`, then `hz`: its
        // indices are those it has under the two binders it goes under
        let mut inner = l.to_vec();
        inner.push((z.to_string(), LogicalTy::Ty { r#type: a_ty }));
        inner.push((hz.to_string(), LogicalTy::Ty { r#type: at_z }));
        let (body, u) = self.under(st, &inner, |scope, ids, env| {
            let body = interned_ty(ids, env, scope, motive)?;
            let u = env.sort_id_here(body)?;
            Ok((Tm::from(body), u))
        })?;
        let ([a_ty, a, b, h, w], names) = self.under(st, l, |scope, ids, env| {
            let mut low = |t: Tm| interned(ids, env, scope, t).map(Tm::from);
            let parts = [low(a_ty)?, low(a)?, low(b)?, low(h)?, low(w)?];
            Ok((parts, scope.names.to_vec()))
        })?;
        let eq_z = {
            let e = c(st, "Eq", &[w_univ]);
            let (a_ty, a) = (
                super::terms::shift(st, a_ty, 1),
                super::terms::shift(st, a, 1),
            );
            let z = mk::bound(st, 0);
            apps(st, e, [a_ty, a, z])
        };
        let motive = mk::lam(st, eq_z, body);
        let motive = mk::lam(st, a_ty, motive);
        let rec = c(st, "Eq.rec", &[u, w_univ]);
        let term = apps(st, rec, [a_ty, a, motive, w, b, h]);
        Ok(embed_named_id(st, term, &names))
    }

    pub fn snap(&self, st: &mut Store, t: &Ty) -> LogicalTy {
        match self.shape_of_ty(st, t) {
            Some(s) => LogicalTy::Snap { s },
            None => LogicalTy::None,
        }
    }

    /// What the instantiation `s` puts in for the variables `asked` for:
    /// those of its type parameters, then its own.
    fn terms_of(&self, st: &mut Store, s: &Inst, asked: &Asked) -> Vec<(String, Tm)> {
        let of_types = |x: &String| s.types.iter().any(|(a, _)| is_of(x, a));
        let names: Vec<String> = asked
            .0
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
        let image = |st: &mut Store, t: &Ty| self.image(st, t);
        let asked = Asked(RefCell::new(missing));
        let new = self.type_terms_ev(st, &image, &s.types, &s.params, true, &s.evidence, &asked);
        let rows = (asked.0.into_inner().into_iter()).map(|x| {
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

    pub fn subst(&self, st: &mut Store, s: &Inst, a: &LogicalTy) -> LogicalTy {
        let asked = Asked::by(|note| {
            a.any_var(st, note);
        });
        let terms = self.terms_of(st, s, &asked);
        a.subst(st, &terms)
    }

    pub fn subst_tm(&self, st: &mut Store, s: &Inst, t: &Tm) -> Tm {
        let asked = Asked::by(|note| {
            t.any_var(st, note);
        });
        let terms = self.terms_of(st, s, &asked);
        t.subst(st, &terms)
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
        let asked = Asked::by(|note| {
            t.any_term_var(st, note);
        });
        let terms = self.terms_of(st, s, &asked);
        let impls = self.impls();
        let u = impls
            .annotate_ev(
                &mut |u| impls.under(&s.params).norm_ty(st, u),
                &s.params,
                &s.evidence,
                t,
            )
            .map_ev(st, &mut |st, e| {
                impls
                    .subst_ev(st, &s.types, &s.terms, &s.evidence, &s.params, e)
                    .unwrap_or_else(|| e.clone())
            });
        u.subst(st, &s.types, &terms)
    }

    pub fn mentions_final(&self, st: &mut Store, a: &LogicalTy) -> bool {
        a.any_var(st, &is_final)
    }

    pub fn conv_ty(&self, st: &mut Store, t: &Ty, u: &Ty) -> bool {
        self.norm_ty(st, t) == self.norm_ty(st, u)
    }

    /// The snapshot of the scalar constant `k`, built the first time `st`
    /// asks for it ([`Constants`]).
    fn scalar(&self, st: &mut Store, k: Scalar) -> Tm {
        let mut known = self.constants.borrow_mut();
        if known.store != st.serial() {
            *known = Constants {
                store: st.serial(),
                ..Constants::default()
            };
        }
        *known.ids.entry(k).or_insert_with(|| match k {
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
                let range = slice_range(st, self.usize(), e);
                let nil = c(st, "List.Nil", &[]);
                let mut xs = app(st, nil, e);
                let cons = c(st, "List.Cons", &[]);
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
                seq_mk(st, e, range, xs, fits)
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
                if let View::Record { s, values } = view
                    && let ShapeView::Record { fields, .. } = st.shape_view(s)
                {
                    let fields = mk::parts_named(st, fields);
                    let values = st.tms_items(values);
                    return match fields.iter().zip(values).find(|e| &e.0.0 == f) {
                        Some(e) => e.1,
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
            RProj::Elem(_) | RProj::Range(..) => {
                mk::unrepresented(st, "an element of a sequence, read by elem")
            }
            RProj::Payload(w) => {
                let View::Variant { s, v, values } = view else {
                    return mk::unrepresented(
                        st,
                        "the payload of a value whose variant no case has bound",
                    );
                };
                let ShapeView::Enum { variants, .. } = st.shape_view(s) else {
                    return mk::unrepresented(
                        st,
                        "the payload of a value whose variant no case has bound",
                    );
                };
                let v = st.name(v).to_string();
                let variants = mk::parts_named(st, variants);
                match lookup(&variants, v.as_str()) {
                    Some(ps) if &v == w => {
                        let ps = *ps;
                        st.tm(View::Record { s: ps, values })
                    }
                    Some(_) => mk::unrepresented(st, "the payload of another variant"),
                    None => mk::unrepresented(st, "the payload of a variant"),
                }
            }
            RProj::Any => mk::unrepresented(st, "the payload of a trait value"),
        }
    }

    /// An array's or a slice's snapshot parts: the elements' snapshot type
    /// `E`, what its proof states of its list `R`, the same as a predicate
    /// of the list's length, and an array's length (`Kernel.seqParts`).
    fn seq_parts(&self, st: &mut Store, t: &Ty) -> Option<(Tm, Tm, Tm, Option<Tm>)> {
        match t {
            Ty::Array { elem, len } => {
                let e = self.image(st, elem);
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
                    self.image(st, elem)
                } else {
                    int_ty(st, 8, false)
                };
                let r = slice_range(st, self.usize(), e);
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
            RProj::Range(lo, hi) => {
                let Some((e, r, _, _)) = self.seq_parts(st, ty) else {
                    return mk::unrepresented(st, "a range of a non-sequence");
                };
                // RProj omits the proof that hi fits usize. Re-cap the
                // prefix at usize::MAX as in Kernel.withPart, so nested
                // writes have a well-typed old subview.
                let l = seq_list(st, e, r, *t);
                let top = mk::nat(st, self.usize_max());
                let take = c(st, "List.take", &[]);
                let prefix = apps(st, take, [e, *hi, l]);
                let capped = apps(st, take, [e, top, prefix]);
                let drop = c(st, "List.drop", &[]);
                let sub = apps(st, drop, [e, *lo, capped]);
                let bound = c(st, "List.range_le", &[]);
                let h = apps(st, bound, [e, *lo, top, prefix]);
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
        let ShapeView::Enum { variants, .. } = st.shape_view(s) else {
            return None;
        };
        let ps = *lookup(&mk::parts_named(st, variants), v)?;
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
                    let f = mk::lam(st, e, inner);
                    let modify = c(st, "List.modify", &[]);
                    let ys = apps(st, modify, [e, xs, *i, f]);
                    let keeps = c(st, "List.modify_keeps", &[]);
                    let h = seq_proof(st, e, r, *t);
                    let h = apps(st, keeps, [e, l, xs, *i, f, h]);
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
                let ShapeView::Enum { variants, .. } = st.shape_view(s) else {
                    unreachable!("payload_shape gives an enum");
                };
                let mut arms = vec![];
                for (w, ps) in mk::parts_named(st, variants) {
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
                mk::cases(st, s, *t, family, 1, &arms)
            }
            RProj::Range(lo, hi) => match self.seq_parts(st, ty) {
                Some((e, r, l, _)) => {
                    let parent = seq_list(st, e, r, *t);
                    let sr = slice_range(st, self.usize(), e);
                    let xs = seq_list(st, e, sr, inner);
                    let splice = c(st, "List.splice", &[]);
                    let ys = apps(st, splice, [e, parent, *lo, *hi, xs]);
                    let keeps = c(st, "List.splice_keeps", &[]);
                    let h = seq_proof(st, e, r, *t);
                    let h = apps(st, keeps, [e, l, parent, *lo, *hi, xs, h]);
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
                    len: Len::Word { name, .. },
                    ..
                },
                _,
            ) => mk::var(st, name),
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
                        let lt = c(st, "List.index_lt", &[]);
                        let pf = seq_proof(st, e, r, *t);
                        apps(st, lt, [e, xs, *i, n, h, pf])
                    }
                    None => h,
                };
                let get = c(st, "List.get", &[]);
                apps(st, get, [e, xs, *i, h])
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
                let (take, drop) = (c(st, "List.take", &[]), c(st, "List.drop", &[]));
                let taken = apps(st, take, [e, *hi, xs]);
                let sub = apps(st, drop, [e, *lo, taken]);
                // the range is at most `hi` long, and `hi` fits `usize`
                let len = list_len(st, e, sub);
                let max = mk::nat(st, self.usize_max());
                let range_le = c(st, "List.range_le", &[]);
                let le = apps(st, range_le, [e, *lo, *hi, xs]);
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
        match n {
            Len::Lit { n } => mk::nat(st, n),
            Len::Param { name } => mk::var(st, name),
            Len::Word { name, width } => int_model(st, *width, false, name),
        }
    }

    pub fn struct_(&self, st: &mut Store, t: &Ty, fs: &[(String, Tm)]) -> Tm {
        match self.shape_of_ty(st, t) {
            Some(s) if matches!(st.shape_view(s), ShapeView::Record { .. }) => {
                let ShapeView::Record { fields, .. } = st.shape_view(s) else {
                    unreachable!()
                };
                let fields = mk::parts_named(st, fields);
                let values: Vec<Tm> = fields
                    .iter()
                    .map(|(f, _)| match lookup(fs, f.as_str()) {
                        Some(v) => *v,
                        None => mk::unrepresented(st, &format!("the missing field {f}")),
                    })
                    .collect();
                mk::record(st, s, &values)
            }
            _ => mk::unrepresented(st, "a struct value"),
        }
    }

    fn enum_shape_of(&self, st: &mut Store, t: &Ty) -> Option<Shape> {
        self.shape_of_ty(st, t)
            .filter(|s| matches!(st.shape_view(*s), ShapeView::Enum { .. }))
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
                let w = mk::variant(st, s, v, &ys);
                LogicalTy::Ty {
                    r#type: eq(st, a, *t, w),
                }
            }
            None => LogicalTy::None,
        }
    }

    /// A tuple value of the tuple type `t`, from its components.
    pub fn tuple(&self, st: &mut Store, t: &Ty, ts: Vec<Tm>) -> Tm {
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
        let n = mk::nat(st, ts.len());
        let r = array_range(st, e, n);
        let nil = c(st, "List.Nil", &[]);
        let mut xs = app(st, nil, e);
        for x in ts.iter().rev() {
            let cons = c(st, "List.Cons", &[]);
            xs = apps(st, cons, [e, *x, xs]);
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
        let ShapeView::Enum { variants, .. } = st.shape_view(s) else {
            return LogicalTy::None;
        };
        let arms: Vec<Tm> = mk::parts_named(st, variants)
            .into_iter()
            .map(|(w, p)| {
                let comps: Vec<_> = match st.shape_view(p) {
                    ShapeView::Record { fields, .. } => {
                        st.parts_items(fields).into_iter().map(|e| e.1).collect()
                    }
                    _ => vec![],
                };
                let value = if w == v { "Bool.true" } else { "Bool.false" };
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
    pub fn repeated(&self, st: &mut Store, u: &Ty, t: &Tm, n: u64) -> Tm {
        let e = self.image(st, u);
        let n = mk::nat(st, n);
        let r = array_range(st, e, n);
        let rep = c(st, "List.replicate", &[]);
        let xs = apps(st, rep, [e, n, *t]);
        let len = c(st, "List.length_replicate", &[]);
        let h = apps(st, len, [e, n, *t]);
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
            } => return self.member_sig(st, r#trait, args, m, indices, evidence.first()),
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
        // `Classes` reads types through a shared closure
        let st = RefCell::new(st);
        self.classes(&|t| self.norm_ty(&mut st.borrow_mut(), t))
            .copy(t)
    }

    /// `Classes::phantom` under the type parameters in scope.
    pub fn phantom(&self, st: &mut Store, t: &Ty) -> bool {
        // `Classes` reads types through a shared closure
        let st = RefCell::new(st);
        self.classes(&|t| self.norm_ty(&mut st.borrow_mut(), t))
            .phantom(t)
    }

    /// `Classes::plain` under the type parameters in scope.
    pub fn plain(&self, st: &mut Store, t: &Ty) -> bool {
        // `Classes` reads types through a shared closure
        let st = RefCell::new(st);
        self.classes(&|t| self.norm_ty(&mut st.borrow_mut(), t))
            .plain(t)
    }

    fn classes<'a>(&'a self, norm: &'a dyn Fn(&Ty) -> Ty) -> Classes<'a> {
        Classes {
            structs: &self.program.structs,
            enums: &self.program.enums,
            traits: &self.program.traits,
            scope: &self.scope,
            norm,
        }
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

    /// A value of the type may be discarded (`types.class.discard`):
    /// nothing in it is declared `!Discard`, is a linear permission, or is
    /// a type parameter marked `?Discard` (`Kernel.isDiscardF`). A type with
    /// a `Drop` implementation is `Discard` whatever its fields are.
    pub(super) fn discard(&self, st: &mut Store, fuel: u32, t: &Ty) -> bool {
        let Some(n) = fuel.checked_sub(1) else {
            return false;
        };
        let t = self.norm_ty(st, t);
        let mut discard = |u: &Ty| self.discard(st, n, u);
        match t {
            Ty::Assoc { r#trait, name, .. } => declared(&self.program.traits, &r#trait)
                .is_some_and(|tr| {
                    tr.assocs.contains(&name) && !tr.maybe_linear_assocs.contains(&name)
                }),
            Ty::Tuple { elems, .. } => elems.iter().all(discard),
            Ty::Array { elem, .. } => discard(&elem),
            Ty::Any { binders, body, .. } => self
                .scoped(super::any::in_any(&self.scope, &binders))
                .discard(st, n, &body),
            Ty::Param { name } => self.scope.iter().any(|q| q.name == name && !q.maybe_linear),
            Ty::Named { name, args, .. } => {
                let sigma = |ps: &[TyParam]| {
                    ps.iter()
                        .map(|q| q.name)
                        .zip(args.iter().cloned())
                        .collect::<Vec<_>>()
                };
                if let Some(d) = declared(&self.program.structs, &name) {
                    let s = sigma(&d.type_params);
                    // A type with a `Drop` implementation is `Discard` whatever
                    // its fields are (`values.drop.discharges`).
                    !d.linear
                        && (d.drop.is_some()
                            || d.fields.iter().all(|f| discard(&f.1.subst_types(&s))))
                } else if let Some(d) = declared(&self.program.enums, &name) {
                    let s = sigma(&d.type_params);
                    if d.linear {
                        return false;
                    }
                    if d.union {
                        // a union is dropped only where its variant is known
                        // (`values.drop.union`): implicitly, only when plain
                        let payloads: Vec<Ty> = d
                            .variants
                            .iter()
                            .flat_map(|v| v.1.iter().map(|u| u.subst_types(&s)))
                            .collect();
                        return d.plain && payloads.iter().all(|u| self.plain(st, u));
                    }
                    d.drop.is_some()
                        || d.variants
                            .iter()
                            .all(|v| v.1.iter().all(|u| discard(&u.subst_types(&s))))
                } else {
                    false
                }
            }
            _ => true,
        }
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

    /// A struct type with a `Drop` implementation.
    pub fn has_drop_impl(&self, t: &Ty) -> bool {
        match t {
            Ty::Named { name, .. } => {
                declared(&self.program.structs, name).is_some_and(|d| d.drop.is_some())
            }
            _ => false,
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
                self.variants_at(st, &|st, t| self.image(st, t), e, args, &evidence.0)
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
                self.variants_at(st, &|st, t| self.image(st, t), e, args, &evidence.0)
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

    /// For a target of `enter` of a scope trait and the key it gave, the `exit` of the
    /// same implementation at that key: the member at the same receiver, or
    /// the function the implementation names, at the same arguments and
    /// evidence, the key its last logical argument (`Kernel.scopeExitOf`,
    /// `core.check.enter.pinned`).
    pub fn exit_of(&self, f: &super::Target, key: Tm) -> Option<super::Target> {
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
            indices: f.indices.iter().copied().chain([key]).collect(),
            evidence: f.evidence.clone(),
        })
    }

    pub fn usize(&self) -> u32 {
        self.program.pointer_width.unwrap_or(64)
    }

    fn usize_max(&self) -> u128 {
        (1u128 << self.usize()) - 1
    }

    /// The same full layout check as a defined C entry. Unit is allowed
    /// separately as a result, never as a parameter or a field.
    pub fn complete(&self, t: &Ty) -> bool {
        super::check::foreign_value(self.program, t, &mut std::collections::HashMap::new())
    }
}

/// The kernel term of the type or value `t` of a definition, as a tree.
pub fn lower_closed(st: &mut Store, t: Tm) -> Result<Term, String> {
    lower_under(st, &[], t)
}

/// A term under binders named `names`, outermost first, as a tree: a
/// variable named by one of them is that binder's index.
pub fn lower_under(st: &mut Store, names: &[String], t: Tm) -> Result<Term, String> {
    let scope = Scope {
        program: &Program::default(),
        l: &[],
        names,
    };
    let id = lower_id(st, &scope, &mut Memo::default(), t)?;
    Ok(tree(st, id))
}

/// A lowered term as a tree.
fn tree(st: &Store, t: Id) -> Term {
    stored::unfold(st, t).expect("a lowered term is a kernel term")
}

/// The terms lowered under one telescope ([`Telescope::ids`]).
#[derive(Default)]
struct Ids {
    /// By Core id, those the kernel took in.
    taken: std::collections::HashMap<Tm, Id>,
    memo: Memo,
}

impl Ids {
    fn beside(closed: &Rc<RefCell<Closed>>) -> Ids {
        Ids {
            memo: Memo::beside(closed),
            ..Ids::default()
        }
    }
}

/// `t` lowered and interned under the kept telescope, once per telescope.
fn interned(ids: &mut Ids, env: &mut CheckedLogicEnv, scope: &Scope, t: Tm) -> Result<Id, String> {
    if let Some(&id) = ids.taken.get(&t) {
        return Ok(id);
    }
    let id = env.take_here(|st| lower_id(st, scope, &mut ids.memo, t))?;
    ids.taken.insert(t, id);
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
        let mut once = |fuel, t, found| k.once(st, |k| &mut k.models, fuel, t, |_| found);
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

    fn compare(env: &mut CheckedLogicEnv, st: &mut Store, names: &[String], t: Tm) {
        env.with_store(st, |env| {
            let scope = Scope {
                program: &Program::default(),
                l: &[],
                names,
            };
            let got = interned(&mut Ids::default(), env, &scope, t);
            let expected = env.take_here(|st| lower_id(st, &scope, &mut Memo::default(), t));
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
        let mut kept = 0;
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
            let new = used.worker()();
            assert_eq!(used.type_of(st, l, &t), new.type_of(st, l, &t), "{l:?}");
            let a = LogicalTy::Ty { r#type: nat };
            assert_eq!(used.check(st, l, &t, &a), new.check(st, l, &t, &a));
            kept += usize::from(used.tele.borrow().iter().all(|t| t.full.len() > 4));
        }
        assert!(kept > 100, "two contexts were kept {kept} times");
    }

    /// A program over a library is admitted, or refused for the same
    /// reason, as when all of its declarations are read in afresh, whatever
    /// inductive types it adds.
    #[test]
    fn a_program_over_a_library_is_admitted_as_it_is_afresh() {
        use crate::proof_kernel::{Ctor, Inductive};
        let c = |name: &str, level: &[u32]| Term::Constant {
            name: name.into(),
            levels: level.to_vec(),
        };
        let over = |domain, body| Term::Pi {
            domain: Box::new(domain),
            body: Box::new(body),
        };
        // `name`, made from one value of `field`
        let holder = |name: &str, field: Term, after: Option<&str>| Inductive {
            name: name.into(),
            params: 0,
            r#type: Term::Sort { level: 1 },
            ctors: vec![Ctor {
                name: format!("{name}.mk"),
                r#type: over(field, c(name, &[])),
            }],
            after: after.map(str::to_string),
        };
        let define = |name: &str, r#type: Term, value: Term| Definition {
            name: name.into(),
            r#type,
            value: value.into(),
            opaque_body: false,
        };
        let is_type = |name: &str, value| define(name, Term::Sort { level: 1 }, value);
        let nat = || c("Nat", &[]);
        let mut library = crate::chapter13::prelude().clone();
        library.inductives.push(holder("Lib", nat(), None));
        library.definitions.push(is_type("Size", nat()));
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
            let extended = kernel.extended(&mut st, &p);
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
        assert_eq!((accepted, quick), (8, 6));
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

    #[test]
    fn repeated_subgraphs_stay_shared() {
        let st = &mut Store::new();
        let mut t = mk::var(st, "x");
        for _ in 0..32 {
            t = mk::app(st, t, t);
        }
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let mut expected = st.bound(0);
        for _ in 0..32 {
            expected = st.app(expected, expected);
        }
        env.with_store(st, |env| {
            let scope = Scope {
                program: &Program::default(),
                l: &[],
                names: &["x".into()],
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
