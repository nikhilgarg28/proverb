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
use super::terms::{ShapeId, ShapeView, Terms, TmId, View, mk};
use super::{
    Bound, Callee, Const, EnumDecl, Integer, Len, LogicalTy, Mode, NeedsParam, PermRecord, Program,
    Shape, StructDecl, Tm, Ty, TyParam,
};
use crate::layered::LayeredVec;
use crate::proof_kernel::{CheckedLogicEnv, Definition, Inductive, Term};
use crate::runtime_model::{self, record as dependent};
use crate::syntax::ModelOrigin;
use proverb_store::terms::{Id, Store, Sym};
use std::cell::RefCell;
use std::rc::Rc;

/// Type and term arguments for the parameters of a signature.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Inst {
    pub types: Vec<(String, Ty)>,
    pub terms: Vec<(String, Tm)>,
    /// The type parameters `types` instantiate, whose bounds say which
    /// dictionaries the logical variables of each stand for.
    pub params: Vec<TyParam>,
}

impl Inst {
    /// The newest binding of a name shadows older ones.
    pub fn bind(&self, x: &str, t: Tm) -> Inst {
        let mut terms = Vec::with_capacity(self.terms.len() + 1);
        terms.push((x.to_string(), t));
        terms.extend(self.terms.iter().cloned());
        Inst {
            types: self.types.clone(),
            terms,
            params: self.params.clone(),
        }
    }
}

/// The type parameters a trait's member signatures are written over:
/// `Self`, bounded by the trait at its own parameters, then those
/// parameters (`Kernel.TraitDecl.lead`).
/// The type of a witness of the trait `t` (`TraitDecl.dictTy`): its
/// interface applied to the receiver's model type, then the model types
/// of the trait's arguments and of its associated types.
pub fn dict_ty(st: &mut Store, t: &super::TraitDecl, me: Tm, args: Vec<Tm>, assocs: Vec<Tm>) -> Tm {
    apps(
        st,
        t.interface,
        std::iter::once(me).chain(args).chain(assocs),
    )
}

pub fn lead(st: &mut Store, t: &super::TraitDecl) -> Vec<TyParam> {
    std::iter::once(TyParam {
        length_param: false,
        name: "Self".to_string(),
        bounds: vec![Bound {
            r#trait: t.name.clone(),
            args: t
                .params
                .iter()
                .map(|p| Ty::Param { name: p.clone() })
                .collect(),
            indices: t.indices.iter().map(|(x, _)| mk::var(st, x)).collect(),
            bindings: vec![],
        }],
        // Any type may implement a trait, linear ones included: a default
        // body never drops a `Self` value.
        maybe_linear: true,
        copy: false,
    })
    .chain(t.params.iter().map(|p| TyParam {
        length_param: false,
        name: p.clone(),
        bounds: vec![],
        maybe_linear: false,
        copy: false,
    }))
    .collect()
}

pub fn lookup<'a, K: PartialEq + ?Sized, V: 'a>(
    list: impl IntoIterator<Item = &'a (String, V)>,
    key: &K,
) -> Option<&'a V>
where
    String: std::borrow::Borrow<K>,
{
    use std::borrow::Borrow;
    list.into_iter().find(|e| e.0.borrow() == key).map(|e| &e.1)
}

/// The name `final x` has in a `gives` block.
pub fn final_name(x: &str) -> String {
    format!("final {x}")
}

fn is_final(x: &str) -> bool {
    x.starts_with("final ")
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
/// a term of the logic: its free indices name those binders.
fn embed_named(st: &mut Store, t: &Term, names: &[String]) -> Tm {
    let t = embed(st, t);
    embed_named_id(st, t, names, 0)
}

fn embed_named_id(st: &mut Store, t: Tm, names: &[String], depth: u32) -> Tm {
    if st.info(t.0).loose() <= depth {
        return t;
    }
    match st.tm_view(t) {
        View::Bound { i } if i >= depth => {
            let j = (i - depth) as usize;
            match names.len().checked_sub(j + 1) {
                Some(k) => mk::var(st, &names[k]),
                None => t,
            }
        }
        View::App { f, a } => {
            let (f, a) = (
                embed_named_id(st, f, names, depth),
                embed_named_id(st, a, names, depth),
            );
            app(st, f, a)
        }
        View::Lam { domain, body } => {
            let d = embed_named_id(st, domain, names, depth);
            let b = embed_named_id(st, body, names, depth + 1);
            mk::lam(st, d, b)
        }
        View::Pi { domain, body } => {
            let d = embed_named_id(st, domain, names, depth);
            let b = embed_named_id(st, body, names, depth + 1);
            mk::pi(st, d, b)
        }
        View::LetE { ty, value, body } => {
            let ty = embed_named_id(st, ty, names, depth);
            let v = embed_named_id(st, value, names, depth);
            let b = embed_named_id(st, body, names, depth + 1);
            mk::let_e(st, ty, v, b)
        }
        _ => t,
    }
}

pub(super) fn kc(name: &str, levels: &[u32]) -> Term {
    Term::Constant {
        name: name.to_string(),
        levels: levels.to_vec(),
    }
}

pub(super) fn kapps(f: Term, xs: impl IntoIterator<Item = Term>) -> Term {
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
    let (domain, _) = runtime_model::integer_snapshot(width, signed)?;
    Ok((domain, kc(&fits_name(width, signed), &[])))
}

/// The snapshot type of an integer type, as a term.
pub fn int_ty(st: &mut Store, width: u32, signed: bool) -> Tm {
    super::tree::id(st, &super::tree::int_ty(width, signed))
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

/// The list of a sequence's snapshot `x`.
pub fn seq_list(st: &mut Store, e: Tm, r: Tm, x: Tm) -> Tm {
    let f = c(st, "PSigma.fst", &[1, 0]);
    let l = list_ty(st, e);
    apps(st, f, [l, r, x])
}

/// The proof a sequence's snapshot `x` carries, of `R` at its list.
pub fn seq_proof(st: &mut Store, e: Tm, r: Tm, x: Tm) -> Tm {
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

/// Restore the interval in the parent, retaining its original length
/// independently of the borrowed contents (Kernel.splice).
fn splice(st: &mut Store, parts: (Tm, Tm, Tm, Option<Tm>), t: Tm, lo: Tm, hi: Tm, xs: Tm) -> Tm {
    let (e, r, pred, _) = parts;
    let l = seq_list(st, e, r, t);
    let replace = c(st, "List.splice", &[]);
    let ys = apps(st, replace, [e, l, lo, hi, xs]);
    let old = seq_proof(st, e, r, t);
    let keeps = c(st, "List.splice_keeps", &[]);
    let proof = apps(st, keeps, [e, pred, l, lo, hi, xs, old]);
    seq_mk(st, e, r, ys, proof)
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
                ShapeView::Scalar { r#type } => r#type,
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
            LogicalTy::Perm { name, indices } => LogicalTy::Perm {
                name: name.clone(),
                indices: indices.iter().map(|t| t.subst(st, s)).collect(),
            },
            LogicalTy::Root { r } => LogicalTy::Root { r: *r },
            LogicalTy::Held { model } => LogicalTy::Held {
                model: model.subst(st, s),
            },
            LogicalTy::None => LogicalTy::None,
            LogicalTy::Defined { r#type, value } => LogicalTy::Defined {
                r#type: std::sync::Arc::new(r#type.subst(st, s)),
                value: value.subst(st, s),
            },
        }
    }

    pub fn any_var(&self, st: &Store, p: &dyn Fn(&str) -> bool) -> bool {
        match self {
            LogicalTy::Ty { r#type } => r#type.any_var(st, p),
            LogicalTy::Snap { s } => s.any_var(st, p),
            LogicalTy::Perm { indices, .. } => indices.iter().any(|t| t.any_var(st, p)),
            LogicalTy::Root { .. } => false,
            LogicalTy::Held { model } => model.any_var(st, p),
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
            LogicalTy::Perm { name, indices } => LogicalTy::Perm {
                name: name.clone(),
                indices: indices.iter().map(|t| t.fill(st, fs)).collect(),
            },
            LogicalTy::Defined { r#type, value } => LogicalTy::Defined {
                r#type: std::sync::Arc::new(r#type.fill(st, fs)),
                value: value.fill(st, fs),
            },
            LogicalTy::Held { model } => LogicalTy::Held {
                model: model.fill(st, fs),
            },
            t => t.clone(),
        }
    }

    /// The holes and current values of the type (`Tm::holes`).
    pub fn holes(&self, st: &Store) -> Vec<(u32, Option<String>)> {
        match self {
            LogicalTy::Ty { r#type } => r#type.holes(st),
            LogicalTy::Snap { s } => TmId(s.0).holes(st),
            LogicalTy::Perm { indices, .. } => indices.iter().flat_map(|t| t.holes(st)).collect(),
            LogicalTy::Held { model } => model.holes(st),
            LogicalTy::Defined { r#type, value } => {
                let mut out = r#type.holes(st);
                out.extend(value.holes(st));
                out
            }
            _ => vec![],
        }
    }
}

impl Len {
    fn subst(&self, types: &[(String, Ty)]) -> Self {
        if let Len::Param { name } = self
            && let Some((_, Ty::ConstLen { len })) = types.iter().find(|(x, _)| x == name)
        {
            return len.clone();
        }
        self.clone()
    }
}

impl Ty {
    /// The type with type parameters replaced and the terms in it substituted.
    /// The type with type parameters replaced, its terms as they are.
    pub fn subst_types(&self, types: &[(String, Ty)]) -> Ty {
        if types.is_empty() {
            return self.clone();
        }
        let one = |t: &Ty| Box::new(t.subst_types(types));
        let all = |ts: &[Ty]| ts.iter().map(|t| t.subst_types(types)).collect::<Vec<_>>();
        match self {
            Ty::Ptr { target } => Ty::Ptr {
                target: one(target),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: one(elem),
                len: len.subst(types),
            },
            Ty::ConstLen { len } => Ty::ConstLen {
                len: len.subst(types),
            },
            Ty::Slice { elem } => Ty::Slice { elem: one(elem) },
            Ty::Tuple { elems } => Ty::Tuple { elems: all(elems) },
            Ty::Named {
                name,
                args,
                indices,
            } => Ty::Named {
                name: name.clone(),
                args: all(args),
                indices: indices.clone(),
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(params),
                ret: one(ret),
            },
            Ty::ExternFn { params, ret } => Ty::ExternFn {
                params: all(params),
                ret: one(ret),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } => Ty::Assoc {
                r#trait: r#trait.clone(),
                name: name.clone(),
                args: all(args),
                indices: indices.clone(),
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
                        let bounds = bounds.iter().map(|(i, args)| (i.clone(), all(args)));
                        (bounds.collect(), *d)
                    })
                    .collect(),
                logicals: logicals.clone(),
                body: one(body),
            },
            _ => self.clone(),
        }
    }

    pub fn subst(&self, st: &mut Store, types: &[(String, Ty)], s: &[(String, Tm)]) -> Ty {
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
                len: len.subst(types),
            },
            Ty::ConstLen { len } => Ty::ConstLen {
                len: len.subst(types),
            },
            Ty::Slice { elem } => Ty::Slice {
                elem: one(st, elem),
            },
            Ty::Tuple { elems } => Ty::Tuple {
                elems: all(st, elems),
            },
            Ty::Named {
                name,
                args,
                indices,
            } => Ty::Named {
                name: name.clone(),
                args: all(st, args),
                indices: terms(st, indices),
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(st, params),
                ret: one(st, ret),
            },
            Ty::ExternFn { params, ret } => Ty::ExternFn {
                params: all(st, params),
                ret: one(st, ret),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } => Ty::Assoc {
                r#trait: r#trait.clone(),
                name: name.clone(),
                args: all(st, args),
                indices: terms(st, indices),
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
                            .map(|(i, args)| (i.clone(), all(st, args)))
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

/// The logical variable for the bound `a: I`.
pub fn dict_name(a: &str, i: &str) -> String {
    format!("{a}::{i}")
}

/// The standard trait as resolved in the Core program. The corresponding
/// source operation is also guarded by the language item.
pub const PARTIBLE: &str = "std::partial::Partible";
pub const SLOT: &str = "std::partial::Slot";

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

/// The identity of a payload in a parameterized permission, as in
/// `Kernel.permissionIdentity`. A snapshot type alone would identify
/// usize with a fixed-width integer on the matching target.
pub fn permission_identity(st: &mut Store, ty: &Ty) -> Option<Tm> {
    fn node(st: &mut Store, name: &str, args: Vec<Tm>) -> Tm {
        let fields = args.into_iter().map(|arg| mk::scalar(st, arg)).collect();
        let shape = positional(st, &format!("permission/{name}"), fields);
        mk::shape_ty(st, shape)
    }
    let children = |st: &mut Store, ts: &[Ty]| {
        ts.iter()
            .map(|t| permission_identity(st, t))
            .collect::<Option<Vec<_>>>()
    };
    Some(match ty {
        Ty::Param { name } => mk::var(st, &format!("{name}::identity")),
        Ty::Int {
            width,
            signed,
            size,
        } => node(st, &format!("int/{width}/{signed}/{size}"), vec![]),
        Ty::Bool => node(st, "bool", vec![]),
        Ty::Char => node(st, "char", vec![]),
        Ty::Float { width } => node(st, &format!("float/{width}"), vec![]),
        Ty::Str => node(st, "str", vec![]),
        Ty::Never => node(st, "never", vec![]),
        Ty::Ptr { target } | Ty::Slice { elem: target } => {
            let target = permission_identity(st, target)?;
            node(
                st,
                if matches!(ty, Ty::Ptr { .. }) {
                    "ptr"
                } else {
                    "slice"
                },
                vec![target],
            )
        }
        Ty::Tuple { elems } => {
            let args = children(st, elems)?;
            node(st, "tuple", args)
        }
        Ty::Named {
            name,
            args,
            indices,
        } if indices.is_empty() => {
            let args = children(st, args)?;
            node(st, &format!("named/{name}"), args)
        }
        Ty::Array { elem, len } => {
            let elem = permission_identity(st, elem)?;
            let n = match len {
                Len::Lit { n } => mk::nat(st, n),
                Len::Param { name } => mk::var(st, name),
            };
            let nat = c(st, "Nat", &[]);
            let same = eq(st, nat, n, n);
            let unit = unit_ty(st);
            let length = mk::pi(st, same, unit);
            node(st, "array", vec![elem, length])
        }
        _ => return None,
    })
}

fn uses_permission_identity(p: &Program) -> bool {
    p.records.iter().any(|r| {
        r.indices
            .iter()
            .any(|(name, _)| name.ends_with("::identity"))
    })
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

const FUEL: u32 = 64;

/// Why a program's logical declarations are not admitted: the definition
/// that is not, when it is one (empty for the inductive types), and why.
pub type Unadmitted = (String, String);

/// The kernel environment of a program's inductive types and definitions,
/// in order; an error names the first declaration not admitted.
fn admit(st: &mut Store, program: &Program) -> Result<CheckedLogicEnv, Unadmitted> {
    admit_after(st, program, 0)
}

/// The admitted environment of a program's own logical declarations, in
/// the program's store.
pub(crate) fn admitted(st: &mut Store, program: &Program) -> Result<CheckedLogicEnv, Unadmitted> {
    admit(st, program)
}

/// Admit all definitions after the checked prefix.
fn admit_after(
    st: &mut Store,
    program: &Program,
    prefix_len: usize,
) -> Result<CheckedLogicEnv, Unadmitted> {
    let mut env =
        CheckedLogicEnv::with_inductives_in(st, &program.inductives, vec![]).map_err(|e| {
            (
                String::new(),
                format!("the logical types are not admitted: {e}"),
            )
        })?;
    env.reserve(program.reserved.iter());
    env.with_store(st, |env| {
        for (index, d) in program.definitions.iter().enumerate() {
            let admitted = if index < prefix_len {
                env.admit_checked(d.clone())
            } else {
                env.admit(d.clone())
            };
            admitted.map_err(|e| (d.name.clone(), format!("`{}` is not admitted: {e}", d.name)))?;
        }
        Ok::<(), Unadmitted>(())
    })?;
    Ok(env)
}

/// A checked library image and its admitted environment. The image is
/// trusted by the toolchain. Reuse requires the same declarations and
/// the same term ids, including in bodies and implementation witnesses.
pub struct LibraryKernel {
    env: CheckedLogicEnv,
    prefix: Program,
    lineage: Vec<proverb_store::terms::Layer>,
}

impl LibraryKernel {
    /// Load an already checked library. Its proofs may have been stripped.
    /// This is the trust boundary for library images, not a program check.
    pub fn admit(st: &mut Store, library: &Program) -> Result<LibraryKernel, Unadmitted> {
        Ok(LibraryKernel {
            env: admit_after(st, library, library.definitions.len())?,
            prefix: library.clone(),
            lineage: st.lineage(),
        })
    }

    pub(super) fn prefix(&self, st: &Store, program: &Program) -> Option<&Program> {
        let same_store = st
            .lineage()
            .iter()
            .map(|l| l.serial)
            .take(self.lineage.len())
            .eq(self.lineage.iter().map(|l| l.serial));
        (same_store && program.extends_library(&self.prefix)).then_some(&self.prefix)
    }

    /// Called only after validating the prefix. Fresh admission puts all
    /// inductives before all definitions. Preserve that order when the
    /// client adds an inductive, and reserve the complete set of names.
    fn extended(&self, st: &mut Store, program: &Program) -> Result<CheckedLogicEnv, Unadmitted> {
        let nd = self.prefix.definitions.len();
        if program.inductives.len() != self.prefix.inductives.len()
            || program.reserved.len() != self.prefix.reserved.len()
        {
            return admit_after(st, program, nd);
        }
        let mut env = self.env.fork();
        let admitted = env.with_store(st, |env| {
            for d in program.definitions.iter().skip(nd) {
                let admitted = env.admit(d.clone());
                admitted
                    .map_err(|e| (d.name.clone(), format!("`{}` is not admitted: {e}", d.name)))?;
            }
            Ok::<(), Unadmitted>(())
        });
        admitted.map(|()| env)
    }
}

/// A program with its admitted kernel environment and the type parameters
/// of the function being checked.
pub struct Kernel<'p> {
    pub program: &'p Program,
    /// Shared by the kernels [`Kernel::scoped`] makes: the program's
    /// definitions are admitted once.
    env: Rc<RefCell<Result<CheckedLogicEnv, Unadmitted>>>,
    /// Which parameters each struct and enum holds inline, found when a
    /// trait value type first asks (`core.any.type`).
    held: Rc<std::cell::OnceCell<super::founded::Held>>,
    /// The context of the last judgement, lowered, which `env` keeps
    /// checked: shared with `env`.
    tele: Rc<RefCell<Telescope>>,
    pub scope: Vec<TyParam>,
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
    lineage: Vec<proverb_store::terms::Layer>,
}

/// What deciding a type's classes needs: the declarations, the type
/// parameters in scope, and a normalizer that replaces associated types
/// where it can.
#[derive(Clone, Copy)]
pub struct Classes<'a> {
    pub structs: &'a LayeredVec<StructDecl>,
    pub enums: &'a LayeredVec<EnumDecl>,
    pub scope: &'a [TyParam],
    pub norm: &'a dyn Fn(&Ty) -> Ty,
}

impl Classes<'_> {
    /// *Plain* (chapter 13): a primitive, a pointer, a function pointer, a
    /// type parameter bounded `Copy`, or a struct, enum, tuple or array of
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

    /// The fields of a struct, or the payloads of an enum, at `args`,
    /// with whether it is declared plain and Copy.
    fn parts(&self, name: &str, args: &[Ty]) -> Option<(Vec<Ty>, bool, bool)> {
        let sigma = |ps: &[TyParam]| {
            ps.iter()
                .map(|q| q.name.clone())
                .zip(args.iter().cloned())
                .collect::<Vec<_>>()
        };
        if let Some(d) = self.structs.iter().find(|d| d.name == name) {
            let s = sigma(&d.type_params);
            let us = d.fields.iter().map(|f| f.1.subst_types(&s)).collect();
            Some((us, d.plain, d.copy))
        } else if let Some(d) = self.enums.iter().find(|d| d.name == name) {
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
        Ty::Tuple { elems } => elems.iter().all(copy),
        Ty::Array { elem, .. } => copy(&elem),
        // a proof or logical value holds nothing; a permission is not Copy
        Ty::Logical {
            ty: LogicalTy::Perm { .. },
        } => false,
        Ty::Logical { .. } => true,
        Ty::Param { name } => c.param_copy(&name),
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
        Ty::Tuple { elems } => elems.iter().all(plain),
        Ty::Array { elem, .. } => plain(&elem),
        Ty::Logical {
            ty: LogicalTy::Perm { .. },
        } => false,
        Ty::Logical { .. } => true,
        Ty::Param { name } => c.param_copy(&name),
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

impl TyParam {
    pub(super) fn argument(&self, suffix: &str) -> Ty {
        let name = format!("{}{suffix}", self.name);
        if self.length_param {
            Ty::ConstLen {
                len: Len::Param { name },
            }
        } else {
            Ty::Param { name }
        }
    }
}

/// `t` is the pattern `p` with each of `vars` replaced, extending `s`
/// (`Kernel.matchTy`, first-order matching).
pub fn match_ty(vars: &[&str], s: &mut Vec<(String, Ty)>, p: &Ty, t: &Ty) -> Option<()> {
    match (p, t) {
        (Ty::Param { .. }, Ty::ConstLen { .. }) => None,
        (
            Ty::ConstLen {
                len: Len::Param { name: a },
            },
            Ty::ConstLen { .. },
        )
        | (Ty::Param { name: a }, _)
            if vars.contains(&a.as_str()) =>
        {
            match lookup(&*s, a.as_str()) {
                Some(u) => (u == t).then_some(()),
                None => {
                    s.push((a.clone(), t.clone()));
                    Some(())
                }
            }
        }
        (Ty::Ptr { target: p }, Ty::Ptr { target: t }) => match_ty(vars, s, p, t),
        (Ty::Slice { elem: p }, Ty::Slice { elem: t }) => match_ty(vars, s, p, t),
        (Ty::Array { elem: p, len: n }, Ty::Array { elem: t, len: m }) => {
            match_ty(
                vars,
                s,
                &Ty::ConstLen { len: n.clone() },
                &Ty::ConstLen { len: m.clone() },
            )?;
            match_ty(vars, s, p, t)
        }
        (Ty::Tuple { elems: ps }, Ty::Tuple { elems: ts }) => match_tys(vars, s, ps, ts),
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

pub fn match_tys(vars: &[&str], s: &mut Vec<(String, Ty)>, ps: &[Ty], ts: &[Ty]) -> Option<()> {
    if ps.len() != ts.len() {
        return None;
    }
    for (p, t) in ps.iter().zip(ts) {
        match_ty(vars, s, p, t)?;
    }
    Some(())
}

/// The type parameters a type mentions (`Kernel.tyParamsOf`).
pub fn ty_params_of(t: &Ty, out: &mut Vec<String>) {
    match t {
        Ty::Param { name }
        | Ty::ConstLen {
            len: Len::Param { name },
        } => out.push(name.clone()),
        Ty::Array {
            elem,
            len: Len::Param { name },
        } => {
            out.push(name.clone());
            ty_params_of(elem, out);
        }
        Ty::Ptr { target: t } | Ty::Slice { elem: t } | Ty::Array { elem: t, .. } => {
            ty_params_of(t, out)
        }
        Ty::Tuple { elems: ts } | Ty::Named { args: ts, .. } | Ty::Assoc { args: ts, .. } => {
            ts.iter().for_each(|t| ty_params_of(t, out))
        }
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
            ty_params_of(ret, out);
            params.iter().for_each(|t| ty_params_of(t, out))
        }
        _ => {}
    }
}

/// A most general substitution of `vars` making two types equal
/// (`Kernel.unifyTy`, first-order unification with the occurs check).
pub fn unify_ty(vars: &[String], s: &mut Vec<(String, Ty)>, a: &Ty, b: &Ty) -> Option<()> {
    let is_var = |x: &str| vars.iter().any(|v| v == x);
    let walk = |t: &Ty, s: &Vec<(String, Ty)>| match t {
        Ty::Param { name }
        | Ty::ConstLen {
            len: Len::Param { name },
        } if is_var(name) => lookup(s, name.as_str())
            .cloned()
            .unwrap_or_else(|| t.clone()),
        _ => t.clone(),
    };
    let (a, b) = (walk(a, s), walk(b, s));
    match (&a, &b) {
        (Ty::ConstLen { .. }, Ty::ConstLen { .. }) if a == b => Some(()),
        (Ty::ConstLen { .. }, Ty::ConstLen { .. }) => {
            for (v, t) in [(&a, &b), (&b, &a)] {
                if let Ty::ConstLen {
                    len: Len::Param { name },
                } = v
                    && is_var(name)
                    && lookup(&*s, name.as_str()).is_none()
                {
                    let one = [(name.clone(), t.clone())];
                    for e in s.iter_mut() {
                        e.1 = e.1.subst_types(&one);
                    }
                    s.extend(one);
                    return Some(());
                }
            }
            None
        }
        (Ty::ConstLen { .. }, _) | (_, Ty::ConstLen { .. }) => None,
        (Ty::Param { name: x }, t) | (t, Ty::Param { name: x })
            if is_var(x) && lookup(&*s, x.as_str()).is_none() =>
        {
            if *t == (Ty::Param { name: x.clone() }) {
                return Some(());
            }
            let t = t.subst_types(s);
            let mut ps = vec![];
            ty_params_of(&t, &mut ps);
            if ps.contains(x) {
                return None;
            }
            let one = [(x.clone(), t.clone())];
            for e in s.iter_mut() {
                e.1 = e.1.subst_types(&one);
            }
            s.push((x.clone(), t));
            Some(())
        }
        (Ty::Ptr { target: p }, Ty::Ptr { target: t }) => unify_ty(vars, s, p, t),
        (Ty::Slice { elem: p }, Ty::Slice { elem: t }) => unify_ty(vars, s, p, t),
        (Ty::Array { elem: p, len: n }, Ty::Array { elem: t, len: m }) => {
            unify_ty(
                vars,
                s,
                &Ty::ConstLen { len: n.clone() },
                &Ty::ConstLen { len: m.clone() },
            )?;
            unify_ty(vars, s, p, t)
        }
        (Ty::Tuple { elems: ps }, Ty::Tuple { elems: ts }) => unify_tys(vars, s, ps, ts),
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

pub fn unify_tys(vars: &[String], s: &mut Vec<(String, Ty)>, ps: &[Ty], ts: &[Ty]) -> Option<()> {
    if ps.len() != ts.len() {
        return None;
    }
    for (p, t) in ps.iter().zip(ts) {
        unify_ty(vars, s, p, t)?;
    }
    Some(())
}

/// Two implementations of one trait could apply to one type: their heads,
/// with the parameters of each renamed apart, unify (`Kernel.Impl.overlaps`).
pub fn impls_overlap(i: &super::Impl, j: &super::Impl) -> bool {
    if i.r#trait != j.r#trait {
        return false;
    }
    let ren: Vec<(String, Ty)> = j
        .type_params
        .iter()
        .map(|q| (q.name.clone(), q.argument("'")))
        .collect();
    let vars: Vec<String> = i
        .type_params
        .iter()
        .map(|q| q.name.clone())
        .chain(j.type_params.iter().map(|q| format!("{}'", q.name)))
        .collect();
    let head = |m: &super::Impl| -> Vec<Ty> {
        std::iter::once(m.ty.clone())
            .chain(m.args.iter().cloned())
            .collect()
    };
    let jh: Vec<Ty> = head(j).iter().map(|t| t.subst_types(&ren)).collect();
    unify_tys(&vars, &mut vec![], &head(i), &jh).is_some()
}

/// Types for type parameters.
pub type TySubst = Vec<(String, Ty)>;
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
        (Ty::Tuple { elems: ps }, Ty::Tuple { elems: ts }) => {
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
    pub program: &'p Program,
    pub scope: &'s [TyParam],
}

impl<'p> Impls<'p, '_> {
    /// `T` implements `I<args..>`, its indices not asked about
    /// ([`Impls::implements_at`]).
    pub fn implements(&self, st: &mut Store, t: &Ty, i: &str, args: &[Ty]) -> bool {
        self.implements_at(st, t, i, args, None)
    }

    /// `T` implements `I<args..; idx..>` (`Kernel.implementsTy`): a type
    /// parameter by a declared bound or one it brings, at the same indices,
    /// any other type by an implementation whose head matches and whose
    /// bounds and index constraints hold. Without `idx` the indices are not
    /// asked about.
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
            self.program
                .traits
                .iter()
                .find(|tr| tr.name == i)
                .is_none_or(|tr| tr.indices.len() == js.len())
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
                _ => {
                    let ts: Vec<Ty> = std::iter::once(t.clone())
                        .chain(args.iter().cloned())
                        .collect();
                    self.program
                        .impls
                        .iter()
                        .any(|m| m.r#trait == i && self.impl_match_at(st, m, &ts, idx).is_some())
                }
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
                r#trait: b.r#trait.clone(),
                name: n.clone(),
                args: std::iter::once(t.clone())
                    .chain(b.args.iter().cloned())
                    .collect(),
                indices: vec![],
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
            if let Some(tr) = self.program.traits.iter().find(|tr| tr.name == c.r#trait) {
                let mut sigma = vec![("Self".to_string(), t.clone())];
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

    /// [`Impls::closure_at`] by types alone, for erasure: indices are
    /// erased, so each bound's are left out.
    pub fn closure_types(&self, t: &Ty, b: &Bound) -> Vec<Bound> {
        let erased = |b: &Bound| Bound {
            r#trait: b.r#trait.clone(),
            args: b.args.clone(),
            indices: vec![],
            bindings: b.bindings.clone(),
        };
        let mut seen: Vec<Bound> = vec![];
        let mut todo = std::collections::VecDeque::from([erased(b)]);
        while let Some(c) = todo.pop_front() {
            if seen.contains(&c) {
                continue;
            }
            if let Some(tr) = self.program.traits.iter().find(|tr| tr.name == c.r#trait) {
                let mut sigma = vec![("Self".to_string(), t.clone())];
                sigma.extend(tr.params.iter().cloned().zip(c.args.iter().cloned()));
                todo.extend(tr.supers.iter().map(|s| erased(&s.subst(&sigma))));
            }
            seen.push(c);
        }
        seen
    }

    /// [`Impls::implements`] by types alone, for erasure: implementations
    /// are selected by types (`core.check.trait`), and indices are erased.
    pub fn implements_types(&self, t: &Ty, i: &str, args: &[Ty]) -> bool {
        match t {
            Ty::Param { name } => self.scope.iter().any(|q| {
                &q.name == name
                    && q.bounds.iter().any(|b| {
                        self.closure_types(t, b)
                            .iter()
                            .any(|c| c.r#trait == i && c.args == args)
                    })
            }),
            _ => {
                let ts: Vec<Ty> = std::iter::once(t.clone())
                    .chain(args.iter().cloned())
                    .collect();
                self.program
                    .impls
                    .iter()
                    .any(|m| m.r#trait == i && self.impl_match_types(m, &ts).is_some())
            }
        }
    }

    /// [`Impls::impl_match_at`] by types alone, with no index asked about.
    pub fn impl_match_types(&self, m: &super::Impl, ts: &[Ty]) -> Option<TySubst> {
        let vars: Vec<&str> = m.type_params.iter().map(|q| q.name.as_str()).collect();
        let mut s = vec![];
        let head: Vec<Ty> = std::iter::once(m.ty.clone())
            .chain(m.args.iter().cloned())
            .collect();
        match_tys(&vars, &mut s, &head, ts)?;
        let hold = m.type_params.iter().all(|q| {
            q.bounds.iter().all(|b| match lookup(&s, q.name.as_str()) {
                Some(u) => {
                    let b = b.subst(&s);
                    self.implements_types(u, &b.r#trait, &b.args)
                }
                None => false,
            })
        });
        hold.then_some(s)
    }

    /// [`Impls::impl_at`] by types alone: the unique implementation whose
    /// head matches, with the types its parameters take.
    pub fn impl_at_types(
        &self,
        recv: &Ty,
        i: &str,
        args: &[Ty],
    ) -> Option<(&'p super::Impl, TySubst)> {
        let ts: Vec<Ty> = std::iter::once(recv.clone())
            .chain(args.iter().cloned())
            .collect();
        let mut found = self
            .program
            .impls
            .iter()
            .filter(|m| m.r#trait == i)
            .filter_map(|m| self.impl_match_types(m, &ts).map(|s| (m, s)));
        match (found.next(), found.next()) {
            (Some(one), None) => Some(one),
            _ => None,
        }
    }

    /// The traits a bound on `i` brings, by name
    /// (`Kernel.Program.boundClosure`).
    pub fn bound_closure(&self, st: &mut Store, i: &str) -> Vec<String> {
        let me = Ty::Param {
            name: "Self".to_string(),
        };
        self.closure_at(st, &me, &Bound::new(i))
            .into_iter()
            .map(|b| b.r#trait)
            .collect()
    }

    /// The bounds the type parameter `q` brings at the type arguments
    /// `types`, `t` its own: its declared bounds and their supertraits, with
    /// the arguments instantiated, once per trait (`Kernel.broughtAt`).
    pub fn brought_at(
        &self,
        st: &mut Store,
        q: &TyParam,
        types: &[(String, Ty)],
        t: &Ty,
    ) -> Vec<Bound> {
        let mut out: Vec<Bound> = vec![];
        for b in &q.bounds {
            for c in self.closure_at(st, t, &b.subst(types)) {
                if !out.iter().any(|o| o.r#trait == c.r#trait) {
                    out.push(c);
                }
            }
        }
        out
    }

    /// The types an implementation's parameters take for the receiver and
    /// arguments `ts`, when its head matches them and its bounds hold there
    /// ([`Impls::impl_match_at`], its indices not asked about).
    pub fn impl_match(
        &self,
        st: &mut Store,
        m: &super::Impl,
        ts: &[Ty],
    ) -> Option<Vec<(String, Ty)>> {
        self.impl_match_at(st, m, ts, None).map(|(s, _)| s)
    }

    /// The types an implementation's parameters take for the receiver and
    /// arguments `ts`, and the terms its indices take, when its head matches
    /// them and its bounds and index constraints hold there
    /// (`Kernel.implMatch`, [`impl_indices`]).
    pub fn impl_match_at(
        &self,
        st: &mut Store,
        m: &super::Impl,
        ts: &[Ty],
        idx: Option<&[Tm]>,
    ) -> Option<(TySubst, TmSubst)> {
        let vars: Vec<&str> = m.type_params.iter().map(|q| q.name.as_str()).collect();
        let mut s = vec![];
        let head: Vec<Ty> = std::iter::once(m.ty.clone())
            .chain(m.args.iter().cloned())
            .collect();
        match_tys(&vars, &mut s, &head, ts)?;
        let iota = impl_indices(st, m, ts, idx)?;
        self.impl_bounds_hold(st, m, &s, &iota, idx.is_some())
            .then_some((s, iota))
    }

    /// The bounds of an implementation's parameters hold at the types `s`
    /// and index terms `iota` they take, at the bounds' indices when
    /// `indexed`.
    fn impl_bounds_hold(
        &self,
        st: &mut Store,
        m: &super::Impl,
        s: &[(String, Ty)],
        iota: &[(String, Tm)],
        indexed: bool,
    ) -> bool {
        m.type_params.iter().all(|q| {
            q.bounds.iter().all(|b| match lookup(s, q.name.as_str()) {
                Some(u) => {
                    let b = b.subst_all(st, s, iota);
                    self.meets_at(st, u, &b, indexed)
                }
                None => false,
            })
        })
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
            Ty::Tuple { elems } => Ty::Tuple {
                elems: all(st, elems),
            },
            Ty::Named {
                name,
                args,
                indices,
            } => Ty::Named {
                name: name.clone(),
                args: all(st, args),
                indices: indices.clone(),
            },
            Ty::FnPtr { modes, params, ret } => Ty::FnPtr {
                modes: modes.clone(),
                params: all(st, params),
                ret: Box::new(self.norm_in(st, ret, seen)),
            },
            Ty::ExternFn { params, ret } => Ty::ExternFn {
                params: all(st, params),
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
            } => {
                let ts = all(st, args);
                let kept = || Ty::Assoc {
                    r#trait: r#trait.clone(),
                    name: name.clone(),
                    args: ts.clone(),
                    indices: indices.clone(),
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
                    Some((recv, rest)) => {
                        match self
                            .impl_at_indices(st, recv, r#trait, rest, None)
                            .and_then(|(m, s, iota)| {
                                lookup(&m.assoc_tys, name.as_str()).map(|u| (u, s, iota))
                            })
                            .map(|(u, s, iota)| u.subst(st, &s, &iota))
                        {
                            Some(u) => self.norm_in(st, &u, seen),
                            None => kept(),
                        }
                    }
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

    /// The implementation of `I<args>` for a concrete receiver: the unique
    /// one (`core.check.trait`), with the types its parameters take
    /// ([`Impls::impl_at_indices`], its indices not asked about).
    pub fn impl_at(
        &self,
        st: &mut Store,
        recv: &Ty,
        i: &str,
        args: &[Ty],
    ) -> Option<(&'p super::Impl, Vec<(String, Ty)>)> {
        self.impl_at_indices(st, recv, i, args, None)
            .map(|(m, s, _)| (m, s))
    }

    /// The implementation of `I<args; idx>` for a concrete receiver: the
    /// unique one whose head matches by types (`core.check.trait`), with the
    /// types its parameters take and the terms its indices take; with
    /// `idx`, its index constraints hold (`Kernel.implAt`).
    pub fn impl_at_indices(
        &self,
        st: &mut Store,
        recv: &Ty,
        i: &str,
        args: &[Ty],
        idx: Option<&[Tm]>,
    ) -> Option<(&'p super::Impl, TySubst, TmSubst)> {
        let ts: Vec<Ty> = std::iter::once(recv.clone())
            .chain(args.iter().cloned())
            .collect();
        let mut found = self
            .program
            .impls
            .iter()
            .filter(|m| m.r#trait == i)
            .filter_map(|m| {
                self.impl_match_at(st, m, &ts, None)
                    .map(|(s, iota)| (m, s, iota))
            });
        let (m, s, iota) = match (found.next(), found.next()) {
            (Some(one), None) => one,
            _ => return None,
        };
        if idx.is_none() {
            return Some((m, s, iota));
        }
        // the index step, on the selected implementation alone
        let iota = impl_indices(st, m, &ts, idx)?;
        self.impl_bounds_hold(st, m, &s, &iota, true)
            .then_some((m, s, iota))
    }
}

impl<'p> Kernel<'p> {
    /// The program's kernel, its definitions admitted in `st`, the store
    /// its terms are in.
    pub fn new(st: &mut Store, program: &'p Program) -> Kernel<'p> {
        Self::from_admission(program, admit(st, program))
    }

    /// Elaboration's search environment. Only the exact logical
    /// declarations of its base can be taken as already checked.
    pub fn new_after(st: &mut Store, program: &'p Program, base: &Program) -> Kernel<'p> {
        let prefix_len = if program.definitions.starts_with(&base.definitions)
            && program.inductives.starts_with(&base.inductives)
            && program.reserved.starts_with(&base.reserved)
        {
            base.definitions.len()
        } else {
            0
        };
        Self::from_admission(program, admit_after(st, program, prefix_len))
    }

    /// The caller verified the library prefix before deriving any types.
    pub(super) fn new_over(
        st: &mut Store,
        program: &'p Program,
        library: Option<&LibraryKernel>,
    ) -> Kernel<'p> {
        let env = match library {
            Some(l) => l.extended(st, program),
            None => admit(st, program),
        };
        Self::from_admission(program, env)
    }

    fn from_admission(
        program: &'p Program,
        env: Result<CheckedLogicEnv, Unadmitted>,
    ) -> Kernel<'p> {
        Kernel {
            program,
            env: Rc::new(RefCell::new(env)),
            held: Rc::default(),
            tele: Rc::default(),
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
            length_param: false,
            name: v.to_string(),
            bounds,
            maybe_linear: false,
            copy: false,
        }])
        .scope_context(st)
    }

    /// This kernel under the type parameters `scope`: the same admitted
    /// environment, not admitted again.
    pub fn scoped(&self, scope: Vec<TyParam>) -> Kernel<'p> {
        Kernel {
            program: self.program,
            env: Rc::clone(&self.env),
            held: Rc::clone(&self.held),
            tele: Rc::clone(&self.tele),
            scope,
        }
    }

    /// Admit one more definition after the program's own: elaboration
    /// admits a logic fn's definition once its proofs are found, for the
    /// search of those after it. One not admitted leaves the environment
    /// as it was. The checker's admission of the program stays independent
    /// of this one.
    pub fn admit_definition(&self, st: &mut Store, d: Definition) -> Result<(), String> {
        let name = d.name.clone();
        self.with_env(st, |e| {
            e.admit(d)
                .map_err(|e| format!("`{name}` is not admitted: {e}"))
        })
    }

    /// Why the program's logical declarations are not admitted, and the
    /// declaration that is not (`core.syntax.decls`).
    pub fn admission_error(&self) -> Option<Unadmitted> {
        self.env.borrow().as_ref().err().cloned()
    }

    /// The implementation-resolution view of this kernel, which needs no
    /// logic environment ([`Impls`]).
    pub fn impls(&self) -> Impls<'p, '_> {
        Impls {
            program: self.program,
            scope: &self.scope,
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
    pub fn bound_closure(&self, st: &mut Store, i: &str) -> Vec<String> {
        self.impls().bound_closure(st, i)
    }

    /// [`Impls::impl_match`].
    pub fn impl_match(
        &self,
        st: &mut Store,
        m: &super::Impl,
        ts: &[Ty],
    ) -> Option<Vec<(String, Ty)>> {
        self.impls().impl_match(st, m, ts)
    }

    /// [`Impls::impl_at`].
    pub fn impl_at(
        &self,
        st: &mut Store,
        recv: &Ty,
        i: &str,
        args: &[Ty],
    ) -> Option<(&'p super::Impl, Vec<(String, Ty)>)> {
        self.impls().impl_at(st, recv, i, args)
    }

    pub fn impl_of(
        &self,
        st: &mut Store,
        recv: &Ty,
        i: &str,
        args: &[Ty],
    ) -> Option<&'p super::Impl> {
        self.impl_at(st, recv, i, args).map(|m| m.0)
    }

    /// [`Impls::norm_ty`].
    pub fn norm_ty(&self, st: &mut Store, t: &Ty) -> Ty {
        self.impls().norm_ty(st, t)
    }

    /// A signature with type parameters replaced by types, their logical
    /// variables by terms, and the variables `indices` names by its terms
    /// (`Kernel.substSig`).
    /// `sig` at a call's type arguments `types`, with each entry over a
    /// type not yet known settled where that type now is
    /// (`core.entry.held`); the call's substitution replaces the rest.
    pub fn settle_sig(&self, st: &mut Store, sig: &super::FnSig, types: &[Ty]) -> super::FnSig {
        if sig.held.is_empty() {
            return sig.clone();
        }
        let types: Vec<(String, Ty)> = sig
            .type_params
            .iter()
            .map(|p| p.name.clone())
            .zip(types.iter().cloned())
            .collect();
        let s = self.type_terms(
            st,
            &|st, t| self.image(st, t),
            &types,
            &sig.type_params,
            true,
        );
        let mut out = sig.clone();
        out.held = vec![];
        out.needs = sig
            .needs
            .iter()
            .map(|n| match lookup(&sig.held, n.name.as_str()) {
                Some(t) => {
                    let u = t.subst(st, &types, &s);
                    let u = self.norm_ty(st, &u);
                    let (n, still) = held_entry(u, n.clone());
                    out.held.extend(still.map(|t| (n.name.clone(), t)));
                    n
                }
                None => n.clone(),
            })
            .collect();
        out
    }

    pub fn subst_sig(
        &self,
        st: &mut Store,
        types: &[(String, Ty)],
        params: &[TyParam],
        sig: &super::FnSig,
        indices: &[(String, Tm)],
    ) -> super::FnSig {
        let mut s = self.type_terms(st, &|st, t| self.image(st, t), types, params, true);
        s.extend(indices.iter().cloned());
        let ty = |st: &mut Store, t: &Ty| {
            let u = t.subst(st, types, &s);
            self.norm_ty(st, &u)
        };
        let mut out = sig.clone();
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
        out.held = vec![];
        out.needs = sig
            .needs
            .iter()
            .map(|n| {
                let n = super::NeedsParam {
                    ty: n.ty.subst(st, &s),
                    after: n.after.as_ref().map(|a| a.subst(st, &s)),
                    ..n.clone()
                };
                match lookup(&sig.held, n.name.as_str()) {
                    Some(t) => {
                        let t = ty(st, t);
                        let (n, still) = held_entry(t, n);
                        out.held.extend(still.map(|t| (n.name.clone(), t)));
                        n
                    }
                    None => n,
                }
            })
            .collect();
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
        out
    }

    /// The signature of `I::m` for a full trait application, receiver
    /// first, at the trait's indices `idx`: the member's declaration with
    /// `Self`, the trait's parameters and its indices replaced. The receiver
    /// implements `I` at those indices: a type parameter by its bound, a
    /// concrete type by its unique implementation, whose index constraints
    /// hold and which names a function for `m` (`Kernel.memberSig`,
    /// `core.check.trait`).
    pub fn member_sig(
        &self,
        st: &mut Store,
        i: &str,
        ts: &[Ty],
        m: &str,
        idx: &[Tm],
    ) -> Option<super::FnSig> {
        let t = self.program.traits.iter().find(|t| t.name == i)?;
        let ts: Vec<Ty> = ts.iter().map(|t| self.norm_ty(st, t)).collect();
        let (recv, args) = ts.split_first()?;
        if args.len() != t.params.len() || idx.len() != t.indices.len() {
            return None;
        }
        let sig = lookup(&t.members, m)?;
        match recv {
            Ty::Param { .. } => {
                if !self.impls().implements_at(st, recv, i, args, Some(idx)) {
                    return None;
                }
            }
            _ => {
                let (imp, _, _) = self.impls().impl_at_indices(st, recv, i, args, Some(idx))?;
                if lookup(&imp.members, m).is_none() && lookup(&t.defaults, m).is_none() {
                    return None;
                }
            }
        }
        let mut types = vec![("Self".to_string(), recv.clone())];
        types.extend(t.params.iter().cloned().zip(args.iter().cloned()));
        let lead = lead(st, t);
        Some(self.subst_sig(st, &types, &lead, sig, &index_names(&t.indices, idx)))
    }

    /// The dictionary of `T` for `I<args..>`: a bound's variable, or the
    /// witness of the implementation that applies, with its parameters'
    /// logical variables replaced as [`Self::type_terms`] gives them
    /// (`Kernel.witnessOf`, `core.check.trait`).
    fn witness_of(
        &self,
        st: &mut Store,
        image: &dyn Fn(&mut Store, &Ty) -> Tm,
        models: bool,
        t: &Ty,
        i: &str,
        args: &[Ty],
    ) -> Option<Tm> {
        match t {
            Ty::Param { name } => self
                .implements(st, t, i, args)
                .then(|| mk::var(st, &dict_name(name, i))),
            _ => {
                let (m, sigma) = self.impl_at(st, t, i, args)?;
                if m.type_params.is_empty() {
                    return Some(m.witness);
                }
                let terms = self.type_terms(st, image, &sigma, &m.type_params, models);
                Some(m.witness.subst(st, &terms))
            }
        }
    }

    /// Mirror Kernel.fullPredicate. Abstract callers pass their own
    /// predicate through. At a concrete call, use the same tags as the
    /// structural loan. Its payload equation is intentionally discarded.
    fn full_predicate(&self, st: &mut Store, t: &Ty) -> Option<Tm> {
        let Ty::Assoc {
            r#trait,
            name,
            args,
            indices,
        } = t
        else {
            return None;
        };
        let [whole] = args.as_slice() else {
            return None;
        };
        if r#trait != PARTIBLE || name != "Partial" || !indices.is_empty() {
            return None;
        }
        let partial = self.norm_ty(st, t);
        if let Ty::Param { name: a } = whole
            && partial == *t
        {
            let p = assoc_name(a, PARTIBLE, name);
            return Some(mk::var(st, &format!("{p}::full")));
        }
        let arg = mk::bound(st, 0);
        let unused = c(st, "Unit.unit", &[]);
        let (tags, _) = self.view_fields(st, &partial, whole, arg, unused, 64)?;
        let domain = self.image(st, &partial);
        Some(mk::lam(st, domain, tags))
    }

    /// Type arguments as terms for the logical variables of the type
    /// parameters `params`: each one's snapshot type, by `image`, and its
    /// dictionary and associated types for each bound it brings
    /// (`Kernel.typeTerms`).
    /// Type arguments as terms for the logical variables of the type
    /// parameters `params` (`Kernel.typeTermsWith`): snapshot types, and with
    /// `models` model types and model functions (`Kernel.typeModelTerms`),
    /// for each parameter and each associated type of a bound it brings;
    /// and the bounds' dictionaries. Without `models` they are what a
    /// declaration's field and payload types need for their shapes
    /// (`Kernel.typeTerms`).
    fn type_terms(
        &self,
        st: &mut Store,
        image: &dyn Fn(&mut Store, &Ty) -> Tm,
        types: &[(String, Ty)],
        params: &[TyParam],
        models: bool,
    ) -> Vec<(String, Tm)> {
        let vars = |st: &mut Store, out: &mut Vec<(String, Tm)>, v: String, t: &Ty| {
            out.push((v.clone(), image(st, t)));
            if uses_permission_identity(self.program) {
                let id = permission_identity(st, t)
                    .unwrap_or_else(|| mk::unrepresented(st, "a permission type argument"));
                out.push((format!("{v}::identity"), id));
            }
            if models {
                out.push((model_name(&v), self.model_image(st, t)));
                out.push((model_fn_name(&v), self.model_fn(st, t)));
                if let Some(predicate) = self.full_predicate(st, t) {
                    out.push((format!("{v}::full"), predicate));
                }
            }
        };
        let mut out = vec![];
        for (a, t) in types {
            if let Ty::ConstLen { len } = t {
                out.push((a.clone(), self.len_of(st, len)));
                let fit = match len {
                    Len::Lit { n } => embed(st, &numeral_le((*n).into(), self.usize_max())),
                    Len::Param { name } => mk::var(st, &format!("{name}::fits")),
                };
                out.push((format!("{a}::fits"), fit));
                continue;
            }
            vars(st, &mut out, a.clone(), t);
            let Some(q) = params.iter().find(|q| &q.name == a) else {
                continue;
            };
            for b in self.impls().brought_at(st, q, types, t) {
                let tr = self.program.traits.iter().find(|tr| tr.name == b.r#trait);
                let (Some(tr), Some(w)) = (
                    tr,
                    self.witness_of(st, image, models, t, &b.r#trait, &b.args),
                ) else {
                    continue;
                };
                out.push((dict_name(a, &tr.name), w));
                for n in &tr.assocs {
                    let assoc = Ty::Assoc {
                        r#trait: tr.name.clone(),
                        name: n.clone(),
                        args: std::iter::once(t.clone())
                            .chain(b.args.iter().cloned())
                            .collect(),
                        indices: vec![],
                    };
                    vars(st, &mut out, assoc_name(a, &tr.name, n), &assoc);
                }
            }
        }
        out
    }

    fn fields_at(
        &self,
        st: &mut Store,
        image: &dyn Fn(&mut Store, &Ty) -> Tm,
        model: &dyn Fn(&mut Store, &Ty) -> Tm,
        d: &StructDecl,
        types: &[Ty],
        indices: &[Tm],
    ) -> Option<Vec<(String, Ty)>> {
        let sigma: Vec<(String, Ty)> = d
            .type_params
            .iter()
            .map(|q| q.name.clone())
            .zip(types.iter().cloned())
            .collect();
        let fits = types.len() == d.type_params.len()
            && d.type_params.iter().zip(types).all(|(q, t)| {
                q.bounds.iter().all(|b| {
                    let b = b.subst(&sigma);
                    self.implements(st, t, &b.r#trait, &b.args)
                })
            });
        if !fits {
            return None;
        }
        let types = sigma;
        let mut s = self.type_terms(st, image, &types, &d.type_params, false);
        // a logical field of type `ModelOf<a>` names `a::model`, the type
        // argument's model type (`types.logical.model`)
        for (a, t) in &types {
            let m = model(st, t);
            s.push((model_name(a), m));
        }
        s.extend(d.indices.iter().cloned().zip(indices.iter().cloned()));
        Some(
            d.fields
                .iter()
                .map(|(f, t)| (f.clone(), t.subst(st, &types, &s)))
                .collect(),
        )
    }

    /// The variants of an enum at type arguments (`EnumDecl.variantsAt`).
    fn variants_at(
        &self,
        st: &mut Store,
        image: &dyn Fn(&mut Store, &Ty) -> Tm,
        d: &super::EnumDecl,
        types: &[Ty],
    ) -> Option<Vec<(String, Vec<Ty>)>> {
        let sigma: Vec<(String, Ty)> = d
            .type_params
            .iter()
            .map(|q| q.name.clone())
            .zip(types.iter().cloned())
            .collect();
        let fits = types.len() == d.type_params.len()
            && d.type_params.iter().zip(types).all(|(q, t)| {
                q.bounds.iter().all(|b| {
                    let b = b.subst(&sigma);
                    self.implements(st, t, &b.r#trait, &b.args)
                })
            });
        if !fits {
            return None;
        }
        let types = sigma;
        let s = self.type_terms(st, image, &types, &d.type_params, false);
        Some(
            d.variants
                .iter()
                .map(|(v, us)| {
                    let us = us.iter().map(|u| u.subst(st, &types, &s)).collect();
                    (v.clone(), us)
                })
                .collect(),
        )
    }

    fn shape_of_ty_fuel(&self, st: &mut Store, fuel: u32, t: &Ty) -> Option<Shape> {
        let scalar = |st: &mut Store, t: Tm| Some(mk::scalar(st, t));
        match t {
            Ty::Bool => {
                let b = bool_ty(st);
                scalar(st, b)
            }
            Ty::Char => {
                let n = c(st, "Nat", &[]);
                scalar(st, n)
            }
            Ty::Tuple { elems } if elems.is_empty() => {
                let u = unit_ty(st);
                scalar(st, u)
            }
            Ty::Int { width, signed, .. } => {
                let i = int_ty(st, *width, *signed);
                scalar(st, i)
            }
            Ty::Float { width } if matches!(width, 32 | 64) => {
                let ty = super::tree::id(st, &super::tree::float_ty(*width));
                scalar(st, ty)
            }
            Ty::Logical {
                ty: LogicalTy::Ty { r#type },
            } => scalar(st, *r#type),
            // An owned permission field has exactly the description
            // seen when borrowing or taking the permission in L.
            Ty::Logical {
                ty: a @ LogicalTy::Perm { .. },
            } => match self.perm_snap(st, a) {
                LogicalTy::Snap { s } => Some(s),
                _ => None,
            },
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
            Ty::Tuple { elems } if fuel > 0 => {
                let shapes = elems
                    .iter()
                    .map(|u| self.shape_of_ty_fuel(st, fuel - 1, u))
                    .collect::<Option<Vec<_>>>()?;
                Some(positional(st, "()", shapes))
            }
            Ty::Named {
                name,
                args,
                indices,
            } if fuel > 0 => {
                let image = |st: &mut Store, t: &Ty| {
                    let s = self.shape_of_ty_fuel(st, fuel - 1, t);
                    Shape::as_type(st, s)
                };
                if let Some(e) = self.program.enums.iter().find(|d| &d.name == name) {
                    let vs = self.variants_at(st, &image, e, args)?;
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
                let d = self.program.structs.iter().find(|d| &d.name == name)?;
                let model = |st: &mut Store, t: &Ty| match self.model_of_ty_fuel(st, fuel - 1, t) {
                    Some(m) => m,
                    None => image(st, t),
                };
                let fields = self.fields_at(st, &image, &model, d, args, indices)?;
                let mut shapes = Vec::with_capacity(fields.len());
                for (f, t) in &fields {
                    let mut shape = self.shape_of_ty_fuel(st, fuel - 1, t)?;
                    if let Ty::Logical { ty } = t {
                        let data = || {
                            shapes
                                .iter()
                                .filter(|(_, s)| {
                                    !matches!(
                                        st.shape_view(*s),
                                        ShapeView::Proof { .. } | ShapeView::Family { .. }
                                    )
                                })
                                .map(|(name, s): &(String, Shape)| {
                                    (name.clone(), super::tree::shape_tree(st, *s))
                                })
                                .collect::<Vec<_>>()
                        };
                        match ty {
                            LogicalTy::Perm { .. }
                                if shape.any_var(st, &|x| fields.iter().any(|(f, _)| x == f)) =>
                            {
                                let data = data();
                                if shape.any_var(st, &|x| {
                                    fields.iter().any(|(f, _)| x == f)
                                        && !data.iter().any(|(f, _)| x == f)
                                }) {
                                    return None;
                                }
                                let family = super::tree::family_shape(
                                    &data,
                                    super::tree::shape_tree(st, shape),
                                );
                                shape = super::tree::shape_id(st, &family);
                            }
                            LogicalTy::Ty { r#type } => {
                                if let Some(p) = super::tree::proof_shape(
                                    &data(),
                                    &super::tree::tree(st, *r#type),
                                ) {
                                    shape = super::tree::shape_id(st, &p);
                                }
                            }
                            _ => {}
                        }
                    }
                    shapes.push((f.clone(), shape));
                }
                Some(mk::record_shape(st, name, &shapes))
            }
            Ty::Assoc { .. } if fuel > 0 => match self.norm_ty(st, t) {
                Ty::Assoc {
                    r#trait,
                    name,
                    args,
                    ..
                } => match args.first() {
                    Some(recv @ Ty::Param { name: a })
                        if self.implements(st, recv, &r#trait, &args[1..]) =>
                    {
                        let v = mk::var(st, &assoc_name(a, &r#trait, &name));
                        scalar(st, v)
                    }
                    _ => None,
                },
                u => self.shape_of_ty_fuel(st, fuel - 1, &u),
            },
            // RFC 0031: a slice's contents are a list of its elements'
            // snapshots with the proof that its length fits `usize`, an
            // array's that list with the proof of its length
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
        match t {
            Ty::Bool => Some(bool_ty(st)),
            Ty::Tuple { elems } if elems.is_empty() => Some(unit_ty(st)),
            Ty::Int { signed, .. } => Some(c(st, if *signed { "Int" } else { "Nat" }, &[])),
            Ty::Logical {
                ty: LogicalTy::Ty { r#type },
            } => Some(*r#type),
            // a permission carries no value: its model is `()`
            Ty::Logical {
                ty: LogicalTy::Perm { .. } | LogicalTy::Root { .. },
            } => Some(unit_ty(st)),
            Ty::Param { name } => Some(mk::var(st, &model_name(name))),
            Ty::Named { name, args, .. } if fuel > 0 => {
                // a struct's own model, at its type arguments' snapshot and
                // model types (`types.logical.model.replace`)
                if let Some(d) = self.program.structs.iter().find(|d| &d.name == name)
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
                        sigma.push((a.name.clone(), image));
                        sigma.push((model_name(&a.name), m));
                    }
                    return Some(o.ty.subst(st, &sigma));
                }
                let m = self
                    .program
                    .structs
                    .iter()
                    .find(|d| &d.name == name)
                    .and_then(|d| d.model.clone())
                    .or_else(|| {
                        self.program
                            .enums
                            .iter()
                            .find(|d| &d.name == name)
                            .and_then(|d| d.model.clone())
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
                    ..
                } => match args.first() {
                    Some(recv @ Ty::Param { name: a })
                        if self.implements(st, recv, &r#trait, &args[1..]) =>
                    {
                        Some(mk::var(st, &model_name(&assoc_name(a, &r#trait, &name))))
                    }
                    _ => None,
                },
                u => self.model_of_ty_fuel(st, fuel - 1, &u),
            },
            // a tuple's is the tuple of its components' models, each a
            // component's snapshot type where it has no model of its own;
            // none where no component has one, the tuple then being seen by
            // its snapshot type
            Ty::Tuple { elems } if fuel > 0 => {
                let ms: Vec<Option<Tm>> = elems
                    .iter()
                    .map(|u| self.model_of_ty_fuel(st, fuel - 1, u))
                    .collect();
                if ms.iter().all(Option::is_none) {
                    return None;
                }
                let mut parts = vec![];
                for (u, m) in elems.iter().zip(ms) {
                    let r = match m {
                        Some(m) => m,
                        None => {
                            let s = self.shape_of_ty_fuel(st, fuel - 1, u);
                            Shape::as_type(st, s)
                        }
                    };
                    parts.push(mk::scalar(st, r));
                }
                let s = positional(st, "()", parts);
                Some(mk::shape_ty(st, s))
            }
            // an array's or a slice's is the list of its elements' models
            // (`types.logical.model.structural`)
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

    fn model_fn_fuel(&self, st: &mut Store, fuel: u32, t: &Ty) -> Tm {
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
            Ty::Array { elem, len } => {
                let e = self.image(st, &elem);
                let n = self.len_of(st, &len);
                let b0 = mk::bound(st, 0);
                let xs = array_list(st, e, n, b0);
                return seq(st, &elem, xs);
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
                ..
            } if matches!(args.first(), Some(Ty::Param { .. })) => {
                let Some(Ty::Param { name: a }) = args.first() else {
                    unreachable!()
                };
                return mk::var(st, &model_fn_name(&assoc_name(a, &r#trait, &name)));
            }
            // a struct's own model: its definition at the type arguments'
            // logical variables, applied to the snapshot
            // (`types.logical.model.replace`)
            Ty::Named { name, args, .. } if fuel > 0 => {
                if let Some(d) = self.program.structs.iter().find(|d| d.name == name)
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

    /// The fields of a struct type.
    pub fn fields_of_named(&self, st: &mut Store, t: &Ty) -> Option<Vec<(String, Ty)>> {
        match t {
            Ty::Named {
                name,
                args,
                indices,
            } => {
                let d = self.program.structs.iter().find(|d| &d.name == name)?;
                self.fields_at(
                    st,
                    &|st, t| self.image(st, t),
                    &|st, t| self.model_image(st, t),
                    d,
                    args,
                    indices,
                )
            }
            _ => None,
        }
    }

    /// The logical variables of the type parameters in scope.
    pub(super) fn scope_context(&self, st: &mut Store) -> Vec<(String, LogicalTy)> {
        let mut out = vec![];
        for a in &self.scope {
            if a.length_param {
                out.push((a.name.clone(), prop(c(st, "Nat", &[]))));
                let n = mk::var(st, &a.name);
                let max = mk::nat(st, self.usize_max());
                out.push((format!("{}::fits", a.name), prop(nat_le(st, n, max))));
                continue;
            }
            out.extend(type_var_context(st, &a.name));
            if uses_permission_identity(self.program) {
                out.push((format!("{}::identity", a.name), prop(mk::sort(st, 1))));
            }
            let me = Ty::Param {
                name: a.name.clone(),
            };
            for b in self.impls().brought_at(st, a, &[], &me) {
                let i = &b.r#trait;
                if let Some(t) = self.program.traits.iter().find(|t| &t.name == i) {
                    let assocs: Vec<String> =
                        t.assocs.iter().map(|n| assoc_name(&a.name, i, n)).collect();
                    for n in &assocs {
                        out.extend(type_var_context(st, n));
                    }
                    if i == PARTIBLE {
                        let name = assoc_name(&a.name, i, "Partial");
                        let whole = mk::var(st, &a.name);
                        let partial = mk::var(st, &name);
                        out.push((format!("{name}::empty"), prop(partial)));
                        let sort = mk::sort(st, 0);
                        out.push((format!("{name}::full"), prop(mk::pi(st, partial, sort))));
                        out.push((format!("{name}::fin"), prop(mk::pi(st, partial, whole))));
                    }
                    let args = b.args.iter().map(|u| self.model_image(st, u)).collect();
                    let assocs = assocs.iter().map(|x| mk::var(st, &model_name(x))).collect();
                    let me = mk::var(st, &model_name(&a.name));
                    out.push((
                        dict_name(&a.name, i),
                        LogicalTy::Ty {
                            r#type: dict_ty(st, t, me, args, assocs),
                        },
                    ));
                }
            }
        }
        out
    }

    pub fn with_env<T>(
        &self,
        st: &mut Store,
        f: impl FnOnce(&mut CheckedLogicEnv) -> Result<T, String>,
    ) -> Result<T, String> {
        match &mut *self.env.borrow_mut() {
            Ok(env) => env.with_store(st, f),
            Err((_, why)) => Err(why.clone()),
        }
    }

    /// Run `f` with the proof kernel's kept telescope set to the scope's
    /// context then `l`, lowered (`Kernel.telescope`): `f` is given that
    /// context and the names bound, to lower its terms under. The prefix
    /// shared with the last context is neither lowered nor checked again.
    fn under<T>(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        f: impl FnOnce(
            &[(String, LogicalTy)],
            &[String],
            &mut Ids,
            &mut CheckedLogicEnv,
        ) -> Result<T, String>,
    ) -> Result<T, String> {
        let inds = &self.program.inductives;
        let scope = self.scope_context(st);
        let wanted = scope.iter().chain(l);
        let mut tele = self.tele.borrow_mut();
        let tele = &mut *tele;
        let p = tele
            .full
            .iter()
            .zip(wanted.clone())
            .take_while(|(a, b)| a == b)
            .count();
        let keep = tele.before.get(p).copied().unwrap_or(tele.names.len());
        let lineage = st.lineage();
        // the tables of the telescopes `wanted` shares
        tele.ids.truncate(p + 1);
        if tele.lineage != lineage {
            // what the store's new lineage keeps of the old keeps its id
            let (nodes, ..) = proverb_store::terms::kept(&tele.lineage, &lineage);
            for ids in &mut tele.ids {
                ids.retain(|t, id| t.0.0 < nodes && id.0 < nodes);
            }
        }
        tele.lineage = lineage;
        tele.full.truncate(p);
        tele.before.truncate(p);
        tele.names.truncate(keep);
        let mut bad = false;
        let result = self.with_env(st, |env| {
            bad = true;
            let mut more = vec![];
            for (x, a) in wanted.skip(p) {
                tele.before.push(tele.names.len());
                tele.full.push((x.clone(), a.clone()));
                // Each entry has its own de Bruijn scope. Share the nodes
                // of its domain and value, never an id across binders.
                if let Some(entry) = telescope_entry(env, inds, &tele.full, &tele.names, a)? {
                    tele.names.push(x.clone());
                    more.push(entry);
                }
            }
            env.set_telescope_ids(keep, &more)?;
            bad = false;
            let at = tele.full.len();
            if tele.ids.len() <= at {
                tele.ids.resize_with(at + 1, Ids::default);
            }
            f(&tele.full, &tele.names, &mut tele.ids[at], env)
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

    /// `L |- t : A`, by the kernel.
    pub fn check(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        t: &Tm,
        a: &LogicalTy,
    ) -> Result<(), String> {
        let inds = &self.program.inductives;
        self.under(st, l, |l, names, ids, env| {
            let term = interned(ids, env, inds, l, names, *t)?;
            let ty = match a {
                LogicalTy::Ty { r#type } => interned(ids, env, inds, l, names, *r#type)?,
                _ => env.input_here(&lower_ty(env.store(), inds, l, names, &[], a)?)?,
            };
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
        if let (LogicalTy::Root { r }, LogicalTy::Root { r: s }) = (a, b) {
            if r != s {
                return Err("different root permission types".into());
            }
            return Ok(());
        }
        let inds = &self.program.inductives;
        self.under(st, l, |l, names, ids, env| match (a, b) {
            (
                LogicalTy::Perm {
                    name: n,
                    indices: is,
                },
                LogicalTy::Perm {
                    name: m,
                    indices: js,
                },
            ) => {
                if n != m {
                    return Err("permission types of different names".into());
                }
                let is = is
                    .iter()
                    .map(|t| lower(env.store(), inds, l, names, &[], *t))
                    .collect::<Result<Vec<_>, _>>()?;
                let js = js
                    .iter()
                    .map(|t| lower(env.store(), inds, l, names, &[], *t))
                    .collect::<Result<Vec<_>, _>>()?;
                if is.len() != js.len() {
                    return Err("permission types with different numbers of indices".into());
                }
                for (i, j) in is.iter().zip(&js) {
                    if i != j && !env.equal_here(i, j)? {
                        return Err("the indices differ".into());
                    }
                }
                Ok(())
            }
            (LogicalTy::Held { model: a }, LogicalTy::Held { model: b }) => {
                let a = lower(env.store(), inds, l, names, &[], *a)?;
                let b = lower(env.store(), inds, l, names, &[], *b)?;
                if a == b || env.equal_here(&a, &b)? {
                    Ok(())
                } else {
                    Err("opaque entries over different types".into())
                }
            }
            (LogicalTy::Ty { r#type: a }, LogicalTy::Ty { r#type: b }) => {
                let a = interned(ids, env, inds, l, names, *a)?;
                let b = interned(ids, env, inds, l, names, *b)?;
                if env.equal_types_here(a, b)? {
                    Ok(())
                } else {
                    Err("inferred and claimed types differ".into())
                }
            }
            _ => {
                let a = lower_ty(env.store(), inds, l, names, &[], a)?;
                let b = lower_ty(env.store(), inds, l, names, &[], b)?;
                let b = runtime_model::shift(&b, 1, 0)?;
                env.check_here(&[(a, None)], &Term::Bound { index: 0 }, &b)
            }
        })
    }

    // -- `Logic` ----------------------------------------------------------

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
    /// lowered and checked once ([`Kernel::same`] for each, in one pass).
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
        let inds = &self.program.inductives;
        self.under(st, l, |l, names, ids, env| {
            let t = interned(ids, env, inds, l, names, *t)?;
            // a candidate the kernel does not represent is left out, by index
            let (index, us): (Vec<usize>, Vec<_>) = candidates
                .iter()
                .enumerate()
                .filter_map(|(i, u)| Some((i, interned(ids, env, inds, l, names, **u).ok()?)))
                .unzip();
            Ok(env.first_equal_ids_here(t, &us)?.map(|j| index[j]))
        })
        .ok()?
    }

    /// Two logical terms the kernel converts to each other.
    pub fn same(&self, st: &mut Store, l: &[(String, LogicalTy)], t: &Tm, u: &Tm) -> bool {
        if t == u {
            return true;
        }
        let inds = &self.program.inductives;
        self.under(st, l, |l, names, ids, env| {
            let t = interned(ids, env, inds, l, names, *t)?;
            let u = interned(ids, env, inds, l, names, *u)?;
            env.equal_ids_here(t, u)
        })
        .unwrap_or(false)
    }

    /// `t` with its head reduced by beta, let, iota and primitive steps,
    /// unfolding no named definition; `None` when the kernel does not
    /// represent it or it is already in that form. A proof-search
    /// convenience: a proof of the result is checked against `t`.
    pub fn reduce_head(&self, st: &mut Store, l: &[(String, LogicalTy)], t: &Tm) -> Option<Tm> {
        let inds = &self.program.inductives;
        let (w, names) = self
            .under(st, l, |l, names, _, env| {
                let lowered = lower(env.store(), inds, l, names, &[], *t)?;
                let w = env.whnf_opaque_here(&lowered)?;
                Ok(((w != lowered).then_some(w), names.to_vec()))
            })
            .ok()?;
        Some(embed_named(st, &w?, &names))
    }

    /// `t` as the kernel reads it, written back: a tuple's model as the
    /// tuple of its components' models, a type parameter's model as its
    /// model function applied (`core.model`). `None` when the kernel does
    /// not represent it. A proof-search convenience: it states a term the
    /// way the facts in scope state it.
    pub fn as_read(&self, st: &mut Store, l: &[(String, LogicalTy)], t: &Tm) -> Option<Tm> {
        let inds = &self.program.inductives;
        let (w, names) = self
            .under(st, l, |l, names, _, env| {
                let lowered = lower(env.store(), inds, l, names, &[], *t)?;
                Ok((lowered, names.to_vec()))
            })
            .ok()?;
        Some(embed_named(st, &w, &names))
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
        let inds = &self.program.inductives;
        let (w, names) = self
            .under(st, l, |l, names, _, env| {
                let lowered = lower(env.store(), inds, l, names, &[], *t)?;
                let w = env.whnf_unfolding_here(&lowered, name)?;
                Ok((w, names.to_vec()))
            })
            .ok()?;
        Some(embed_named(st, &w, &names))
    }

    pub fn snap(&self, st: &mut Store, t: &Ty) -> LogicalTy {
        match self.shape_of_ty(st, t) {
            Some(s) => LogicalTy::Snap { s },
            None => LogicalTy::None,
        }
    }

    pub fn is_perm(&self, a: &LogicalTy) -> bool {
        matches!(
            a,
            LogicalTy::Perm { .. } | LogicalTy::Root { .. } | LogicalTy::Held { .. }
        )
    }

    /// The root permission type `Abort`, which `abort` borrows
    /// (`core.check.abort`).
    pub fn is_abort(&self, a: &LogicalTy) -> bool {
        matches!(
            a,
            LogicalTy::Root {
                r: crate::chapter13::RootPerm::Abort
            }
        )
    }

    pub fn is_linear(&self, a: &LogicalTy) -> bool {
        match a {
            LogicalTy::Perm { name, .. } => match self.record(name) {
                Some(r) => r.linear,
                None => lookup(&self.program.perms, name.as_str())
                    .copied()
                    .unwrap_or(true),
            },
            // an opaque entry may be a linear permission (`core.entry.held`)
            LogicalTy::Held { .. } => true,
            _ => false,
        }
    }

    fn record(&self, name: &str) -> Option<&PermRecord> {
        self.program.records.iter().find(|r| r.name == name)
    }

    /// Determine a field's type and state from a live parent. Neither
    /// the caller nor the callee gets to choose the saved snapshot.
    pub(super) fn borrowed_field(
        &self,
        st: &mut Store,
        parent: &LogicalTy,
        snap: Tm,
        field: &str,
    ) -> Option<(LogicalTy, Tm)> {
        let LogicalTy::Perm { name, indices } = parent else {
            return None;
        };
        self.record(name)?
            .borrowed_field(st, indices, snap, field, |n| self.record(n))
    }

    pub fn perm_snap(&self, st: &mut Store, a: &LogicalTy) -> LogicalTy {
        match a {
            LogicalTy::Perm { name, indices } => match self.record(name) {
                Some(r) => LogicalTy::Snap {
                    s: record_shape(st, r, indices),
                },
                None => {
                    let u = unit_ty(st);
                    LogicalTy::Snap {
                        s: mk::scalar(st, u),
                    }
                }
            },
            LogicalTy::Root { .. } => {
                let u = unit_ty(st);
                LogicalTy::Snap {
                    s: mk::scalar(st, u),
                }
            }
            LogicalTy::Held { model } => LogicalTy::Ty { r#type: *model },
            _ => LogicalTy::None,
        }
    }

    fn terms_of(&self, st: &mut Store, s: &Inst) -> Vec<(String, Tm)> {
        let mut out = self.type_terms(st, &|st, t| self.image(st, t), &s.types, &s.params, true);
        out.extend(s.terms.iter().cloned());
        out
    }

    pub fn subst(&self, st: &mut Store, s: &Inst, a: &LogicalTy) -> LogicalTy {
        let terms = self.terms_of(st, s);
        a.subst(st, &terms)
    }

    pub fn subst_tm(&self, st: &mut Store, s: &Inst, t: &Tm) -> Tm {
        let terms = self.terms_of(st, s);
        t.subst(st, &terms)
    }

    /// A bound under an instantiation: its arguments and its logical
    /// indices, which may name the callee's logical parameters
    /// (`Logic.substBound`).
    pub fn subst_bound(&self, st: &mut Store, s: &Inst, b: &Bound) -> Bound {
        Bound {
            r#trait: b.r#trait.clone(),
            args: b.args.iter().map(|t| self.subst_ty(st, s, t)).collect(),
            indices: b.indices.iter().map(|t| self.subst_tm(st, s, t)).collect(),
            bindings: b
                .bindings
                .iter()
                .map(|(n, t)| (n.clone(), self.subst_ty(st, s, t)))
                .collect(),
        }
    }

    pub fn subst_ty(&self, st: &mut Store, s: &Inst, t: &Ty) -> Ty {
        let terms = self.terms_of(st, s);
        t.subst(st, &s.types, &terms)
    }

    pub fn mentions_final(&self, st: &mut Store, a: &LogicalTy) -> bool {
        a.any_var(st, &is_final)
    }

    pub fn conv_ty(&self, st: &mut Store, t: &Ty, u: &Ty) -> bool {
        self.norm_ty(st, t) == self.norm_ty(st, u)
    }

    pub fn const_(&self, st: &mut Store, k: &Const) -> Tm {
        match k {
            Const::Int {
                value,
                width,
                signed,
                ..
            } => int_const(st, *value, *width, *signed),
            Const::Bool { value } => c(st, if *value { "Bool.true" } else { "Bool.false" }, &[]),
            // a `char`'s snapshot is its scalar value (`core.syntax.types`)
            Const::Char { scalar } => nat(st, u128::from(*scalar)),
            Const::Unit => c(st, "PUnit.unit", &[1]),
            Const::Str { .. } => mk::unrepresented(st, "a string"),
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
            Ty::Slice { elem } => {
                let e = self.image(st, elem);
                let r = slice_range(st, self.usize(), e);
                let l = c(st, &fits_name(self.usize(), false), &[]);
                Some((e, r, l, None))
            }
            _ => None,
        }
    }

    /// The term a write through the part of `t`, of type `ty`, at `j`
    /// replaces: the field itself, or at an element the bound variable of
    /// the function [`Kernel::with_part`] applies to it.
    pub fn part_written(&self, st: &mut Store, t: &Tm, j: &RProj) -> Tm {
        match j {
            RProj::Elem(_) => mk::bound(st, 0),
            _ => self.part(st, t, j),
        }
    }

    /// `t`, of type `ty`, with its part at `j` replaced by `inner`, a term
    /// of [`Kernel::part_written`]: at a field `t{f := inner}`, at an
    /// element the list with that element `x` replaced by `inner` at `x`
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
            RProj::Range(lo, hi) => match self.seq_parts(st, ty) {
                Some(parts) => {
                    let sr = slice_range(st, self.usize(), parts.0);
                    let xs = seq_list(st, parts.0, sr, inner);
                    splice(st, parts, *t, *lo, *hi, xs)
                }
                None => mk::unrepresented(st, "a range of a value that is not an array or a slice"),
            },
            // Writes under a proved selection start from the constructor
            // recorded by the arm. Restore that constructor with its updated
            // fields, including the final value lent by a mutable accessor.
            RProj::Payload(w) if matches!(st.tm_view(*t), View::Variant { .. }) => {
                let View::Variant { s, v, .. } = st.tm_view(*t) else {
                    unreachable!()
                };
                let ShapeView::Enum { variants, .. } = st.shape_view(s) else {
                    return mk::unrepresented(st, "the payload of a variant");
                };
                let name = st.name(v).to_string();
                let parts = mk::parts_named(st, variants);
                let Some(ps) = lookup(&parts, name.as_str()) else {
                    return mk::unrepresented(st, "the payload of a variant");
                };
                let ShapeView::Record { fields, .. } = st.shape_view(*ps) else {
                    return mk::unrepresented(st, "the payload of a variant");
                };
                if name != *w {
                    return mk::unrepresented(st, "the payload of another variant");
                }
                let values = mk::parts_named(st, fields)
                    .into_iter()
                    .map(|(f, _)| mk::field(st, inner, &f))
                    .collect::<Vec<_>>();
                mk::variant(st, s, w, &values)
            }
            _ => mk::unrepresented(st, "a range or a variant with a part replaced"),
        }
    }

    /// `len(&p)` of a slice of content `t`: its length, a `usize`.
    pub fn len(&self, st: &mut Store, ty: &Ty, t: &Tm) -> Tm {
        match (ty, self.seq_parts(st, ty)) {
            (Ty::Slice { .. }, Some((e, r, _, _))) => match int_parts(self.usize(), false) {
                Ok((domain, range)) => {
                    let xs = seq_list(st, e, r, *t);
                    let n = list_len(st, e, xs);
                    let h = seq_proof(st, e, r, *t);
                    let f = c(st, "PSigma.mk", &[1, 0]);
                    let (d, rg) = (embed(st, &domain), embed(st, &range));
                    apps(st, f, [d, rg, n, h])
                }
                Err(e) => mk::unrepresented(st, &e),
            },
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
            Some((e, r, _, _)) => {
                let xs = seq_list(st, e, r, *t);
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

    pub fn length_value(&self, st: &mut Store, n: &Len) -> Tm {
        super::tree::id(st, &super::tree::length_value(n, self.usize()))
    }

    pub fn len_of(&self, st: &mut Store, n: &Len) -> Tm {
        match n {
            Len::Lit { n } => mk::nat(st, n),
            Len::Param { name } => mk::var(st, name),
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

    pub fn variant(&self, st: &mut Store, t: &Ty, v: &str, ys: Vec<Tm>) -> Tm {
        if let Ty::Bool = t {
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
        match self.enum_shape_of(st, t) {
            Some(s) => mk::variant(st, s, v, &ys),
            None => mk::unrepresented(st, "an enum value"),
        }
    }

    /// `@(t === V(y..))` (`Logic.variantEq`).
    pub fn variant_eq(&self, st: &mut Store, ty: &Ty, t: &Tm, v: &str, ys: Vec<Tm>) -> LogicalTy {
        if let Ty::Bool = ty {
            return self.is_variant(st, ty, t, v);
        }
        match self.enum_shape_of(st, ty) {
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
        let scrut = mk::cases(st, s, *t, bool_, &arms);
        let tt = c(st, "Bool.true", &[]);
        LogicalTy::Ty {
            r#type: eq(st, bool_, scrut, tt),
        }
    }

    /// Recognize a payload-free choice only after checking the
    /// declaration for independent ownership or cleanup obligations.
    fn empty_case(&self, elem: &Ty) -> Option<&str> {
        let Ty::Named {
            name,
            args,
            indices,
        } = elem
        else {
            return None;
        };
        let d = self.program.enums.iter().find(|d| &d.name == name)?;
        if !d.union
            || !d.plain
            || d.drop.is_some()
            || !indices.is_empty()
            || args.len() != d.type_params.len()
        {
            return None;
        }
        let [(empty, fields), (full, payload)] = d.variants.as_slice() else {
            return None;
        };
        if !fields.is_empty() || empty == full || payload.len() != 1 {
            return None;
        }
        Some(empty)
    }

    /// A Partible implementation supplies only its associated type. Check
    /// every component in order, even when a particular array has length
    /// zero. The source checker separately enforces designation and privacy.
    pub(super) fn companion_pair(&self, st: &mut Store, a: &Ty, b: &Ty, fuel: usize) -> bool {
        if fuel == 0 || a.is_logical() || b.is_logical() {
            return false;
        }
        match (a, b) {
            (
                Ty::Named {
                    name,
                    args,
                    indices,
                },
                _,
            ) if name == SLOT && indices.is_empty() && args.len() == 1 => {
                if &args[0] != b || self.empty_case(a) != Some("Empty") {
                    return false;
                }
                let Some(d) = self.program.enums.iter().find(|d| d.name == SLOT) else {
                    return false;
                };
                let [q] = d.type_params.as_slice() else {
                    return false;
                };
                !q.length_param && d.variants[1].0 == "Full" && d.variants[1].1 == [q.argument("")]
            }
            (Ty::Array { elem: x, len: n }, Ty::Array { elem: y, len: m }) => {
                n == m && self.companion_pair(st, x, y, fuel - 1)
            }
            (Ty::Tuple { elems: xs }, Ty::Tuple { elems: ys }) => {
                xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys)
                        .all(|(x, y)| self.companion_pair(st, x, y, fuel - 1))
            }
            (
                Ty::Named {
                    name: x,
                    args: xs,
                    indices: ix,
                },
                Ty::Named {
                    name: y,
                    args: ys,
                    indices: iy,
                },
            ) => {
                if xs != ys
                    || !ix.is_empty()
                    || !iy.is_empty()
                    || ![x, y].into_iter().all(|n| {
                        self.program
                            .structs
                            .iter()
                            .find(|d| d.name == *n)
                            .is_some_and(|d| {
                                d.plain && !d.linear && d.drop.is_none() && d.indices.is_empty()
                            })
                    })
                {
                    return false;
                }
                let (Some(ls), Some(rs)) = (self.fields_of(st, a), self.fields_of(st, b)) else {
                    return false;
                };
                ls.len() == rs.len()
                    && ls
                        .iter()
                        .zip(&rs)
                        .all(|((f, u), (g, v))| f == g && self.companion_pair(st, u, v, fuel - 1))
            }
            _ => false,
        }
    }

    /// For views, the tag obligations are independent of the borrowed
    /// value. The equations track every component of the actual snapshot.
    pub(super) fn slot_view(
        &self,
        st: &mut Store,
        a: &Ty,
        b: &Ty,
        s: Tm,
        v: Tm,
    ) -> Option<(LogicalTy, LogicalTy)> {
        if let Some(facts) = self.partible(st, a, b, s, v) {
            return Some(facts);
        }
        if let Some(facts) = self.slot_array(st, a, b, s, v) {
            return Some(facts);
        }
        if !self.valid_layout(a) || !self.valid_layout(b) {
            return None;
        }
        if let (Ty::Slice { elem: x }, Ty::Slice { elem: y }) = (a, b) {
            if !self.companion_pair(st, x, y, 64) {
                return None;
            }
            // The incoming tag must only reference the original slice.
            // The exact equation uses independent bounds for both reads.
            let n = self.count(st, a, &s);
            let m = self.count(st, b, &v);
            let h = mk::bound(st, 0);
            let i = mk::bound(st, 1);
            let j = mk::bound(st, 2);
            let input = self.elem(st, a, &s, &i, h);
            let unused = c(st, "Unit.unit", &[]);
            let (tag, _) = self.view_fields(st, x, y, input, unused, 64)?;
            let left = self.elem(st, a, &s, &j, i);
            let right = self.elem(st, b, &v, &j, h);
            let (_, eqn) = self.view_fields(st, x, y, left, right, 64)?;
            let domain = c(st, "Nat", &[]);
            let count = eq(st, domain, n, m);
            let bound = nat_lt(st, h, n);
            let second = nat_lt(st, i, m);
            let eqn = mk::pi(st, second, eqn);
            let mut all = |t| {
                let body = mk::pi(st, bound, t);
                mk::pi(st, domain, body)
            };
            let tags = all(tag);
            let eqns = all(eqn);
            return Some((prop(tags), prop(and_prop(st, count, eqns))));
        }
        if !self.companion_pair(st, a, b, 64) {
            return None;
        }
        let (tags, eqns) = self.view_fields(st, a, b, s, v, 64)?;
        Some((prop(tags), prop(eqns)))
    }

    fn view_fields(
        &self,
        st: &mut Store,
        a: &Ty,
        b: &Ty,
        s: Tm,
        v: Tm,
        fuel: usize,
    ) -> Option<(Tm, Tm)> {
        let fuel = fuel.checked_sub(1)?;
        match (a, b) {
            (Ty::Named { name, .. }, _) if name == SLOT => {
                let LogicalTy::Ty { r#type: tag } = self.is_variant(st, a, &s, "Full") else {
                    return None;
                };
                let LogicalTy::Ty { r#type: eqn } = self.variant_eq(st, a, &s, "Full", vec![v])
                else {
                    return None;
                };
                Some((tag, eqn))
            }
            (Ty::Array { elem: x, len: n }, Ty::Array { elem: y, .. }) => {
                let i = mk::bound(st, 1);
                let h = mk::bound(st, 0);
                let s = super::terms::shift(st, s, 2);
                let v = super::terms::shift(st, v, 2);
                let s = self.elem(st, a, &s, &i, h);
                let v = self.elem(st, b, &v, &i, h);
                let (tag, eqn) = self.view_fields(st, x, y, s, v, fuel)?;
                let len = self.len_of(st, n);
                let bound = nat_lt(st, h, len);
                let domain = c(st, "Nat", &[]);
                let mut all = |t| {
                    let body = mk::pi(st, bound, t);
                    mk::pi(st, domain, body)
                };
                Some((all(tag), all(eqn)))
            }
            _ => {
                if matches!(b, Ty::Named { .. }) {
                    let assoc = Ty::Assoc {
                        r#trait: PARTIBLE.to_string(),
                        name: "Partial".into(),
                        args: vec![b.clone()],
                        indices: vec![],
                    };
                    if self.norm_ty(st, &assoc) != *a {
                        return None;
                    }
                }
                let xs = self.fields_of(st, a)?;
                let ys = self.fields_of(st, b)?;
                let mut facts = None;
                for ((f, x), (_, y)) in xs.iter().zip(&ys) {
                    let s = mk::field(st, s, f);
                    let v = mk::field(st, v, f);
                    let (tag, eqn) = self.view_fields(st, x, y, s, v, fuel)?;
                    facts = Some(match facts {
                        None => (tag, eqn),
                        Some((tags, eqns)) => (and_prop(st, tags, tag), and_prop(st, eqns, eqn)),
                    });
                }
                facts.or_else(|| {
                    let yes = c(st, "True", &[]);
                    Some((yes, yes))
                })
            }
        }
    }

    /// Fullness is membership in the image of opening. The abstract
    /// functions come from the scope of the bound. No implementation
    /// gets to supply them or a definition of the full domain.
    pub(super) fn partible(
        &self,
        st: &mut Store,
        a: &Ty,
        b: &Ty,
        s: Tm,
        v: Tm,
    ) -> Option<(LogicalTy, LogicalTy)> {
        let Ty::Param { name: t } = b else {
            return None;
        };
        let Ty::Assoc {
            r#trait,
            name,
            args,
            indices,
        } = a
        else {
            return None;
        };
        if r#trait != PARTIBLE
            || name != "Partial"
            || args != std::slice::from_ref(b)
            || !indices.is_empty()
            || !self.impls().implements(st, b, PARTIBLE, &[])
        {
            return None;
        }
        let tr = self.program.traits.iter().find(|d| d.name == PARTIBLE)?;
        if tr.assocs != ["Partial"] || !tr.params.is_empty() || !tr.indices.is_empty() {
            return None;
        }
        let p = assoc_name(t, PARTIBLE, "Partial");
        let fin = mk::var(st, &format!("{p}::fin"));
        let predicate = mk::var(st, &format!("{p}::full"));
        let value = mk::app(st, fin, s);
        let full = mk::app(st, predicate, s);
        let whole = mk::var(st, t);
        Some((prop(full), prop(eq(st, whole, value, v))))
    }

    /// Check the declaration again after lowering the standard language
    /// item. Build both quantified propositions here so the caller cannot
    /// choose the domain, the variant, or the element correspondence.
    pub(super) fn slot_array(
        &self,
        st: &mut Store,
        slots: &Ty,
        values: &Ty,
        s: Tm,
        v: Tm,
    ) -> Option<(LogicalTy, LogicalTy)> {
        let (Ty::Array { elem: t, len: n }, Ty::Array { elem: u, len: m }) = (slots, values) else {
            return None;
        };
        if n != m
            || !self.valid_layout(slots)
            || !self.valid_layout(values)
            || u.is_logical()
            || self.empty_case(t)? != "Empty"
        {
            return None;
        }
        let Ty::Named { name, args, .. } = t.as_ref() else {
            return None;
        };
        let d = self.program.enums.iter().find(|d| &d.name == name)?;
        let [q] = d.type_params.as_slice() else {
            return None;
        };
        let [(_, _), (full, fields)] = d.variants.as_slice() else {
            return None;
        };
        if q.length_param
            || args.as_slice() != [u.as_ref().clone()]
            || full != "Full"
            || fields.as_slice() != [q.argument("")]
        {
            return None;
        }
        let i = mk::bound(st, 1);
        let h = mk::bound(st, 0);
        let x = self.elem(st, slots, &s, &i, h);
        let y = self.elem(st, values, &v, &i, h);
        let LogicalTy::Ty { r#type: tag } = self.is_variant(st, t, &x, full) else {
            return None;
        };
        let LogicalTy::Ty { r#type: equation } = self.variant_eq(st, t, &x, full, vec![y]) else {
            return None;
        };
        let len = self.len_of(st, n);
        let bound = nat_lt(st, h, len);
        let domain = c(st, "Nat", &[]);
        let mut all = |term| {
            let body = mk::pi(st, bound, term);
            prop(mk::pi(st, domain, body))
        };
        Some((all(tag), all(equation)))
    }

    /// A fact about every index of this exact array snapshot can
    /// discharge its conditional payloads. The proof lives in the
    /// checked context. A mutation changes the snapshot in the goal.
    pub(super) fn empty_array(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        ty: &Ty,
        value: Tm,
    ) -> bool {
        if !matches!(ty, Ty::Array { .. }) {
            return false;
        }
        if self.empty_construction(st, ty, value) {
            return true;
        }
        // The innermost index/proof pair occupies binders (1, 0).
        // Build a projection for every dimension, then quantify them
        // from the inside out, as in Kernel.emptyArray. No enumeration.
        let mut dims = Vec::new();
        let mut leaf = ty;
        while let Ty::Array { elem, len } = leaf {
            if dims.len() == 63 {
                return false;
            }
            dims.push((leaf, len));
            leaf = elem;
        }
        let Some(empty) = self.empty_case(leaf) else {
            return false;
        };
        let mut entry = value;
        for ((array, _), i) in dims.iter().zip((0..dims.len() as u32).rev()) {
            let idx = mk::bound(st, 2 * i + 1);
            let h = mk::bound(st, 2 * i);
            entry = self.elem(st, array, &entry, &idx, h);
        }
        let LogicalTy::Ty { r#type: mut body } = self.is_variant(st, leaf, &entry, empty) else {
            return false;
        };
        let domain = c(st, "Nat", &[]);
        let j = mk::bound(st, 0);
        for (_, len) in dims.into_iter().rev() {
            let n = self.len_of(st, len);
            let bound = nat_lt(st, j, n);
            let predicate = mk::pi(st, bound, body);
            body = mk::pi(st, domain, predicate);
        }
        let goal = prop(body);
        l.iter()
            .any(|(_, a)| a == &goal || self.conv(st, l, a, &goal))
    }

    /// The canonical snapshot of the payload-free case of an untagged
    /// union with no independent obligation, or an array built entirely
    /// of those cases. The shape, declaration and snapshot are checked
    /// independently of the source language item. No layout or tag name
    /// suffices, and a missing snapshot shape can never be evidence.
    pub(super) fn empty_construction(&self, st: &mut Store, ty: &Ty, value: Tm) -> bool {
        let mut elem = ty;
        let mut arrays = Vec::new();
        while let Ty::Array { elem: child, len } = elem {
            if arrays.len() >= 63 {
                return false;
            }
            arrays.push((child.as_ref(), len));
            elem = child;
        }
        let mut expected = if let Some(t) = self.partial_empty(st, elem) {
            t
        } else {
            let Some(empty) = self.empty_case(elem) else {
                return false;
            };
            let Some(shape) = self.enum_shape_of(st, elem) else {
                return false;
            };
            mk::variant(st, shape, empty, &[])
        };
        for (child, n) in arrays.into_iter().rev() {
            expected = self.repeated(st, child, &expected, n);
        }
        expected == value
    }

    /// The compiler supplies this snapshot only for a Partible parameter.
    /// Each concrete implementation must pass companion_pair independently.
    pub(super) fn partial_empty(&self, st: &mut Store, ty: &Ty) -> Option<Tm> {
        let Ty::Assoc {
            r#trait,
            name,
            args,
            indices,
        } = ty
        else {
            return None;
        };
        let [t @ Ty::Param { name: a }] = args.as_slice() else {
            return None;
        };
        let tr = self.program.traits.iter().find(|tr| tr.name == PARTIBLE)?;
        if r#trait != PARTIBLE
            || name != "Partial"
            || !indices.is_empty()
            || tr.assocs != ["Partial"]
            || !tr.params.is_empty()
            || !tr.indices.is_empty()
            || !self.impls().implements(st, t, PARTIBLE, &[])
        {
            return None;
        }
        let p = assoc_name(a, PARTIBLE, "Partial");
        Some(mk::var(st, &format!("{p}::empty")))
    }

    /// `[t; n]`, of the element type `u`.
    pub fn repeated(&self, st: &mut Store, u: &Ty, t: &Tm, n: &Len) -> Tm {
        let e = self.image(st, u);
        let n = self.len_of(st, n);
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

    /// Every signature of the program: its functions, the trusted erased
    /// functions, the functions permission records declare, and the erased
    /// functions with bodies (`Kernel.Program.sigs`).
    pub fn sig(&self, st: &mut Store, f: &Callee) -> Option<super::FnSig> {
        let g = match f {
            Callee::Fn { g } => g,
            Callee::Member {
                r#trait,
                args,
                m,
                indices,
            } => return self.member_sig(st, r#trait, args, m, indices),
        };
        if let Some(s) = lookup(&self.program.fns, g.as_str()) {
            return Some(s.clone());
        }
        if let Some(s) = lookup(&self.program.trusted, g.as_str()) {
            return Some(s.clone());
        }
        for r in &self.program.records {
            for (name, s) in record_fns(st, r) {
                if &name == g {
                    return Some(s);
                }
            }
        }
        self.program
            .erased_fns
            .iter()
            .find(|e| &e.0 == g)
            .map(|e| e.1.0.clone())
    }

    /// A value of the type exists only in checking (`fn.erase.body`): a
    /// logical type, `()`, or a struct whose fields all are.
    pub fn erasable(&self, t: &Ty) -> bool {
        match t {
            Ty::Logical { .. } => true,
            Ty::Tuple { elems } => elems.is_empty(),
            Ty::Named { name, .. } => self
                .program
                .structs
                .iter()
                .find(|d| &d.name == name)
                .is_some_and(|d| d.fields.iter().all(|f| self.erasable(&f.1))),
            _ => false,
        }
    }

    /// A root permission type (`perm.root`).
    pub fn root(&self, a: &LogicalTy) -> bool {
        matches!(a, LogicalTy::Root { .. })
    }

    /// `Classes::copy` under the type parameters in scope.
    pub fn copy(&self, st: &mut Store, t: &Ty) -> bool {
        // `Classes` reads types through a shared closure
        let st = RefCell::new(st);
        self.classes(&|t| self.norm_ty(&mut st.borrow_mut(), t))
            .copy(t)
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
    fn discard(&self, st: &mut Store, fuel: u32, t: &Ty) -> bool {
        let Some(n) = fuel.checked_sub(1) else {
            return false;
        };
        let t = self.norm_ty(st, t);
        let mut discard = |u: &Ty| self.discard(st, n, u);
        match t {
            Ty::Tuple { elems } => elems.iter().all(discard),
            Ty::Array { elem, .. } => discard(&elem),
            Ty::Any { binders, body, .. } => self
                .scoped(super::any::in_any(&self.scope, &binders))
                .discard(st, n, &body),
            Ty::Logical { ty } if matches!(ty, LogicalTy::Perm { .. }) => !self.is_linear(&ty),
            Ty::Param { name } => self.scope.iter().any(|q| q.name == name && !q.maybe_linear),
            Ty::Named { name, args, .. } => {
                let sigma = |ps: &[TyParam]| {
                    ps.iter()
                        .map(|q| q.name.clone())
                        .zip(args.iter().cloned())
                        .collect::<Vec<_>>()
                };
                if let Some(d) = self.program.structs.iter().find(|d| d.name == name) {
                    let s = sigma(&d.type_params);
                    // A type with a `Drop` implementation is `Discard` whatever
                    // its fields are (`values.drop.discharges`).
                    !d.linear
                        && (d.drop.is_some()
                            || d.fields.iter().all(|f| discard(&f.1.subst_types(&s))))
                } else if let Some(d) = self.program.enums.iter().find(|d| d.name == name) {
                    let s = sigma(&d.type_params);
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
            Ty::Tuple { elems } => Some(
                elems
                    .iter()
                    .enumerate()
                    .map(|(i, u)| (i.to_string(), u.clone()))
                    .collect(),
            ),
            _ => self.fields_of_named(st, t),
        }
    }

    /// A struct type declared `!Discard`: an open place of it keeps an
    /// enclosing obligation until `destruct` (`Kernel.isLinearStruct`).
    pub fn linear(&self, t: &Ty) -> bool {
        match t {
            Ty::Named { name, .. } => self
                .program
                .structs
                .iter()
                .find(|d| &d.name == name)
                .is_some_and(|d| d.linear),
            _ => false,
        }
    }

    pub fn destructible(&self, _t: &Ty) -> bool {
        true
    }

    pub fn variants(&self, st: &mut Store, t: &Ty) -> Option<Vec<(String, Vec<Ty>)>> {
        match t {
            Ty::Bool => Some(vec![("true".into(), vec![]), ("false".into(), vec![])]),
            Ty::Named { name, args, .. } => {
                let e = self
                    .program
                    .enums
                    .iter()
                    .find(|d| &d.name == name && !d.union)?;
                self.variants_at(st, &|st, t| self.image(st, t), e, args)
            }
            _ => None,
        }
    }

    /// The variants of a union type (`types.union`), which has no `case`.
    pub fn union(&self, st: &mut Store, t: &Ty) -> Option<Vec<(String, Vec<Ty>)>> {
        match t {
            Ty::Named { name, args, .. } => {
                let e = self
                    .program
                    .enums
                    .iter()
                    .find(|d| &d.name == name && d.union)?;
                self.variants_at(st, &|st, t| self.image(st, t), e, args)
            }
            _ => None,
        }
    }

    pub fn statics(&self, st: &mut Store, x: &str) -> Option<(Ty, Tm)> {
        let d = self
            .program
            .statics
            .iter()
            .find(|d| d.name == x && !d.mutable)?;
        Some((d.ty.clone(), self.const_(st, &d.init)))
    }

    pub fn exit_of(&self, _f: &super::Target) -> Option<super::Target> {
        None
    }

    pub fn usize(&self) -> u32 {
        self.program.pointer_width.unwrap_or(64)
    }

    pub(super) fn valid_length(&self, len: &Len) -> bool {
        match len {
            Len::Lit { n } => u128::from(*n) <= self.usize_max(),
            Len::Param { name } => self.scope.iter().any(|q| q.length_param && &q.name == name),
        }
    }

    /// Const lengths occur in array bounds and the corresponding
    /// argument positions of data types. They never denote stored values.
    pub(super) fn valid_layout(&self, t: &Ty) -> bool {
        let valid = |t: &Ty| self.valid_layout(t);
        match t {
            Ty::ConstLen { .. } => false,
            Ty::Param { name } => !self.scope.iter().any(|q| q.length_param && &q.name == name),
            Ty::Array { elem, len } => self.valid_length(len) && valid(elem),
            Ty::Ptr { target: t } | Ty::Slice { elem: t } => valid(t),
            Ty::Tuple { elems } | Ty::Assoc { args: elems, .. } => elems.iter().all(valid),
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
                valid(ret) && params.iter().all(valid)
            }
            Ty::Any { binders, body, .. } => {
                valid(body)
                    && binders
                        .iter()
                        .all(|(bs, _)| bs.iter().all(|(_, ts)| ts.iter().all(valid)))
            }
            Ty::Named { name, args, .. } => {
                let ps = self
                    .program
                    .structs
                    .iter()
                    .find(|d| &d.name == name)
                    .map(|d| &d.type_params)
                    .or_else(|| {
                        self.program
                            .enums
                            .iter()
                            .find(|d| &d.name == name)
                            .map(|d| &d.type_params)
                    });
                if let Some(ps) = ps
                    && ps.iter().any(|p| p.length_param)
                {
                    args.len() == ps.len()
                        && ps.iter().zip(args).all(|(p, a)| match a {
                            Ty::ConstLen { len } => p.length_param && self.valid_length(len),
                            t => !p.length_param && valid(t),
                        })
                } else {
                    args.iter().all(valid)
                }
            }
            _ => true,
        }
    }

    fn usize_max(&self) -> u128 {
        (1u128 << self.usize()) - 1
    }

    pub fn complete(&self, _t: &Ty) -> bool {
        true
    }
}

impl PermRecord {
    /// Substitute the record indices and its current state simultaneously.
    /// Earlier proof and permission fields are unavailable under a borrow.
    /// Never capture a caller's variable with the same name as such a field.
    pub fn borrowed_field<'a>(
        &self,
        st: &mut Store,
        indices: &[Tm],
        snap: Tm,
        field: &str,
        record: impl Fn(&str) -> Option<&'a PermRecord>,
    ) -> Option<(LogicalTy, Tm)> {
        let d = lookup(&self.fields, field)?;
        let LogicalTy::Perm {
            name: child,
            indices: args,
        } = d
        else {
            return None;
        };
        if indices.len() != self.indices.len()
            || d.any_var(st, &|x| self.fields.iter().any(|(f, _)| x == f))
        {
            return None;
        }
        let mut subst: Vec<_> = self
            .indices
            .iter()
            .zip(indices)
            .map(|((x, _), &v)| (x.clone(), v))
            .collect();
        subst.extend(
            self.values
                .iter()
                .map(|(x, _)| (x.clone(), mk::field(st, snap, x))),
        );
        let ty = d.subst(st, &subst);
        if child == "Deed" {
            return record(child)
                .is_none()
                .then(|| (ty, c(st, "PUnit.unit", &[1])));
        }
        // A child record's snapshot must be linked to the owned child
        // by an actual checked field of this parent. Inspect the original
        // binders before substitution so a sibling cannot witness the loan.
        let inner = record(child)?;
        if inner.indices.len() != args.len() {
            return None;
        }
        let shape = record_shape(st, inner, args);
        let shape = mk::shape_ty(st, shape);
        let held = mk::var(st, field);
        let (saved, _) = self.values.iter().find(|(x, t)| {
            if *t != shape {
                return false;
            }
            let value = mk::var(st, x);
            let link = LogicalTy::Ty {
                r#type: eq(st, shape, held, value),
            };
            self.fields.iter().any(|(_, f)| f == &link)
        })?;
        Some((ty, mk::field(st, snap, saved)))
    }
}

impl PermRecord {
    /// Data and the proof fields depending only on that data and the
    /// indices. A dependency on an owned field or another proof requires
    /// opening the permission. Close sibling names before substituting
    /// caller indices to keep equally named caller variables free.
    pub fn snapshot_fields(&self, st: &Store) -> Vec<(String, super::ShapeTree)> {
        use super::tree::{proof_shape, tree};
        let mut fields: Vec<_> = self
            .values
            .iter()
            .map(|(name, t)| {
                (
                    name.clone(),
                    super::ShapeTree::Scalar {
                        r#type: Box::new(tree(st, *t)),
                    },
                )
            })
            .collect();
        let data = fields.len();
        for (name, ty) in &self.fields {
            if let LogicalTy::Ty { r#type } = ty
                && !ty.any_var(st, &|x| self.fields.iter().any(|(f, _)| x == f))
                && let Some(proof) = proof_shape(&fields[..data], &tree(st, *r#type))
            {
                fields.push((name.clone(), proof));
            }
        }
        fields
    }
}

fn record_shape(st: &mut Store, r: &PermRecord, indices: &[Tm]) -> Shape {
    let s: Vec<_> = r
        .indices
        .iter()
        .map(|e| e.0.clone())
        .zip(indices.iter().copied())
        .collect();
    let fields: Vec<_> = r
        .snapshot_fields(st)
        .into_iter()
        .map(|(f, ty)| {
            let shape = super::tree::shape_id(st, &ty);
            (f, shape.subst(st, &s))
        })
        .collect();
    mk::record_shape(st, &r.name, &fields)
}

/// An erased function's signature with no runtime parameters and the
/// result `()`.
fn erased_sig(
    generic: Vec<(String, LogicalTy)>,
    needs: Vec<NeedsParam>,
    gives: Vec<(String, LogicalTy)>,
) -> super::FnSig {
    super::FnSig {
        type_params: vec![],
        generic,
        params: vec![],
        needs,
        ret: super::FnResult::Owned {
            ty: Ty::Tuple { elems: vec![] },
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
    }
}

/// The two erased functions a permission record's declaration gives
/// (`fn.erase.generated`).
pub(super) fn record_fns(st: &mut Store, r: &PermRecord) -> Vec<(String, super::FnSig)> {
    let indices: Vec<Tm> = r.indices.iter().map(|e| mk::var(st, &e.0)).collect();
    let shape = record_shape(st, r, &indices);
    let ty = LogicalTy::Perm {
        name: r.name.clone(),
        indices: indices.clone(),
    };
    let rv = mk::var(st, "r");
    let from_snapshot: Vec<(String, Tm)> = r
        .values
        .iter()
        .map(|e| (e.0.clone(), mk::field(st, rv, &e.0)))
        .collect();
    let generic: Vec<(String, LogicalTy)> = r
        .indices
        .iter()
        .map(|e| (e.0.clone(), LogicalTy::Ty { r#type: e.1 }))
        .collect();
    let term = |name: &str, ty: LogicalTy| NeedsParam {
        name: name.into(),
        mode: Mode::Val,
        ty,
        perm: false,
        after: None,
    };
    let perm = |name: &str, ty: LogicalTy| NeedsParam {
        name: name.into(),
        mode: Mode::Val,
        ty,
        perm: true,
        after: None,
    };
    let ShapeView::Record { fields, .. } = st.shape_view(shape) else {
        unreachable!()
    };
    let values: Vec<Tm> = mk::parts_named(st, fields)
        .into_iter()
        .map(|(name, _)| mk::var(st, &name))
        .collect();
    let snapshot = mk::record(st, shape, &values);
    let shape_ty = mk::shape_ty(st, shape);
    let eq_ty = c(st, "Eq", &[1]);
    let is = apps(st, eq_ty, [shape_ty, rv, snapshot]);
    let opened: Vec<(String, LogicalTy)> = r
        .fields
        .iter()
        .map(|e| (e.0.clone(), e.1.subst(st, &from_snapshot)))
        .collect();
    vec![
        (
            format!("{}::new", r.name),
            erased_sig(
                generic.clone(),
                r.values
                    .iter()
                    .map(|e| term(&e.0, LogicalTy::Ty { r#type: e.1 }))
                    .chain(r.fields.iter().map(|(name, ty)| match ty {
                        LogicalTy::Ty { .. } => term(name, ty.clone()),
                        _ => perm(name, ty.clone()),
                    }))
                    .collect(),
                vec![
                    ("r".into(), ty.clone()),
                    ("is".into(), LogicalTy::Ty { r#type: is }),
                ],
            ),
        ),
        (
            format!("{}::open", r.name),
            erased_sig(generic, vec![perm("r", ty)], opened),
        ),
    ]
}

// ---------------------------------------------------------------------------
// Lowering to the kernel

/// What lowering reads besides the term: the store the term is in, the
/// program's inductive types, the logical context, and the names of the
/// binders the term is under, outermost first.
struct Lo<'a> {
    st: &'a Store,
    inds: &'a LayeredVec<Inductive>,
    l: &'a [(String, LogicalTy)],
    names: &'a [String],
    /// A record shape's field types and pair families at a binder depth,
    /// built once per lowering: a term reads many fields of one shape.
    products: RefCell<Products>,
}

/// [`Lo::products`]: by the fields' shapes, the record's name and the
/// binder depth.
type Products = std::collections::HashMap<(Vec<Shape>, String, usize, u32), Rc<Product>>;

/// A record shape's product at a binder depth: its field types, the
/// family of each pair ([`runtime_model::families`]) and its unit value.
struct Product {
    types: Vec<Term>,
    families: Vec<Term>,
    unit: Term,
}

pub(super) fn var_index(names: &[String], depth: u32, x: &str) -> Result<u32, String> {
    match names.iter().rev().position(|n| n == x) {
        Some(i) => Ok(i as u32 + depth),
        None => Err(format!("no logical variable {x} in scope")),
    }
}

fn origin(name: &str) -> ModelOrigin {
    ModelOrigin {
        name: name.to_string(),
        arguments: vec![],
    }
}

/// A closed term of the logic as a term of the proof kernel: the type or
/// value of a definition.
pub fn lower_closed(st: &Store, t: Tm) -> Result<Term, String> {
    lower(st, &LayeredVec::new(), &[], &[], &[], t)
}

/// A term under binders named `names`, outermost first: a variable named
/// by one of them is that binder's index.
pub fn lower_under(st: &Store, names: &[String], t: Tm) -> Result<Term, String> {
    lower(st, &LayeredVec::new(), &[], names, &[], t)
}

/// [`Telescope::ids`].
type Ids = std::collections::HashMap<Tm, Id>;

impl runtime_model::Apply for CheckedLogicEnv {
    type Value = Id;

    fn apply<const N: usize>(&mut self, head: Term, args: [Id; N]) -> Result<Id, String> {
        let f = self.input_here(&head)?;
        Ok(args.into_iter().fold(f, |f, a| self.app_here(f, a)))
    }
}

/// `t` lowered and interned under the kept telescope, once per telescope.
fn interned(
    ids: &mut Ids,
    env: &mut CheckedLogicEnv,
    inds: &LayeredVec<Inductive>,
    l: &[(String, LogicalTy)],
    names: &[String],
    t: Tm,
) -> Result<Id, String> {
    interned_under(ids, env, inds, l, names, &[], t)
}

/// Lower a new binder in the surrounding scope. As in the tree path,
/// an unrepresented domain binds no name, and an unrepresented definition
/// contributes only its domain. A kernel input error must still fail.
/// Retry tree lowering only on error to distinguish these cases.
fn telescope_entry(
    env: &mut CheckedLogicEnv,
    inds: &LayeredVec<Inductive>,
    l: &[(String, LogicalTy)],
    names: &[String],
    a: &LogicalTy,
) -> Result<Option<(Id, Option<Id>)>, String> {
    let mut ids = Ids::new();
    let mut term = |env: &mut CheckedLogicEnv, t: Tm| -> Result<Option<Id>, String> {
        match interned(&mut ids, env, inds, l, names, t) {
            Ok(id) => Ok(Some(id)),
            Err(_) => lower(env.store(), inds, l, names, &[], t)
                .ok()
                .map(|tree| env.input_here(&tree))
                .transpose(),
        }
    };
    let mut ty = a;
    while let LogicalTy::Defined { r#type, .. } = ty {
        ty = r#type;
    }
    let domain = match ty {
        LogicalTy::Ty { r#type } => term(env, *r#type)?,
        _ => lower_ty(env.store(), inds, l, names, &[], ty)
            .ok()
            .map(|tree| env.input_here(&tree))
            .transpose()?,
    };
    let Some(domain) = domain else {
        return Ok(None);
    };
    let value = match a {
        LogicalTy::Defined { value, .. } => term(env, *value)?,
        _ => None,
    };
    Ok(Some((domain, value)))
}

fn interned_under(
    ids: &mut Ids,
    env: &mut CheckedLogicEnv,
    inds: &LayeredVec<Inductive>,
    l: &[(String, LogicalTy)],
    names: &[String],
    bound: &[Option<Shape>],
    t: Tm,
) -> Result<Id, String> {
    if let Some(&id) = ids.get(&t) {
        return Ok(id);
    }
    // Share the subterms of updates instead of copying an expanded
    // record at every projection. This cache belongs to one telescope.
    // Each lambda body has a fresh cache since even the same Tm can
    // have a different meaning under a different binder.
    let st = env.store();
    let lo = Lo {
        st,
        inds,
        l,
        names,
        products: RefCell::default(),
    };
    let part = |ids: &mut Ids, env: &mut CheckedLogicEnv, t| {
        interned_under(ids, env, inds, l, names, bound, t)
    };
    // In a dependent product, earlier projections also occur in the
    // types of later fields. Always share the input between these uses.
    let record = match st.tm_view(t) {
        View::Record { s, .. } => Some((s, 0)),
        View::Field { t, .. } | View::SetField { t, .. } => Some(lo.shape_of(bound, t)?),
        _ => None,
    };
    if let Some((s, depth)) = record
        && let ShapeView::Family { predicate } = st.shape_view(s)
        && let View::Field { t: inner, f } = st.tm_view(t)
        && let View::Field { t: owner, .. } = st.tm_view(inner)
    {
        // Keep a single node for the owner, even if its current value
        // is a large update. Expanding it into every preceding projection
        // duplicates both the data and the types of the later fields.
        let (parent, k) = lo.shape_of(bound, owner)?;
        let (name, fields) = lo
            .record(parent)
            .ok_or("a dependent snapshot outside its record")?;
        let parts = lo
            .components(bound, k, &fields)?
            .ok_or("a missing snapshot family")?;
        let (tail, _) = runtime_model::marker(&origin(&name))?;
        let (projector, indices) =
            lo.family_projector(bound, depth, inner, lo.name(f), predicate)?;
        let old = part(ids, env, owner)?;
        let mut id = env.input_here(&projector)?;
        for i in indices {
            let arg = dependent::project(env, &parts, &tail, old, i)?;
            id = env.app_here(id, arg);
        }
        let value = part(ids, env, inner)?;
        let id = env.app_here(id, value);
        ids.insert(t, id);
        return Ok(id);
    }
    if let Some((s, depth)) = record
        && lo.dependent_record(s)
        && let Some((name, fields)) = lo.record(s)
        && let Some(parts) = lo.components(bound, depth, &fields)?
    {
        let (tail, unit) = runtime_model::marker(&origin(&name))?;
        let index = |f| {
            fields
                .iter()
                .position(|e| e.0 == lo.name(f))
                .ok_or_else(|| format!("no field {}", lo.name(f)))
        };
        let id = match st.tm_view(t) {
            View::Record { values, .. } => {
                let values = st
                    .tms_items(values)
                    .into_iter()
                    .map(|v| part(ids, env, v))
                    .collect::<Result<Vec<_>, _>>()?;
                dependent::value(env, &parts, &tail, &values, unit)?
            }
            View::Field { t, f } => {
                let i = index(f)?;
                let old = part(ids, env, t)?;
                dependent::project(env, &parts, &tail, old, i)?
            }
            View::SetField { t, f, v } => {
                let i = index(f)?;
                let values = (0..fields.len())
                    .map(|j| {
                        if i == j {
                            part(ids, env, v)
                        } else {
                            let old = part(ids, env, t)?;
                            dependent::project(env, &parts, &tail, old, j)
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                dependent::value(env, &parts, &tail, &values, unit)?
            }
            _ => unreachable!("a record operation"),
        };
        ids.insert(t, id);
        return Ok(id);
    }
    let id = match st.tm_view(t) {
        View::App { f, a } if st.info(t.0).has_core() => {
            let f = part(ids, env, f)?;
            let a = part(ids, env, a)?;
            env.app_here(f, a)
        }
        View::Lam { domain, body } if st.info(t.0).has_core() => {
            let mut inner = bound.to_vec();
            inner.push(match st.tm_view(domain) {
                View::ShapeTy { s } => Some(s),
                _ => None,
            });
            let domain = part(ids, env, domain)?;
            let body = interned_under(&mut Ids::new(), env, inds, l, names, &inner, body)?;
            env.lam_here(domain, body)
        }
        View::Record { s, values } => {
            let Some((name, fields)) = lo.record(s) else {
                return Err("a struct value of a type that is not a struct".into());
            };
            let p = lo.product_of(bound, 0, &name, &fields)?;
            let values = st
                .tms_items(values)
                .into_iter()
                .map(|v| part(ids, env, v))
                .collect::<Result<Vec<_>, String>>()?;
            runtime_model::product_with(env, &p.types, &p.families, &values, p.unit.clone())?
        }
        View::Field { t: inner, f } => {
            let (p, i) = lo.field_product(bound, inner, lo.name(f))?;
            let inner = part(ids, env, inner)?;
            runtime_model::project_with(env, &p.types, &p.families, inner, i)?
        }
        View::SetField { t: inner, f, v } => {
            let (p, projections) = lo.update_product(bound, inner, lo.name(f))?;
            // In a single-field record the old value does not occur in
            // the model's constructor. Only lower it if a field uses it.
            let values = projections
                .into_iter()
                .map(|index| {
                    if let Some(i) = index {
                        let old = part(ids, env, inner)?;
                        runtime_model::project_with(env, &p.types, &p.families, old, i)
                    } else {
                        part(ids, env, v)
                    }
                })
                .collect::<Result<Vec<_>, String>>()?;
            runtime_model::product_with(env, &p.types, &p.families, &values, p.unit.clone())?
        }
        View::Cases { s, t, r, arms } => {
            let payloads = lo.case_payloads(bound, s)?;
            let arms = lo.tms(bound, &st.tms_items(arms))?;
            let r = lo.tm(bound, r)?;
            let value = part(ids, env, t)?;
            runtime_model::cases_with(env, &payloads, &r, &arms, value)?
        }
        View::Model { t: inner, r } if lo.tuple_model(r).is_none() => {
            let (s, k) = lo.shape_of(bound, inner)?;
            let shape = lo.lowered_at(bound, k, s)?;
            let r = lo.tm(bound, r)?;
            match &shape.kind {
                LoweredKind::Enum { variants } => {
                    let value = part(ids, env, inner)?;
                    enum_model_with(env, inds, variants, value, &r)?
                }
                _ => env.input_here(&model_term(inds, &shape, lo.tm(bound, inner)?, &r)?)?,
            }
        }
        _ => env.input_here(&lo.tm(bound, t)?)?,
    };
    ids.insert(t, id);
    Ok(id)
}

pub(super) fn lower(
    st: &Store,
    inds: &LayeredVec<Inductive>,
    l: &[(String, LogicalTy)],
    names: &[String],
    bound: &[Option<Shape>],
    t: Tm,
) -> Result<Term, String> {
    Lo {
        st,
        inds,
        l,
        names,
        products: RefCell::default(),
    }
    .tm(bound, t)
}

fn lower_ty(
    st: &Store,
    inds: &LayeredVec<Inductive>,
    l: &[(String, LogicalTy)],
    names: &[String],
    bound: &[Option<Shape>],
    a: &LogicalTy,
) -> Result<Term, String> {
    Lo {
        st,
        inds,
        l,
        names,
        products: RefCell::default(),
    }
    .ty(bound, a)
}

impl Lo<'_> {
    fn name(&self, s: Sym) -> &str {
        self.st.name(s)
    }

    /// The fields of a record shape, by name; `None` for another shape.
    fn record(&self, s: Shape) -> Option<(String, Vec<(String, Shape)>)> {
        match self.st.shape_view(s) {
            ShapeView::Record { name, fields } => Some((
                self.name(name).to_string(),
                mk::parts_named(self.st, fields),
            )),
            _ => None,
        }
    }

    /// The shape of a term that names a struct value, read from the
    /// context.
    /// With the shape, the number of binders between where it was written
    /// and here: a binder's domain was written under the binders outside
    /// it, so the shape of the variable `i` is `i + 1` binders out.
    fn shape_of(&self, bound: &[Option<Shape>], t: Tm) -> Result<(Shape, u32), String> {
        match self.st.tm_view(t) {
            View::Bound { i } => (i as usize)
                .checked_add(1)
                .and_then(|j| bound.len().checked_sub(j))
                .and_then(|j| bound[j])
                .map(|s| {
                    // A proof family binds a saved logical snapshot as a
                    // scalar whose declared type carries its own shape.
                    let shape = if let ShapeView::Scalar { r#type } = self.st.shape_view(s)
                        && let View::ShapeTy { s: inner } = self.st.tm_view(r#type)
                    {
                        inner
                    } else {
                        s
                    };
                    (shape, i + 1)
                })
                .ok_or_else(|| {
                    "a bound variable that is not a described runtime value".to_string()
                }),
            View::Var { x } => {
                let x = self.name(x);
                lookup(self.l, x)
                    .and_then(|ty| match ty {
                        LogicalTy::Ty { r#type } => match self.st.tm_view(*r#type) {
                            View::ShapeTy { s } => Some(s),
                            _ => None,
                        },
                        _ => ty.shape(),
                    })
                    .map(|s| (s, 0))
                    .ok_or_else(|| format!("{x} is not a described runtime value"))
            }
            View::Field { t, f } => {
                let f = self.name(f);
                let (s, k) = self.shape_of(bound, t)?;
                let Some((_, fields)) = self.record(s) else {
                    return Err(format!("a field {f} of a value that is not a struct"));
                };
                let &s = lookup(&fields, f).ok_or_else(|| format!("no field {f}"))?;
                // A saved record snapshot is a logical value field.
                // Retain its declared shape through call substitution.
                if let ShapeView::Scalar { r#type } = self.st.shape_view(s)
                    && let View::ShapeTy { s: inner } = self.st.tm_view(r#type)
                {
                    return Ok((inner, k));
                }
                Ok((s, k))
            }
            View::SetField { t, .. } => self.shape_of(bound, t),
            // List.get E xs i h returns an E. The element type is
            // already under these binders. The proof kernel still checks
            // all four arguments, including the bounds proof.
            View::App { .. } => {
                let (head, args) = mk::spine(self.st, t);
                if let View::Const { name, levels } = self.st.tm_view(head)
                    && self.name(name) == "List.get"
                    && self.st.items(levels).is_empty()
                    && let [element, _, _, _] = args.as_slice()
                    && let View::ShapeTy { s } = self.st.tm_view(*element)
                {
                    Ok((s, 0))
                } else {
                    Err("the type of this term is not a struct's snapshot type".into())
                }
            }
            View::Record { s, .. } | View::Variant { s, .. } => Ok((s, 0)),
            _ => Err("the type of this term is not a struct's snapshot type".into()),
        }
    }

    fn tms(&self, bound: &[Option<Shape>], ts: &[Tm]) -> Result<Vec<Term>, String> {
        ts.iter().map(|t| self.tm(bound, *t)).collect()
    }

    fn shapes(
        &self,
        bound: &[Option<Shape>],
        k: u32,
        fields: &[(String, Shape)],
    ) -> Result<Vec<Term>, String> {
        fields
            .iter()
            .map(|e| self.shape_at(bound, k, e.1))
            .collect()
    }

    /// The binders outside the last `k`.
    fn outer(bound: &[Option<Shape>], k: u32) -> Result<&[Option<Shape>], String> {
        bound
            .len()
            .checked_sub(k as usize)
            .map(|n| &bound[..n])
            .ok_or_else(|| "a shape written outside the term".to_string())
    }

    /// `s`, written `k` binders out, as a type here.
    fn shape_at(&self, bound: &[Option<Shape>], k: u32, s: Shape) -> Result<Term, String> {
        let t = self.shape(Self::outer(bound, k)?, s)?;
        runtime_model::shift(&t, k, 0)
    }

    /// `s`, written `k` binders out, with its kernel types here.
    fn lowered_at(&self, bound: &[Option<Shape>], k: u32, s: Shape) -> Result<Lowered, String> {
        self.lowered(Self::outer(bound, k)?, s)?.shift(k)
    }

    fn dependent_record(&self, s: Shape) -> bool {
        let ShapeView::Record { fields, .. } = self.st.shape_view(s) else {
            return false;
        };
        self.st.parts_items(fields).iter().any(|(_, s)| {
            matches!(
                self.st.shape_view(*s),
                ShapeView::Proof { .. } | ShapeView::Family { .. }
            )
        })
    }

    fn components(
        &self,
        bound: &[Option<Shape>],
        k: u32,
        fields: &[(String, Shape)],
    ) -> Result<Option<Vec<dependent::Component>>, String> {
        if !fields.iter().any(|(_, s)| {
            matches!(
                self.st.shape_view(*s),
                ShapeView::Proof { .. } | ShapeView::Family { .. }
            )
        }) {
            return Ok(None);
        }
        let outer = Self::outer(bound, k)?;
        fields
            .iter()
            .map(|(_, s)| match self.st.shape_view(*s) {
                ShapeView::Family { predicate } => Ok(dependent::Component::Family(
                    runtime_model::shift(&self.tm(outer, predicate)?, k, 0)?,
                )),
                ShapeView::Proof { predicate } => Ok(dependent::Component::Proof(
                    runtime_model::shift(&self.tm(outer, predicate)?, k, 0)?,
                )),
                _ => Ok(dependent::Component::Data(self.shape_at(bound, k, *s)?)),
            })
            .collect::<Result<Vec<_>, _>>()
            .map(Some)
    }

    fn field_product(
        &self,
        bound: &[Option<Shape>],
        inner: Tm,
        f: &str,
    ) -> Result<(Rc<Product>, usize), String> {
        let (s, k) = self.shape_of(bound, inner)?;
        let Some((name, fields)) = self.record(s) else {
            return Err(format!("a field {f} of a value that is not a struct"));
        };
        let i = fields
            .iter()
            .position(|e| e.0 == f)
            .ok_or_else(|| format!("no field {f}"))?;
        Ok((self.product_of(bound, k, &name, &fields)?, i))
    }

    /// Project under the same binders as the snapshot family, then
    /// apply the resulting function to the preceding data of this owner.
    /// The kernel checks the application, including the record argument.
    fn family_projector(
        &self,
        bound: &[Option<Shape>],
        k: u32,
        inner: Tm,
        field: &str,
        mut ty: Tm,
    ) -> Result<(Term, Vec<usize>), String> {
        let View::Field { t: owner, f } = self.st.tm_view(inner) else {
            return Err("a dependent snapshot outside its owner".into());
        };
        let (parent, _) = self.shape_of(bound, owner)?;
        let (_, fields) = self
            .record(parent)
            .ok_or("a dependent snapshot outside its record")?;
        let mut under = Self::outer(bound, k)?.to_vec();
        let mut args = Vec::new();
        let mut domains = Vec::new();
        for (i, (name, shape)) in fields.into_iter().enumerate() {
            if name == self.name(f) {
                break;
            }
            if matches!(
                self.st.shape_view(shape),
                ShapeView::Proof { .. } | ShapeView::Family { .. }
            ) {
                continue;
            }
            let View::Lam { domain, body } = self.st.tm_view(ty) else {
                return Err("a dependent snapshot with the wrong arity".into());
            };
            domains.push(self.tm(&under, domain)?);
            under.push(match self.st.tm_view(domain) {
                View::ShapeTy { s } => Some(s),
                _ => None,
            });
            ty = body;
            args.push(i);
        }
        let View::ShapeTy { s } = self.st.tm_view(ty) else {
            return Err("a dependent snapshot without a record type".into());
        };
        let (name, fields) = self
            .record(s)
            .ok_or("a dependent snapshot without a record type")?;
        let i = fields
            .iter()
            .position(|e| e.0 == field)
            .ok_or_else(|| format!("no field {field}"))?;
        domains.push(self.shape(&under, s)?);
        under.push(Some(s));
        let value = Term::Bound { index: 0 };
        let mut body = if let Some(parts) = self.components(&under, 1, &fields)? {
            let (tail, _) = runtime_model::marker(&origin(&name))?;
            dependent::project(&mut (), &parts, &tail, value, i)?
        } else {
            let p = self.product_of(&under, 1, &name, &fields)?;
            runtime_model::project_at(&p.types, &p.families, value, i)?
        };
        for domain in domains.into_iter().rev() {
            body = Term::Lam {
                domain: Box::new(domain),
                body: Box::new(body),
            };
        }
        Ok((runtime_model::shift(&body, k, 0)?, args))
    }

    fn field(&self, bound: &[Option<Shape>], inner: Tm, f: &str) -> Result<Term, String> {
        let (s, k) = self.shape_of(bound, inner)?;
        if let ShapeView::Family { predicate } = self.st.shape_view(s) {
            let (projector, indices) = self.family_projector(bound, k, inner, f, predicate)?;
            let View::Field { t: owner, .. } = self.st.tm_view(inner) else {
                return Err("a dependent snapshot outside its owner".into());
            };
            let (parent, _) = self.shape_of(bound, owner)?;
            let (_, fields) = self
                .record(parent)
                .ok_or("a dependent snapshot outside its record")?;
            let mut args = Vec::new();
            for i in indices {
                args.push(self.field(bound, owner, &fields[i].0)?);
            }
            args.push(self.tm(bound, inner)?);
            return Ok(kapps(projector, args));
        }
        if self.dependent_record(s)
            && let Some((name, fields)) = self.record(s)
            && let Some(parts) = self.components(bound, k, &fields)?
        {
            let i = fields
                .iter()
                .position(|e| e.0 == f)
                .ok_or_else(|| format!("no field {f}"))?;
            let (tail, _) = runtime_model::marker(&origin(&name))?;
            return dependent::project(&mut (), &parts, &tail, self.tm(bound, inner)?, i);
        }
        let (product, i) = self.field_product(bound, inner, f)?;
        runtime_model::project_at(&product.types, &product.families, self.tm(bound, inner)?, i)
    }

    /// Each unchanged field is projected by name, exactly as in `tm`.
    fn update_product(
        &self,
        bound: &[Option<Shape>],
        inner: Tm,
        f: &str,
    ) -> Result<(Rc<Product>, Vec<Option<usize>>), String> {
        let (s, k) = self.shape_of(bound, inner)?;
        let Some((name, fields)) = self.record(s) else {
            return Err(format!("a field {f} of a value that is not a struct"));
        };
        if !fields.iter().any(|e| e.0 == f) {
            return Err(format!("no field {f}"));
        }
        let projections = fields
            .iter()
            .map(|(field, _)| {
                if field == f {
                    None
                } else {
                    fields.iter().position(|e| &e.0 == field)
                }
            })
            .collect();
        Ok((self.product_of(bound, k, &name, &fields)?, projections))
    }

    fn case_payloads(&self, bound: &[Option<Shape>], s: Shape) -> Result<Vec<Vec<Term>>, String> {
        let ShapeView::Enum { variants, .. } = self.st.shape_view(s) else {
            return Err("a case analysis of a value that is not an enum".into());
        };
        mk::parts_named(self.st, variants)
            .iter()
            .map(|e| self.payload_types(bound, e.1))
            .collect()
    }

    /// The struct value of shape `name { fields }`, written `k` binders
    /// out, with `values`, lowered.
    fn product(
        &self,
        bound: &[Option<Shape>],
        k: u32,
        name: &str,
        fields: &[(String, Shape)],
        values: &[Term],
    ) -> Result<Term, String> {
        if let Some(parts) = self.components(bound, k, fields)? {
            let (tail, unit) = runtime_model::marker(&origin(name))?;
            return dependent::value(&mut (), &parts, &tail, values, unit);
        }
        let p = self.product_of(bound, k, name, fields)?;
        runtime_model::product_value_at(&p.types, &p.families, values, p.unit.clone())
    }

    /// The product of a record shape's fields, built once per lowering.
    fn product_of(
        &self,
        bound: &[Option<Shape>],
        k: u32,
        name: &str,
        fields: &[(String, Shape)],
    ) -> Result<Rc<Product>, String> {
        let key = (
            fields.iter().map(|f| f.1).collect::<Vec<_>>(),
            name.to_string(),
            bound.len(),
            k,
        );
        if let Some(p) = self.products.borrow().get(&key) {
            return Ok(Rc::clone(p));
        }
        let types = self.shapes(bound, k, fields)?;
        let (tail, unit) = runtime_model::marker(&origin(name))?;
        let families = runtime_model::families(&types, &tail)?;
        let p = Rc::new(Product {
            types,
            families,
            unit,
        });
        self.products.borrow_mut().insert(key, Rc::clone(&p));
        Ok(p)
    }

    fn tm(&self, bound: &[Option<Shape>], t: Tm) -> Result<Term, String> {
        let st = self.st;
        // a kernel term with no variable is its own lowering
        let info = st.info(t.0);
        if !info.has_var()
            && !info.has_core()
            && let Some(k) = crate::proof_kernel::stored::unfold(st, t.0)
        {
            return Ok(k);
        }
        let lo = |t: Tm| self.tm(bound, t).map(Box::new);
        // Under a binder, the binder's domain is known for its snapshot
        // shape.
        let under = |domain: Tm, t: Tm| {
            let mut inner = bound.to_vec();
            inner.push(match st.tm_view(domain) {
                View::ShapeTy { s } => Some(s),
                _ => None,
            });
            self.tm(&inner, t).map(Box::new)
        };
        Ok(match st.tm_view(t) {
            View::Var { x } => Term::Bound {
                index: var_index(self.names, bound.len() as u32, self.name(x))?,
            },
            View::Bound { i } => Term::Bound { index: i },
            View::Sort { u } => Term::Sort { level: u },
            View::Const { name, levels } => kc(self.name(name), &st.items(levels)),
            View::App { f, a } => Term::App {
                r#fn: lo(f)?,
                arg: lo(a)?,
            },
            View::Lam { domain, body } => Term::Lam {
                domain: lo(domain)?,
                body: under(domain, body)?,
            },
            View::Pi { domain, body } => Term::Pi {
                domain: lo(domain)?,
                body: under(domain, body)?,
            },
            View::LetE { ty, value, body } => Term::LetE {
                r#type: lo(ty)?,
                value: lo(value)?,
                body: under(ty, body)?,
            },
            View::Nat { n } => Term::Nat {
                value: self.name(n).to_string(),
            },
            View::Field { t: inner, f } => self.field(bound, inner, self.name(f))?,
            View::SetField { t: inner, f, v } => {
                let f = self.name(f);
                let (s, k) = self.shape_of(bound, inner)?;
                let Some((name, fields)) = self.record(s) else {
                    return Err(format!("a field {f} of a value that is not a struct"));
                };
                if !fields.iter().any(|e| e.0 == f) {
                    return Err(format!("no field {f}"));
                }
                let values = fields
                    .iter()
                    .map(|e| {
                        if e.0 == f {
                            self.tm(bound, v)
                        } else {
                            self.field(bound, inner, &e.0)
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                self.product(bound, k, &name, &fields, &values)?
            }
            View::Record { s, values } => {
                let Some((name, fields)) = self.record(s) else {
                    return Err("a struct value of a type that is not a struct".into());
                };
                let values = self.tms(bound, &st.tms_items(values))?;
                self.product(bound, 0, &name, &fields, &values)?
            }
            View::Variant { s, v, values } => {
                let ShapeView::Enum { variants, .. } = st.shape_view(s) else {
                    return Err("an enum value of a type that is not an enum".into());
                };
                let v = self.name(v);
                let variants = mk::parts_named(st, variants);
                let i = variants
                    .iter()
                    .position(|e| e.0 == v)
                    .ok_or_else(|| format!("no variant {v}"))?;
                let payloads = variants
                    .iter()
                    .map(|e| self.payload_types(bound, e.1))
                    .collect::<Result<Vec<_>, _>>()?;
                let values = self.tms(bound, &st.tms_items(values))?;
                runtime_model::enum_payload_value(&payloads, i, &values)?
            }
            View::IsBool { t: inner, value } => kapps(
                kc("Eq", &[1]),
                [
                    kc("Bool", &[]),
                    self.tm(bound, inner)?,
                    kc(if value { "Bool.true" } else { "Bool.false" }, &[]),
                ],
            ),
            View::ShapeTy { s } => self.shape(bound, s)?,
            View::Cases { s, t, r, arms } => {
                let payloads = self.case_payloads(bound, s)?;
                let arms = self.tms(bound, &st.tms_items(arms))?;
                runtime_model::enum_cases(
                    &payloads,
                    &self.tm(bound, r)?,
                    &arms,
                    self.tm(bound, t)?,
                )?
            }
            View::Model { t: inner, r } => match self.tuple_model(r) {
                // a tuple's model (`model_of_ty`): the tuple of its
                // components' models, a component whose model type is its
                // snapshot type kept as it is
                Some(fields) => {
                    let (s, k) = self.shape_of(bound, inner)?;
                    let Some((_, sources)) = self.record(s) else {
                        return Err("the model of a tuple of a value that is not a tuple".into());
                    };
                    if sources.len() != fields.len() {
                        return Err("the model of a tuple with another number of components".into());
                    }
                    let mut values = Vec::with_capacity(fields.len());
                    for ((f, r), (_, source)) in fields.iter().zip(&sources) {
                        let ShapeView::Scalar { r#type } = st.shape_view(*r) else {
                            return Err("a tuple model component that is not a type".into());
                        };
                        let field = self.field(bound, inner, f)?;
                        let model = self.tm(bound, r#type)?;
                        values.push(if self.shape_at(bound, k, *source)? == model {
                            field
                        } else {
                            let x = self.lowered_at(bound, k, *source)?;
                            model_term(self.inds, &x, field, &model)?
                        });
                    }
                    self.product(bound, 0, "()", &fields, &values)?
                }
                None => {
                    let (s, k) = self.shape_of(bound, inner)?;
                    let shape = self.lowered_at(bound, k, s)?;
                    let value = self.tm(bound, inner)?;
                    model_term(self.inds, &shape, value, &self.tm(bound, r)?)?
                }
            },
            View::Unrepresented { what } => {
                return Err(format!(
                    "{} is not represented in the kernel logic",
                    self.name(what)
                ));
            }
            View::Hole { .. } => return Err("a proof is left to find".to_string()),
            View::Now { x, .. } => {
                return Err(format!(
                    "the value of {} here is left to fill in",
                    self.name(x)
                ));
            }
        })
    }

    /// The fields of `r` where it is the type of a tuple's models.
    fn tuple_model(&self, r: Tm) -> Option<Vec<(String, Shape)>> {
        let View::ShapeTy { s } = self.st.tm_view(r) else {
            return None;
        };
        let (name, fields) = self.record(s)?;
        (name == "()").then_some(fields)
    }

    fn shape(&self, bound: &[Option<Shape>], s: Shape) -> Result<Term, String> {
        match self.st.shape_view(s) {
            ShapeView::Scalar { r#type } => self.tm(bound, r#type),
            ShapeView::Family { .. } => Err("a dependent snapshot outside its record".into()),
            ShapeView::Proof { .. } => Err("a proof field outside its record".into()),
            ShapeView::Record { name, fields } => {
                let fs = mk::parts_named(self.st, fields);
                if let Some(parts) = self.components(bound, 0, &fs)? {
                    let (tail, _) = runtime_model::marker(&origin(self.name(name)))?;
                    return dependent::ty(&parts, &tail);
                }
                let types = self.shapes(bound, 0, &fs)?;
                runtime_model::product_type(
                    &types,
                    runtime_model::marker(&origin(self.name(name)))?.0,
                )
            }
            ShapeView::Enum { variants, .. } => {
                let payloads = mk::parts_named(self.st, variants)
                    .iter()
                    .map(|e| self.payload_types(bound, e.1))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(runtime_model::enum_payload_type(&payloads)?)
            }
        }
    }

    fn lowered_scalar(&self, bound: &[Option<Shape>], t: Tm) -> Result<Lowered, String> {
        let st = self.st;
        // A substituted record or enum retains its shape inside the
        // scalar slot for the original parameter.
        if let View::ShapeTy { s } = st.tm_view(t) {
            return self.lowered(bound, s);
        }
        let ty = self.tm(bound, t)?;
        let (head, args) = mk::spine(st, t);
        if let View::Const { name, levels } = st.tm_view(head)
            && self.name(name) == "PSigma"
            && st.items(levels) == [1, 0]
            && let [list, range] = args.as_slice()
            && let View::App { f, a } = st.tm_view(*list)
            && let View::Const { name, levels } = st.tm_view(f)
            && self.name(name) == "List"
            && st.items(levels).is_empty()
        {
            return Ok(Lowered {
                ty,
                kind: LoweredKind::Sequence {
                    elem: Box::new(self.lowered_scalar(bound, a)?),
                    range: self.tm(bound, *range)?,
                },
            });
        }
        let model_of = match st.tm_view(t) {
            View::Var { x } if self.names.contains(&model_fn_name(self.name(x))) => {
                Some(Term::Bound {
                    index: var_index(self.names, bound.len() as u32, &model_fn_name(self.name(x)))?,
                })
            }
            _ => None,
        };
        Ok(Lowered {
            ty,
            kind: LoweredKind::Scalar { model_of },
        })
    }

    fn lowered(&self, bound: &[Option<Shape>], s: Shape) -> Result<Lowered, String> {
        let st = self.st;
        let all = |fields: &[(String, Shape)]| {
            fields
                .iter()
                .map(|e| self.lowered(bound, e.1))
                .collect::<Result<Vec<_>, _>>()
        };
        let kind = match st.shape_view(s) {
            ShapeView::Family { .. } => {
                return Err("a dependent snapshot has no independent data model".into());
            }
            ShapeView::Proof { .. } => {
                return Err("a proof field has no independent data model".into());
            }
            ShapeView::Scalar { r#type } => return self.lowered_scalar(bound, r#type),
            ShapeView::Record { name, fields } => LoweredKind::Record {
                fields: all(&mk::parts_named(st, fields))?,
                tail: runtime_model::marker(&origin(self.name(name)))?.0,
            },
            ShapeView::Enum { variants, .. } => LoweredKind::Enum {
                variants: mk::parts_named(st, variants)
                    .iter()
                    .map(|(_, p)| match self.record(*p) {
                        Some((_, fields)) => all(&fields),
                        None => Err("a payload that is not a record".to_string()),
                    })
                    .collect::<Result<_, _>>()?,
            },
        };
        Ok(Lowered {
            ty: self.shape(bound, s)?,
            kind,
        })
    }

    /// The types of a payload's components.
    fn payload_types(&self, bound: &[Option<Shape>], s: Shape) -> Result<Vec<Term>, String> {
        let Some((_, fields)) = self.record(s) else {
            return Err("a payload that is not a record".into());
        };
        self.shapes(bound, 0, &fields)
    }

    fn ty(&self, bound: &[Option<Shape>], a: &LogicalTy) -> Result<Term, String> {
        match a {
            LogicalTy::Ty { r#type } => self.tm(bound, *r#type),
            LogicalTy::Snap { s } => self.shape(bound, *s),
            LogicalTy::Perm { name, .. } => Err(format!(
                "the permission type {name} is not a type of the kernel"
            )),
            LogicalTy::Root { .. } => {
                Err("a root permission type is not a type of the kernel".into())
            }
            LogicalTy::Held { .. } => {
                Err("an opaque entry's type is not a type of the kernel".into())
            }
            LogicalTy::None => Err("a type that is not represented in the kernel logic".into()),
            LogicalTy::Defined { r#type, .. } => self.ty(bound, r#type),
        }
    }
}

/// A snapshot shape with its kernel types: each node's type, and a
/// record's marker or an enum's variants.
struct Lowered {
    ty: Term,
    kind: LoweredKind,
}

enum LoweredKind {
    /// A scalar, with the model function of its type when that is a type
    /// variable (`a::model_of`).
    Scalar {
        model_of: Option<Term>,
    },
    Sequence {
        elem: Box<Lowered>,
        range: Term,
    },
    Record {
        fields: Vec<Lowered>,
        tail: Term,
    },
    Enum {
        variants: Vec<Vec<Lowered>>,
    },
}

impl Lowered {
    /// The same shape under `n` more binders.
    fn shift(&self, n: u32) -> Result<Lowered, String> {
        let all = |xs: &[Lowered]| xs.iter().map(|x| x.shift(n)).collect::<Result<Vec<_>, _>>();
        Ok(Lowered {
            ty: runtime_model::shift(&self.ty, n, 0)?,
            kind: match &self.kind {
                LoweredKind::Scalar { model_of } => LoweredKind::Scalar {
                    model_of: model_of
                        .as_ref()
                        .map(|f| runtime_model::shift(f, n, 0))
                        .transpose()?,
                },
                LoweredKind::Sequence { elem, range } => LoweredKind::Sequence {
                    elem: Box::new(elem.shift(n)?),
                    range: runtime_model::shift(range, n, 0)?,
                },
                LoweredKind::Record { fields, tail } => LoweredKind::Record {
                    fields: all(fields)?,
                    tail: runtime_model::shift(tail, n, 0)?,
                },
                LoweredKind::Enum { variants } => LoweredKind::Enum {
                    variants: variants.iter().map(|v| all(v)).collect::<Result<_, _>>()?,
                },
            },
        })
    }

    fn types(xs: &[Lowered]) -> Vec<Term> {
        xs.iter().map(|x| x.ty.clone()).collect()
    }
}

/// The head of an application and its arguments.
fn spine(t: &Term) -> (&Term, Vec<Term>) {
    let mut args = vec![];
    let mut head = t;
    while let Term::App { r#fn, arg } = head {
        args.push((**arg).clone());
        head = r#fn;
    }
    args.reverse();
    (head, args)
}

/// `body` with its variable `depth` replaced by `value`, a term outside
/// the `depth` binders.
fn instantiate(body: &Term, value: &Term, depth: u32) -> Result<Term, String> {
    let under = |t: &Term| instantiate(t, value, depth + 1);
    Ok(match body {
        Term::Bound { index } if *index == depth => runtime_model::shift(value, depth, 0)?,
        Term::Bound { index } if *index > depth => Term::Bound { index: index - 1 },
        Term::App { r#fn, arg } => Term::App {
            r#fn: Box::new(instantiate(r#fn, value, depth)?),
            arg: Box::new(instantiate(arg, value, depth)?),
        },
        Term::Lam { domain, body } => Term::Lam {
            domain: Box::new(instantiate(domain, value, depth)?),
            body: Box::new(under(body)?),
        },
        Term::Pi { domain, body } => Term::Pi {
            domain: Box::new(instantiate(domain, value, depth)?),
            body: Box::new(under(body)?),
        },
        Term::LetE {
            r#type,
            value: v,
            body,
        } => Term::LetE {
            r#type: Box::new(instantiate(r#type, value, depth)?),
            value: Box::new(instantiate(v, value, depth)?),
            body: Box::new(under(body)?),
        },
        t => t.clone(),
    })
}

/// The constructors of the inductive type that `r` names, each with its
/// field types at `r`'s arguments, and those arguments.
type CtorsAt = (Vec<(String, Vec<Term>)>, Vec<Term>);
fn ctors_at(inds: &LayeredVec<Inductive>, r: &Term) -> Result<CtorsAt, String> {
    let (head, args) = spine(r);
    let Term::Constant { name, .. } = head else {
        return Err("a model whose type is not an inductive type".into());
    };
    let ind = inds
        .iter()
        .find(|i| &i.name == name)
        .ok_or_else(|| format!("a model at {name}, which is not an inductive type"))?;
    if args.len() != ind.params as usize {
        return Err(format!(
            "a model at {name} with the wrong number of arguments"
        ));
    }
    // A field's type mentions no earlier field, so taking off a field's
    // binder only lowers the indices of the outer variables.
    let unused = kc("PUnit.unit", &[1]);
    let ctors = ind
        .ctors
        .iter()
        .map(|k| {
            let mut ty = k.r#type.clone();
            for a in &args {
                let Term::Pi { body, .. } = ty else {
                    return Err(format!("the constructor {} has too few parameters", k.name));
                };
                ty = instantiate(&body, a, 0)?;
            }
            let mut fields = vec![];
            while let Term::Pi { domain, body } = ty {
                fields.push(*domain);
                ty = instantiate(&body, &unused, 0)?;
            }
            Ok((k.name.clone(), fields))
        })
        .collect::<Result<_, String>>()?;
    Ok((ctors, args))
}

/// The model of `value`, a snapshot of shape `x`, at the type `r`
/// (`Tm::Model`).
fn model_term(
    inds: &LayeredVec<Inductive>,
    x: &Lowered,
    value: Term,
    r: &Term,
) -> Result<Term, String> {
    match &x.kind {
        // An integer snapshot is its value with a proof of its fit, and
        // its model is the value; a value of a type variable `a` at `a`'s
        // model type is `a::model_of` of it; any other scalar is its own
        // model.
        LoweredKind::Scalar { model_of: Some(f) } if r != &x.ty => Ok(Term::App {
            r#fn: Box::new(f.clone()),
            arg: Box::new(value),
        }),
        LoweredKind::Scalar { .. } => match spine(&x.ty) {
            (Term::Constant { name, levels }, args)
                if name == "PSigma" && levels == &[1, 0] && args.len() == 2 && &args[0] == r =>
            {
                Ok(kapps(
                    kc("PSigma.fst", &[1, 0]),
                    [args[0].clone(), args[1].clone(), value],
                ))
            }
            _ => Ok(value),
        },
        LoweredKind::Sequence { elem, range } => {
            // Match EnumModel.modelTerm. The length proof is erased from
            // the model, and each element is mapped under the three
            // binders of List.rec's step (head, tail, recursive result).
            let (list, args) = spine(r);
            let [m] = args.as_slice() else {
                return Ok(value);
            };
            if list != &kc("List", &[]) {
                return Ok(value);
            }
            let lam = |domain, body| Term::Lam {
                domain: Box::new(domain),
                body: Box::new(body),
            };
            let xs_ty = kapps(kc("List", &[]), [elem.ty.clone()]);
            let xs = kapps(
                kc("PSigma.fst", &[1, 0]),
                [xs_ty.clone(), range.clone(), value],
            );
            if &elem.ty == m {
                return Ok(xs);
            }
            let m3 = runtime_model::shift(m, 3, 0)?;
            let head = model_term(inds, &elem.shift(3)?, Term::Bound { index: 2 }, &m3)?;
            let cons = kapps(kc("List.Cons", &[]), [m3, head, Term::Bound { index: 0 }]);
            let step = lam(
                elem.ty.clone(),
                lam(
                    runtime_model::shift(&xs_ty, 1, 0)?,
                    lam(runtime_model::shift(r, 2, 0)?, cons),
                ),
            );
            Ok(kapps(
                kc("List.rec", &[1]),
                [
                    elem.ty.clone(),
                    lam(xs_ty, runtime_model::shift(r, 1, 0)?),
                    kapps(kc("List.Nil", &[]), [m.clone()]),
                    step,
                    xs,
                ],
            ))
        }
        LoweredKind::Record { fields, tail } => {
            let (ctors, args) = ctors_at(inds, r)?;
            let [(ctor, rs)] = &ctors[..] else {
                return Err(
                    "the model of a struct at a type with other than one constructor".into(),
                );
            };
            if rs.len() != fields.len() {
                return Err(format!("the model {ctor} has a different number of fields"));
            }
            let types = Lowered::types(fields);
            let mut parts = args;
            for (i, (f, r)) in fields.iter().zip(rs).enumerate() {
                let at = runtime_model::project(&types, tail, value.clone(), i)?;
                parts.push(model_term(inds, f, at, r)?);
            }
            Ok(kapps(kc(ctor, &[]), parts))
        }
        LoweredKind::Enum { variants } => enum_model_with(&mut (), inds, variants, value, r),
    }
}

/// Build the same model on trees and ids. The case arms depend on
/// the shape only, so no arm has to expand the value being observed.
fn enum_model_with<A: runtime_model::Apply>(
    build: &mut A,
    inds: &LayeredVec<Inductive>,
    variants: &[Vec<Lowered>],
    value: A::Value,
    r: &Term,
) -> Result<A::Value, String> {
    let (ctors, args) = ctors_at(inds, r)?;
    if ctors.len() != variants.len() {
        return Err("the model of an enum at a type with other constructors".into());
    }
    let mut arms = vec![];
    for ((ctor, rs), fields) in ctors.iter().zip(variants) {
        if rs.len() != fields.len() {
            return Err(format!("the model {ctor} has a different number of fields"));
        }
        // `fun c0 .. cn => ctor args (model c0) .. (model cn)`.
        let n = fields.len() as u32;
        let mut parts = args
            .iter()
            .map(|a| runtime_model::shift(a, n, 0))
            .collect::<Result<Vec<_>, _>>()?;
        for (j, (f, r)) in fields.iter().zip(rs).enumerate() {
            let at = Term::Bound {
                index: n - 1 - j as u32,
            };
            let r = runtime_model::shift(r, n, 0)?;
            parts.push(model_term(inds, &f.shift(n)?, at, &r)?);
        }
        let mut arm = kapps(kc(ctor, &[]), parts);
        for (j, f) in fields.iter().enumerate().rev() {
            arm = Term::Lam {
                domain: Box::new(runtime_model::shift(&f.ty, j as u32, 0)?),
                body: Box::new(arm),
            };
        }
        arms.push(arm);
    }
    let payloads: Vec<Vec<Term>> = variants.iter().map(|v| Lowered::types(v)).collect();
    runtime_model::cases_with(build, &payloads, r, &arms, value)
}

/// The record shape of a tuple or a payload: its components named by
/// position (`Kernel.positional`).
pub fn positional(st: &mut Store, name: &str, shapes: Vec<Shape>) -> Shape {
    let fields: Vec<(String, Shape)> = shapes
        .into_iter()
        .enumerate()
        .map(|(i, s)| (i.to_string(), s))
        .collect();
    mk::record_shape(st, name, &fields)
}

/// A type with no type parameter and no associated type left: what an
/// entry over it is is known (`core.entry.held`).
fn ty_known(t: &Ty) -> bool {
    match t {
        Ty::Param { .. } | Ty::Assoc { .. } => false,
        Ty::Ptr { target: t } | Ty::Slice { elem: t } | Ty::Array { elem: t, .. } => ty_known(t),
        Ty::Tuple { elems: ts } | Ty::Named { args: ts, .. } => ts.iter().all(ty_known),
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret } => {
            ty_known(ret) && params.iter().all(ty_known)
        }
        _ => true,
    }
}

/// `core.entry.held`: a `needs` entry over the runtime type `t`, of type
/// `held m` with `m` the model type of `t`, once `t` is replaced: a
/// permission where `t` is a permission type, a logical value of the model
/// type where `t` is known, and still opaque, with its type, otherwise.
fn held_entry(t: Ty, n: super::NeedsParam) -> (super::NeedsParam, Option<Ty>) {
    match (t, &n.ty) {
        (Ty::Logical { ty }, _) => {
            let perm = matches!(ty, LogicalTy::Perm { .. } | LogicalTy::Root { .. });
            (super::NeedsParam { ty, perm, ..n }, None)
        }
        (t, LogicalTy::Held { model }) if ty_known(&t) => {
            let ty = LogicalTy::Ty { r#type: *model };
            (
                super::NeedsParam {
                    ty,
                    perm: false,
                    ..n
                },
                None,
            )
        }
        (t, LogicalTy::Held { .. }) => (super::NeedsParam { perm: true, ..n }, Some(t)),
        (t, _) => (n, Some(t)),
    }
}

/// Check exact syntax against tree lowering. Convertibility alone would
/// miss an optimization dropping an overwritten, ill-typed field.
#[test]
fn interned_updates_match_tree_lowering() {
    let program = super::prelude();
    let mut st = super::new_store();
    let k = Kernel::new(&mut st, program);
    let nat = mk::c(&mut st, "Nat", &[]);
    let scalar = mk::scalar(&mut st, nat);
    let none = mk::record_shape(&mut st, "S::Empty", &[]);
    let some = mk::record_shape(&mut st, "S::Full", &[("0".into(), scalar)]);
    let slot = mk::enum_shape(
        &mut st,
        "S",
        &[("Empty".into(), none), ("Full".into(), some)],
    );
    let shape = mk::record_shape(
        &mut st,
        "Packet",
        &[
            ("x".into(), scalar),
            ("s".into(), slot),
            ("y".into(), scalar),
        ],
    );
    let n = mk::nat(&mut st, 7);
    let empty = mk::variant(&mut st, slot, "Empty", &[]);
    let full = mk::variant(&mut st, slot, "Full", &[n]);
    let start = mk::record(&mut st, shape, &[n, empty, n]);
    let update = mk::set_field(&mut st, start, "s", full);
    let next = mk::set_field(&mut st, update, "x", n);
    let projected = mk::field(&mut st, next, "s");
    let body = mk::bound(&mut st, 0);
    let arm = mk::lam(&mut st, nat, body);
    let case = mk::cases(&mut st, slot, projected, nat, &[n, arm]);
    let add = mk::c(&mut st, "Nat.add", &[]);
    let sum = mk::apps(&mut st, add, [case, case]);
    let unknown = mk::set_field(&mut st, next, "missing", n);
    let invalid = mk::set_field(&mut st, start, "x", empty);
    let overwritten = mk::set_field(&mut st, invalid, "x", n);
    let invalid_read = mk::field(&mut st, overwritten, "x");

    // The same free variable has different indices outside and inside
    // a binder. Reusing the outer id in the body would capture it.
    let var = mk::var(&mut st, "x");
    let under = mk::lam(&mut st, nat, var);
    let applied = mk::app(&mut st, under, var);
    let with_x = mk::apps(&mut st, add, [var, applied]);
    let names = vec![String::from("x")];
    k.with_env(&mut st, |env| {
        let ids = &mut Ids::new();
        let id = interned(ids, env, &program.inductives, &[], &names, with_x)?;
        let tree = lower(env.store(), &program.inductives, &[], &names, &[], with_x)?;
        assert_eq!(id, env.input_here(&tree)?);
        Ok(())
    })
    .unwrap();
    k.with_env(&mut st, |env| {
        let mut ids = Ids::new();
        for t in [sum, invalid_read] {
            let id = interned(&mut ids, env, &program.inductives, &[], &[], t)?;
            let tree = lower(env.store(), &program.inductives, &[], &[], &[], t)?;
            assert_eq!(id, env.input_here(&tree)?);
        }
        assert!(ids.contains_key(&update) && ids.contains_key(&next));
        let bad = interned(&mut ids, env, &program.inductives, &[], &[], unknown);
        assert_eq!(bad.unwrap_err(), "no field missing");
        Ok(())
    })
    .unwrap();
    // A model of the slot must also share the projections inside its
    // subject, even if no earlier query cached the field update.
    // Give the model builder the constructor signatures of the
    // kernel's built-in Nat, corresponding to Empty and Full(Nat).
    let mut inds = program.inductives.clone();
    let result = kc("Nat", &[]);
    inds.push(Inductive {
        name: "Nat".into(),
        params: 0,
        r#type: Term::Sort { level: 1 },
        ctors: vec![
            crate::proof_kernel::Ctor {
                name: "Nat.zero".into(),
                r#type: result.clone(),
            },
            crate::proof_kernel::Ctor {
                name: "Nat.succ".into(),
                r#type: Term::Pi {
                    domain: Box::new(kc("Nat", &[])),
                    body: Box::new(result),
                },
            },
        ],
    });
    let model = mk::model(&mut st, projected, nat);
    k.with_env(&mut st, |env| {
        let mut ids = Ids::new();
        let id = interned(&mut ids, env, &inds, &[], &[], model)?;
        let tree = lower(env.store(), &inds, &[], &[], &[], model)?;
        assert_eq!(id, env.input_here(&tree)?);
        assert!(ids.contains_key(&update) && ids.contains_key(&projected));
        Ok(())
    })
    .unwrap();

    let expected = LogicalTy::Ty { r#type: nat };
    k.check(&mut st, &[], &sum, &expected).unwrap();
    assert!(k.check(&mut st, &[], &invalid_read, &expected).is_err());
}

/// Telescope entries are checked even when the query does not use them.
/// A failed extension must leave only the previously checked prefix.
#[test]
fn interned_definitions_check_values_and_restore_the_prefix() {
    let mut st = super::new_store();
    let k = Kernel::new(&mut st, super::prelude());
    let nat = mk::c(&mut st, "Nat", &[]);
    let n = mk::nat(&mut st, 7);
    let x = mk::var(&mut st, "x");
    let y = mk::var(&mut st, "y");
    let expected = LogicalTy::Ty { r#type: nat };
    let defined = |value| LogicalTy::Defined {
        r#type: expected.clone().into(),
        value,
    };
    let mut l = vec![
        ("x".into(), defined(n)),
        ("skipped".into(), LogicalTy::None),
    ];
    k.check(&mut st, &l, &x, &expected).unwrap();
    l.push(("y".into(), defined(nat)));
    let error = k.check(&mut st, &l, &x, &expected).unwrap_err();
    assert!(error.contains("another type"), "{error}");
    l[2].1 = LogicalTy::Ty { r#type: n };
    assert!(k.check(&mut st, &l, &x, &expected).is_err());
    l[2].1 = defined(mk::c(&mut st, "NoSuchConstant", &[]));
    assert!(k.check(&mut st, &l, &x, &expected).is_err());
    l[2].1 = defined(x);
    k.check(&mut st, &l, &y, &expected).unwrap();
    l[2].1 = defined(mk::var(&mut st, "skipped"));
    k.check(&mut st, &l, &y, &expected).unwrap();
    let skipped = mk::var(&mut st, "skipped");
    assert!(k.check(&mut st, &l, &skipped, &expected).is_err());
}
