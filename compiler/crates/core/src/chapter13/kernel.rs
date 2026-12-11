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
use super::{
    Bound, Callee, Const, EnumDecl, Integer, LangList, Len, LogicalTy, Mode, NeedsParam,
    PermRecord, Program, Shape, StructDecl, Tm, Ty, TyParam,
};
use crate::proof_kernel::{CheckedLogicEnv, Definition, Inductive, Term};
use crate::runtime_model;
use crate::syntax::ModelOrigin;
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
pub fn dict_ty(t: &super::TraitDecl, me: Tm, args: Vec<Tm>, assocs: Vec<Tm>) -> Tm {
    apps(
        t.interface.clone(),
        std::iter::once(me).chain(args).chain(assocs),
    )
}

pub fn lead(t: &super::TraitDecl) -> Vec<TyParam> {
    std::iter::once(TyParam {
        name: "Self".to_string(),
        bounds: vec![Bound {
            r#trait: t.name.clone(),
            args: t
                .params
                .iter()
                .map(|p| Ty::Param { name: p.clone() })
                .collect(),
            indices: t
                .indices
                .iter()
                .map(|(x, _)| Tm::Var { x: x.clone() })
                .collect(),
        }],
        // Any type may implement a trait, linear ones included: a default
        // body never drops a `Self` value.
        maybe_linear: true,
        copy: false,
    })
    .chain(t.params.iter().map(|p| TyParam {
        name: p.clone(),
        bounds: vec![],
        maybe_linear: false,
        copy: false,
    }))
    .collect()
}

pub fn lookup<'a, K: PartialEq + ?Sized, V>(list: &'a [(String, V)], key: &K) -> Option<&'a V>
where
    String: std::borrow::Borrow<K>,
{
    use std::borrow::Borrow;
    list.iter().find(|e| e.0.borrow() == key).map(|e| &e.1)
}

/// The name `final x` has in a `gives` block.
pub fn final_name(x: &str) -> String {
    format!("final {x}")
}

fn is_final(x: &str) -> bool {
    x.starts_with("final ")
}

pub fn c(name: &str, levels: &[u32]) -> Tm {
    Tm::Const {
        name: name.to_string(),
        levels: levels.to_vec(),
    }
}

pub fn app(f: Tm, a: Tm) -> Tm {
    Tm::App {
        f: Box::new(f),
        a: Box::new(a),
    }
}

pub fn apps(f: Tm, xs: impl IntoIterator<Item = Tm>) -> Tm {
    xs.into_iter().fold(f, app)
}

pub fn unit_ty() -> Tm {
    c("PUnit", &[1])
}

pub fn bool_ty() -> Tm {
    c("Bool", &[])
}

/// A closed kernel term as a term of the logic.
pub fn embed(t: &Term) -> Tm {
    match t {
        Term::Sort { level } => Tm::Sort { u: *level },
        Term::Bound { index } => Tm::Bound { i: *index },
        Term::Constant { name, levels } => c(name, levels),
        Term::App { r#fn, arg } => app(embed(r#fn), embed(arg)),
        Term::Lam { domain, body } => Tm::Lam {
            domain: Box::new(embed(domain)),
            body: Box::new(embed(body)),
        },
        Term::Pi { domain, body } => Tm::Pi {
            domain: Box::new(embed(domain)),
            body: Box::new(embed(body)),
        },
        Term::LetE {
            r#type,
            value,
            body,
        } => Tm::LetE {
            ty: Box::new(embed(r#type)),
            value: Box::new(embed(value)),
            body: Box::new(embed(body)),
        },
        Term::Nat { value } => Tm::Nat { n: value.clone() },
    }
}

/// An open kernel term under the binders `names` (the last innermost) as
/// a term of the logic: its free indices name those binders.
fn embed_named(t: &Term, names: &[String], depth: u32) -> Tm {
    let go = |t: &Term, d: u32| Box::new(embed_named(t, names, d));
    match t {
        Term::Bound { index } if *index >= depth => {
            let j = (*index - depth) as usize;
            match names.len().checked_sub(j + 1) {
                Some(k) => Tm::Var {
                    x: names[k].clone(),
                },
                None => Tm::Bound { i: *index },
            }
        }
        Term::App { r#fn, arg } => app(*go(r#fn, depth), *go(arg, depth)),
        Term::Lam { domain, body } => Tm::Lam {
            domain: go(domain, depth),
            body: go(body, depth + 1),
        },
        Term::Pi { domain, body } => Tm::Pi {
            domain: go(domain, depth),
            body: go(body, depth + 1),
        },
        Term::LetE {
            r#type,
            value,
            body,
        } => Tm::LetE {
            ty: go(r#type, depth),
            value: go(value, depth),
            body: go(body, depth + 1),
        },
        _ => embed(t),
    }
}

fn kc(name: &str, levels: &[u32]) -> Term {
    Term::Constant {
        name: name.to_string(),
        levels: levels.to_vec(),
    }
}

fn kapps(f: Term, xs: impl IntoIterator<Item = Term>) -> Term {
    xs.into_iter().fold(f, |f, a| Term::App {
        r#fn: Box::new(f),
        arg: Box::new(a),
    })
}

fn knat(n: impl ToString) -> Term {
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
pub fn int_ty(width: u32, signed: bool) -> Tm {
    match int_parts(width, signed) {
        Ok((domain, range)) => embed(&kapps(kc("PSigma", &[1, 0]), [domain, range])),
        Err(e) => Tm::Unrepresented { what: e },
    }
}

/// `value <= max` for two numerals, by the recursor at `d := max - value`.
fn numeral_le(value: u128, max: u128) -> Term {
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
pub fn int_const(value: Integer, width: u32, signed: bool) -> Tm {
    let (domain, range) = match int_parts(width, signed) {
        Ok(parts) => parts,
        Err(e) => return Tm::Unrepresented { what: e },
    };
    let bits = if signed { width - 1 } else { width };
    let max = if bits >= 128 {
        u128::MAX
    } else {
        (1u128 << bits) - 1
    };
    let (v, magnitude) = if signed {
        if !value.is_negative() {
            (
                kapps(kc("Int.ofNat", &[]), [knat(value.magnitude())]),
                value.magnitude(),
            )
        } else {
            let n = value.magnitude() - 1;
            (kapps(kc("Int.negSucc", &[]), [knat(n)]), n)
        }
    } else {
        let n = value.to_u128().unwrap_or(0);
        (knat(n), n)
    };
    embed(&kapps(
        kc("PSigma.mk", &[1, 0]),
        [domain, range, v, numeral_le(magnitude, max)],
    ))
}

// ---------------------------------------------------------------------------
// The obligation of a proved primitive (`Kernel.primBound`)

/// The model of an integer operand `x` (`ops.by.prop`): the value of its
/// snapshot, a `Nat` when unsigned and an `Int` when signed.
pub fn int_model(width: u32, signed: bool, x: &str) -> Tm {
    int_model_of(width, signed, Tm::Var { x: x.to_string() })
}

/// The model of an integer snapshot `t`: its value.
pub fn int_model_of(width: u32, signed: bool, t: Tm) -> Tm {
    match int_parts(width, signed) {
        Ok((domain, range)) => apps(c("PSigma.fst", &[1, 0]), [embed(&domain), embed(&range), t]),
        Err(e) => Tm::Unrepresented { what: e },
    }
}

// Array and slice contents (RFC 0031, `Kernel.listTy` ..).

/// `List E`.
pub fn list_ty(l: &LangList, e: Tm) -> Tm {
    app(c(&l.name, &[]), e)
}

/// `len E xs`.
pub fn list_len(l: &LangList, e: Tm, xs: Tm) -> Tm {
    apps(c(&l.len, &[]), [e, xs])
}

/// What an array's snapshot proves of its list: `fun l => len E l = n`.
pub fn array_range(l: &LangList, e: Tm, n: Tm) -> Tm {
    Tm::Lam {
        domain: Box::new(list_ty(l, e.clone())),
        body: Box::new(eq(c("Nat", &[]), list_len(l, e, Tm::Bound { i: 0 }), n)),
    }
}

/// The snapshot type of an array of `n` elements of snapshot type `E`: its
/// list with the proof of its length, as an integer's snapshot is its value
/// with the proof of its range.
pub fn array_ty(l: &LangList, e: Tm, n: Tm) -> Tm {
    apps(
        c("PSigma", &[1, 0]),
        [list_ty(l, e.clone()), array_range(l, e, n)],
    )
}

/// The list of an array's snapshot `x`.
pub fn array_list(l: &LangList, e: Tm, n: Tm, x: Tm) -> Tm {
    apps(
        c("PSigma.fst", &[1, 0]),
        [list_ty(l, e.clone()), array_range(l, e, n), x],
    )
}

/// `f` applied to each element of `xs : List E`, a `List M`, by the list's
/// recursor. `E`, `M` and `f` are closed under the binders it adds.
pub fn list_map(l: &LangList, e: Tm, m: Tm, f: Tm, xs: Tm) -> Tm {
    let lam = |domain: Tm, body: Tm| Tm::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    };
    let b = |i: u32| Tm::Bound { i };
    apps(
        c(&format!("{}.rec", l.name), &[1]),
        [
            e.clone(),
            lam(list_ty(l, e.clone()), list_ty(l, m.clone())),
            app(c(&l.nil, &[]), m.clone()),
            lam(
                e.clone(),
                lam(
                    list_ty(l, e),
                    lam(
                        list_ty(l, m.clone()),
                        apps(c(&l.cons, &[]), [m, app(f, b(2)), b(0)]),
                    ),
                ),
            ),
            xs,
        ],
    )
}

/// The numeral `2^n`, for `n <= 128`.
pub fn pow2(n: u32) -> Tm {
    let n = match 1u128.checked_shl(n) {
        Some(v) => v.to_string(),
        None => "340282366920938463463374607431768211456".to_string(),
    };
    Tm::Nat { n }
}

pub fn nat(n: u128) -> Tm {
    Tm::Nat { n: n.to_string() }
}

/// `a = b` at `A`, a type in `Type`.
pub fn eq(a_ty: Tm, a: Tm, b: Tm) -> Tm {
    apps(c("Eq", &[1]), [a_ty, a, b])
}

/// `a < b` on `Nat`, which is `a + 1 <= b`.
pub fn nat_lt(a: Tm, b: Tm) -> Tm {
    apps(c("Nat.le", &[]), [app(c("Nat.succ", &[]), a), b])
}

pub fn nat_le(a: Tm, b: Tm) -> Tm {
    apps(c("Nat.le", &[]), [a, b])
}

pub fn nat_op(op: &str, a: Tm, b: Tm) -> Tm {
    apps(c(op, &[]), [a, b])
}

/// `!p`, which is `p -> False`.
pub fn not_prop(p: Tm) -> Tm {
    Tm::Pi {
        domain: Box::new(p),
        body: Box::new(c("False", &[])),
    }
}

pub fn and_prop(p: Tm, q: Tm) -> Tm {
    apps(c("And", &[]), [p, q])
}

pub fn or_prop(p: Tm, q: Tm) -> Tm {
    apps(c("Or", &[]), [p, q])
}

/// A proposition as a logical type.
fn prop(p: Tm) -> LogicalTy {
    LogicalTy::Ty { r#type: p }
}

/// The `Int` numeral `n`.
pub fn int_lit(n: i128) -> Tm {
    if n >= 0 {
        app(c("Int.ofNat", &[]), nat(n as u128))
    } else {
        app(c("Int.negSucc", &[]), nat(n.unsigned_abs() - 1))
    }
}

/// `-2^(w - 1)` as an `Int` numeral, for `w <= 128`.
pub fn int_min(width: u32) -> Tm {
    // `Int.negSucc (2^(w-1) - 1)`
    let m = (1u128 << (width - 1)) - 1;
    app(c("Int.negSucc", &[]), nat(m))
}

/// `Int.ofNat n`, an `Int` from a `Nat` term.
pub fn int_of_nat(n: Tm) -> Tm {
    app(c("Int.ofNat", &[]), n)
}

/// `pow 2 n`, with `pow` the power the program names (`Lang.pow`).
pub fn pow2_of(pow: &str, n: Tm) -> Tm {
    apps(c(pow, &[]), [nat(2), n])
}

/// `-2^(W-1) <= r && r < 2^(W-1)`: `r` fits the signed type of width `w`,
/// with the prelude's `Int.le` and `Int.lt` (`CoreSpec.Integers`).
pub fn signed_fits(width: u32, r: Tm) -> Tm {
    and_prop(
        apps(c("Int.le", &[]), [int_min(width), r.clone()]),
        apps(c("Int.lt", &[]), [r, int_of_nat(pow2(width - 1))]),
    )
}

// ---------------------------------------------------------------------------
// Substitution

impl Tm {
    /// Replace variables by terms; binders are indices, so nothing is captured.
    pub fn subst(&self, s: &[(String, Tm)]) -> Tm {
        let b = |t: &Tm| Box::new(t.subst(s));
        match self {
            Tm::Var { x } => lookup(s, x.as_str())
                .cloned()
                .unwrap_or_else(|| self.clone()),
            Tm::App { f, a } => Tm::App { f: b(f), a: b(a) },
            Tm::Lam { domain, body } => Tm::Lam {
                domain: b(domain),
                body: b(body),
            },
            Tm::Pi { domain, body } => Tm::Pi {
                domain: b(domain),
                body: b(body),
            },
            Tm::LetE { ty, value, body } => Tm::LetE {
                ty: b(ty),
                value: b(value),
                body: b(body),
            },
            Tm::Field { t, f } => Tm::Field {
                t: b(t),
                f: f.clone(),
            },
            Tm::SetField { t, f, v } => Tm::SetField {
                t: b(t),
                f: f.clone(),
                v: b(v),
            },
            Tm::Record { s: shape, values } => Tm::Record {
                s: shape.subst(s),
                values: values.iter().map(|v| v.subst(s)).collect(),
            },
            Tm::Variant {
                s: shape,
                v,
                values,
            } => Tm::Variant {
                s: shape.subst(s),
                v: v.clone(),
                values: values.iter().map(|v| v.subst(s)).collect(),
            },
            Tm::IsBool { t, value } => Tm::IsBool {
                t: b(t),
                value: *value,
            },
            Tm::ShapeTy { s: shape } => Tm::ShapeTy { s: shape.subst(s) },
            Tm::Cases {
                s: shape,
                t,
                r,
                arms,
            } => Tm::Cases {
                s: shape.subst(s),
                t: b(t),
                r: b(r),
                arms: arms.iter().map(|a| a.subst(s)).collect(),
            },
            Tm::Model { t, r } => Tm::Model { t: b(t), r: b(r) },
            _ => self.clone(),
        }
    }

    pub fn any_var(&self, p: &dyn Fn(&str) -> bool) -> bool {
        match self {
            Tm::Var { x } => p(x),
            Tm::App { f, a } => f.any_var(p) || a.any_var(p),
            Tm::Lam { domain, body } | Tm::Pi { domain, body } => {
                domain.any_var(p) || body.any_var(p)
            }
            Tm::LetE { ty, value, body } => ty.any_var(p) || value.any_var(p) || body.any_var(p),
            Tm::Field { t, .. } | Tm::IsBool { t, .. } => t.any_var(p),
            Tm::SetField { t, v, .. } => t.any_var(p) || v.any_var(p),
            Tm::Record { s, values } | Tm::Variant { s, values, .. } => {
                s.any_var(p) || values.iter().any(|v| v.any_var(p))
            }
            Tm::ShapeTy { s } => s.any_var(p),
            Tm::Cases { s, t, r, arms } => {
                s.any_var(p) || t.any_var(p) || r.any_var(p) || arms.iter().any(|a| a.any_var(p))
            }
            Tm::Model { t, r } => t.any_var(p) || r.any_var(p),
            _ => false,
        }
    }

    /// Replace each `hole i` and `now i x` whose `i` has an entry in `fs`
    /// (`elab.hole`).
    pub fn fill(&self, fs: &[(u32, Tm)]) -> Tm {
        let b = |t: &Tm| Box::new(t.fill(fs));
        let find = |i: &u32| fs.iter().find(|e| e.0 == *i).map(|e| e.1.clone());
        match self {
            Tm::Hole { id } | Tm::Now { id, .. } => find(id).unwrap_or_else(|| self.clone()),
            Tm::App { f, a } => Tm::App { f: b(f), a: b(a) },
            Tm::Lam { domain, body } => Tm::Lam {
                domain: b(domain),
                body: b(body),
            },
            Tm::Pi { domain, body } => Tm::Pi {
                domain: b(domain),
                body: b(body),
            },
            Tm::LetE { ty, value, body } => Tm::LetE {
                ty: b(ty),
                value: b(value),
                body: b(body),
            },
            Tm::Field { t, f } => Tm::Field {
                t: b(t),
                f: f.clone(),
            },
            Tm::SetField { t, f, v } => Tm::SetField {
                t: b(t),
                f: f.clone(),
                v: b(v),
            },
            Tm::Record { s, values } => Tm::Record {
                s: s.fill(fs),
                values: values.iter().map(|v| v.fill(fs)).collect(),
            },
            Tm::Variant { s, v, values } => Tm::Variant {
                s: s.fill(fs),
                v: v.clone(),
                values: values.iter().map(|v| v.fill(fs)).collect(),
            },
            Tm::IsBool { t, value } => Tm::IsBool {
                t: b(t),
                value: *value,
            },
            Tm::ShapeTy { s } => Tm::ShapeTy { s: s.fill(fs) },
            Tm::Cases { s, t, r, arms } => Tm::Cases {
                s: s.fill(fs),
                t: b(t),
                r: b(r),
                arms: arms.iter().map(|a| a.fill(fs)).collect(),
            },
            Tm::Model { t, r } => Tm::Model { t: b(t), r: b(r) },
            _ => self.clone(),
        }
    }

    /// The holes (`None`) and current values (`Some(x)`) of the term, by
    /// id, in order.
    pub fn holes(&self) -> Vec<(u32, Option<String>)> {
        let mut out = vec![];
        self.holes_into(&mut out);
        out
    }

    fn holes_into(&self, out: &mut Vec<(u32, Option<String>)>) {
        match self {
            Tm::Hole { id } => out.push((*id, None)),
            Tm::Now { id, x } => out.push((*id, Some(x.clone()))),
            Tm::App { f, a } => {
                f.holes_into(out);
                a.holes_into(out);
            }
            Tm::Lam { domain, body } | Tm::Pi { domain, body } => {
                domain.holes_into(out);
                body.holes_into(out);
            }
            Tm::LetE { ty, value, body } => {
                ty.holes_into(out);
                value.holes_into(out);
                body.holes_into(out);
            }
            Tm::Field { t, .. } | Tm::IsBool { t, .. } => t.holes_into(out),
            Tm::SetField { t, v, .. } => {
                t.holes_into(out);
                v.holes_into(out);
            }
            Tm::Record { s, values } | Tm::Variant { s, values, .. } => {
                s.holes_into(out);
                values.iter().for_each(|v| v.holes_into(out));
            }
            Tm::ShapeTy { s } => s.holes_into(out),
            Tm::Cases { s, t, r, arms } => {
                s.holes_into(out);
                t.holes_into(out);
                r.holes_into(out);
                arms.iter().for_each(|a| a.holes_into(out));
            }
            Tm::Model { t, r } => {
                t.holes_into(out);
                r.holes_into(out);
            }
            _ => {}
        }
    }
}

impl Shape {
    fn fill(&self, fs: &[(u32, Tm)]) -> Shape {
        match self {
            Shape::Scalar { r#type } => Shape::Scalar {
                r#type: Box::new(r#type.fill(fs)),
            },
            Shape::Record { name, fields } => Shape::Record {
                name: name.clone(),
                fields: fields
                    .iter()
                    .map(|(f, x)| (f.clone(), x.fill(fs)))
                    .collect(),
            },
            Shape::Enum { name, variants } => Shape::Enum {
                name: name.clone(),
                variants: variants
                    .iter()
                    .map(|(f, x)| (f.clone(), x.fill(fs)))
                    .collect(),
            },
        }
    }

    fn holes_into(&self, out: &mut Vec<(u32, Option<String>)>) {
        match self {
            Shape::Scalar { r#type } => r#type.holes_into(out),
            Shape::Record { fields, .. }
            | Shape::Enum {
                variants: fields, ..
            } => fields.iter().for_each(|(_, x)| x.holes_into(out)),
        }
    }
}

impl Shape {
    pub fn subst(&self, s: &[(String, Tm)]) -> Shape {
        match self {
            Shape::Scalar { r#type } => Shape::Scalar {
                r#type: Box::new(r#type.subst(s)),
            },
            Shape::Record { name, fields } => Shape::Record {
                name: name.clone(),
                fields: fields
                    .iter()
                    .map(|(f, x)| (f.clone(), x.subst(s)))
                    .collect(),
            },
            Shape::Enum { name, variants } => Shape::Enum {
                name: name.clone(),
                variants: variants
                    .iter()
                    .map(|(f, x)| (f.clone(), x.subst(s)))
                    .collect(),
            },
        }
    }

    fn any_var(&self, p: &dyn Fn(&str) -> bool) -> bool {
        match self {
            Shape::Scalar { r#type } => r#type.any_var(p),
            Shape::Record { fields, .. }
            | Shape::Enum {
                variants: fields, ..
            } => fields.iter().any(|(_, x)| x.any_var(p)),
        }
    }

    /// The snapshot type as a term.
    pub fn as_type(shape: Option<Shape>) -> Tm {
        match shape {
            Some(Shape::Scalar { r#type }) => *r#type,
            Some(s) => Tm::ShapeTy { s },
            None => Tm::Unrepresented {
                what: "the snapshot type of this type".into(),
            },
        }
    }
}

impl LogicalTy {
    /// The shape of a snapshot type, also a defined variable's.
    pub fn shape(&self) -> Option<&Shape> {
        match self {
            LogicalTy::Snap { s } => Some(s),
            LogicalTy::Defined { r#type, .. } => r#type.shape(),
            _ => None,
        }
    }

    pub fn subst(&self, s: &[(String, Tm)]) -> LogicalTy {
        match self {
            LogicalTy::Ty { r#type } => LogicalTy::Ty {
                r#type: r#type.subst(s),
            },
            LogicalTy::Snap { s: shape } => LogicalTy::Snap { s: shape.subst(s) },
            LogicalTy::Perm { name, indices } => LogicalTy::Perm {
                name: name.clone(),
                indices: indices.iter().map(|t| t.subst(s)).collect(),
            },
            LogicalTy::Root { r } => LogicalTy::Root { r: *r },
            LogicalTy::None => LogicalTy::None,
            LogicalTy::Defined { r#type, value } => LogicalTy::Defined {
                r#type: std::sync::Arc::new(r#type.subst(s)),
                value: std::sync::Arc::new(value.subst(s)),
            },
        }
    }

    pub fn any_var(&self, p: &dyn Fn(&str) -> bool) -> bool {
        match self {
            LogicalTy::Ty { r#type } => r#type.any_var(p),
            LogicalTy::Snap { s } => s.any_var(p),
            LogicalTy::Perm { indices, .. } => indices.iter().any(|t| t.any_var(p)),
            LogicalTy::Root { .. } => false,
            LogicalTy::None => false,
            LogicalTy::Defined { r#type, value } => r#type.any_var(p) || value.any_var(p),
        }
    }

    /// Replace holes and current values by id (`Tm::fill`).
    pub fn fill(&self, fs: &[(u32, Tm)]) -> LogicalTy {
        match self {
            LogicalTy::Ty { r#type } => LogicalTy::Ty {
                r#type: r#type.fill(fs),
            },
            LogicalTy::Snap { s } => LogicalTy::Snap { s: s.fill(fs) },
            LogicalTy::Perm { name, indices } => LogicalTy::Perm {
                name: name.clone(),
                indices: indices.iter().map(|t| t.fill(fs)).collect(),
            },
            LogicalTy::Defined { r#type, value } => LogicalTy::Defined {
                r#type: std::sync::Arc::new(r#type.fill(fs)),
                value: std::sync::Arc::new(value.fill(fs)),
            },
            t => t.clone(),
        }
    }

    /// The holes and current values of the type (`Tm::holes`).
    pub fn holes(&self) -> Vec<(u32, Option<String>)> {
        let mut out = vec![];
        match self {
            LogicalTy::Ty { r#type } => r#type.holes_into(&mut out),
            LogicalTy::Snap { s } => s.holes_into(&mut out),
            LogicalTy::Perm { indices, .. } => indices.iter().for_each(|t| t.holes_into(&mut out)),
            LogicalTy::Defined { r#type, value } => {
                out.extend(r#type.holes());
                value.holes_into(&mut out);
            }
            _ => {}
        }
        out
    }
}

impl Ty {
    /// The type with type parameters replaced and the terms in it substituted.
    pub fn subst(&self, types: &[(String, Ty)], s: &[(String, Tm)]) -> Ty {
        let one = |t: &Ty| Box::new(t.subst(types, s));
        let all = |ts: &[Ty]| ts.iter().map(|t| t.subst(types, s)).collect::<Vec<_>>();
        match self {
            Ty::Ptr { target } => Ty::Ptr {
                target: one(target),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: one(elem),
                len: len.clone(),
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
                indices: indices.iter().map(|t| t.subst(s)).collect(),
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
                indices: indices.iter().map(|t| t.subst(s)).collect(),
            },
            Ty::Param { name } => lookup(types, name.as_str())
                .cloned()
                .unwrap_or_else(|| self.clone()),
            Ty::Logical { ty } => Ty::Logical { ty: ty.subst(s) },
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
                logicals: logicals.iter().map(|a| a.subst(s)).collect(),
                body: one(body),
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

/// A type variable's snapshot type, model type and model function
/// (`Kernel.typeVarContext`).
fn type_var_context(v: &str) -> [(String, LogicalTy); 3] {
    let sort = || LogicalTy::Ty {
        r#type: Tm::Sort { u: 1 },
    };
    [
        (v.to_string(), sort()),
        (model_name(v), sort()),
        (
            model_fn_name(v),
            LogicalTy::Ty {
                r#type: Tm::Pi {
                    domain: Box::new(Tm::Var { x: v.to_string() }),
                    body: Box::new(Tm::Var { x: model_name(v) }),
                },
            },
        ),
    ]
}

const FUEL: u32 = 64;

/// Why a program's logical declarations are not admitted: the definition
/// that is not, when it is one (empty for the inductive types), and why.
pub type Unadmitted = (String, String);

/// The kernel environment of a program's inductive types and definitions,
/// in order; an error names the first declaration not admitted.
fn admit(program: &Program) -> Result<CheckedLogicEnv, Unadmitted> {
    admit_after(program, &|_| false)
}

/// The admitted environment of a program's own logical declarations.
pub(crate) fn admitted(program: &Program) -> Result<CheckedLogicEnv, Unadmitted> {
    admit(program)
}

/// [`admit`], with the definitions `checked` names (a library checked
/// when it was built) taken as checked.
fn admit_after(
    program: &Program,
    checked: &dyn Fn(&str) -> bool,
) -> Result<CheckedLogicEnv, Unadmitted> {
    let mut env = CheckedLogicEnv::with_inductives(&program.inductives, vec![]).map_err(|e| {
        (
            String::new(),
            format!("the logical types are not admitted: {e}"),
        )
    })?;
    for d in &program.definitions {
        let admitted = if checked(&d.name) {
            env.admit_checked(d.clone())
        } else {
            env.admit(d.clone())
        };
        admitted.map_err(|e| (d.name.clone(), format!("`{}` is not admitted: {e}", d.name)))?;
    }
    Ok(env)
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
}

/// What deciding a type's classes needs: the declarations, the type
/// parameters in scope, and a normalizer that replaces associated types
/// where it can.
#[derive(Clone, Copy)]
pub struct Classes<'a> {
    pub structs: &'a [StructDecl],
    pub enums: &'a [EnumDecl],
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
            let us = d.fields.iter().map(|f| f.1.subst(&s, &[])).collect();
            Some((us, d.plain, d.copy))
        } else if let Some(d) = self.enums.iter().find(|d| d.name == name) {
            let s = sigma(&d.type_params);
            let us = d
                .variants
                .iter()
                .flat_map(|v| v.1.iter().map(|u| u.subst(&s, &[])))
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

/// `t` is the pattern `p` with each of `vars` replaced, extending `s`
/// (`Kernel.matchTy`, first-order matching).
pub fn match_ty(vars: &[&str], s: &mut Vec<(String, Ty)>, p: &Ty, t: &Ty) -> Option<()> {
    match (p, t) {
        (Ty::Param { name: a }, _) if vars.contains(&a.as_str()) => match lookup(s, a.as_str()) {
            Some(u) => (u == t).then_some(()),
            None => {
                s.push((a.clone(), t.clone()));
                Some(())
            }
        },
        (Ty::Ptr { target: p }, Ty::Ptr { target: t }) => match_ty(vars, s, p, t),
        (Ty::Slice { elem: p }, Ty::Slice { elem: t }) => match_ty(vars, s, p, t),
        (Ty::Array { elem: p, len: n }, Ty::Array { elem: t, len: m }) if n == m => {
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
        Ty::Param { name } => out.push(name.clone()),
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
        Ty::Param { name } if is_var(name) => lookup(s, name.as_str())
            .cloned()
            .unwrap_or_else(|| t.clone()),
        _ => t.clone(),
    };
    let (a, b) = (walk(a, s), walk(b, s));
    match (&a, &b) {
        (Ty::Param { name: x }, t) | (t, Ty::Param { name: x })
            if is_var(x) && lookup(s, x.as_str()).is_none() =>
        {
            if *t == (Ty::Param { name: x.clone() }) {
                return Some(());
            }
            let t = t.subst(s, &[]);
            let mut ps = vec![];
            ty_params_of(&t, &mut ps);
            if ps.contains(x) {
                return None;
            }
            let one = [(x.clone(), t.clone())];
            for e in s.iter_mut() {
                e.1 = e.1.subst(&one, &[]);
            }
            s.push((x.clone(), t));
            Some(())
        }
        (Ty::Ptr { target: p }, Ty::Ptr { target: t }) => unify_ty(vars, s, p, t),
        (Ty::Slice { elem: p }, Ty::Slice { elem: t }) => unify_ty(vars, s, p, t),
        (Ty::Array { elem: p, len: n }, Ty::Array { elem: t, len: m }) if n == m => {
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
        .map(|q| {
            (
                q.name.clone(),
                Ty::Param {
                    name: format!("{}'", q.name),
                },
            )
        })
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
    let jh: Vec<Ty> = head(j).iter().map(|t| t.subst(&ren, &[])).collect();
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
pub fn impl_indices(m: &super::Impl, ts: &[Ty], idx: Option<&[Tm]>) -> Option<Vec<(String, Tm)>> {
    let mut pairs = vec![];
    for (p, t) in std::iter::once(&m.ty).chain(&m.args).zip(ts) {
        index_pairs(p, t, &mut pairs);
    }
    if let Some(js) = idx {
        pairs.extend(m.trait_indices.iter().cloned().zip(js.iter().cloned()));
    }
    let mut s: Vec<(String, Tm)> = vec![];
    for (p, t) in &pairs {
        if let Tm::Var { x } = p
            && m.indices.iter().any(|(v, _)| v == x)
            && lookup(&s, x.as_str()).is_none()
        {
            s.push((x.clone(), t.clone()));
        }
    }
    if idx.is_some() {
        let all = m
            .indices
            .iter()
            .all(|(v, _)| lookup(&s, v.as_str()).is_some());
        if !all || !pairs.iter().all(|(p, t)| &p.subst(&s) == t) {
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
    pub fn implements(&self, t: &Ty, i: &str, args: &[Ty]) -> bool {
        self.implements_at(t, i, args, None)
    }

    /// `T` implements `I<args..; idx..>` (`Kernel.implementsTy`): a type
    /// parameter by a declared bound or one it brings, at the same indices,
    /// any other type by an implementation whose head matches and whose
    /// bounds and index constraints hold. Without `idx` the indices are not
    /// asked about.
    pub fn implements_at(&self, t: &Ty, i: &str, args: &[Ty], idx: Option<&[Tm]>) -> bool {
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
                            self.closure_at(t, b).iter().any(|c| {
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
                        .any(|m| m.r#trait == i && self.impl_match_at(m, &ts, idx).is_some())
                }
            }
    }

    /// `T` meets the bound `b`, at its indices.
    pub fn meets(&self, t: &Ty, b: &Bound) -> bool {
        self.implements_at(t, &b.r#trait, &b.args, Some(&b.indices))
    }

    /// The bounds a bound `b` on the receiver `t` brings: `b` and,
    /// transitively, each supertrait at its arguments, with `Self` the
    /// receiver and the trait's parameters `b`'s arguments, breadth first
    /// (`Kernel.Program.closureAt`).
    pub fn closure_at(&self, t: &Ty, b: &Bound) -> Vec<Bound> {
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
                    s.indices = s.indices.iter().map(|x| x.subst(&iota)).collect();
                    s
                }));
            }
            seen.push(c);
        }
        seen
    }

    /// The traits a bound on `i` brings, by name
    /// (`Kernel.Program.boundClosure`).
    pub fn bound_closure(&self, i: &str) -> Vec<String> {
        let me = Ty::Param {
            name: "Self".to_string(),
        };
        self.closure_at(&me, &Bound::new(i))
            .into_iter()
            .map(|b| b.r#trait)
            .collect()
    }

    /// The bounds the type parameter `q` brings at the type arguments
    /// `types`, `t` its own: its declared bounds and their supertraits, with
    /// the arguments instantiated, once per trait (`Kernel.broughtAt`).
    pub fn brought_at(&self, q: &TyParam, types: &[(String, Ty)], t: &Ty) -> Vec<Bound> {
        let mut out: Vec<Bound> = vec![];
        for b in &q.bounds {
            for c in self.closure_at(t, &b.subst(types)) {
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
    pub fn impl_match(&self, m: &super::Impl, ts: &[Ty]) -> Option<Vec<(String, Ty)>> {
        self.impl_match_at(m, ts, None).map(|(s, _)| s)
    }

    /// The types an implementation's parameters take for the receiver and
    /// arguments `ts`, and the terms its indices take, when its head matches
    /// them and its bounds and index constraints hold there
    /// (`Kernel.implMatch`, [`impl_indices`]).
    pub fn impl_match_at(
        &self,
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
        let iota = impl_indices(m, ts, idx)?;
        self.impl_bounds_hold(m, &s, &iota, idx.is_some())
            .then_some((s, iota))
    }

    /// The bounds of an implementation's parameters hold at the types `s`
    /// and index terms `iota` they take, at the bounds' indices when
    /// `indexed`.
    fn impl_bounds_hold(
        &self,
        m: &super::Impl,
        s: &[(String, Ty)],
        iota: &[(String, Tm)],
        indexed: bool,
    ) -> bool {
        m.type_params.iter().all(|q| {
            q.bounds.iter().all(|b| match lookup(s, q.name.as_str()) {
                Some(u) => {
                    let b = b.subst_all(s, iota);
                    self.implements_at(u, &b.r#trait, &b.args, indexed.then_some(&b.indices[..]))
                }
                None => false,
            })
        })
    }

    /// The implementation of `I<args>` for a concrete receiver: the unique
    /// one (`core.check.trait`), with the types its parameters take
    /// ([`Impls::impl_at_indices`], its indices not asked about).
    pub fn impl_at(
        &self,
        recv: &Ty,
        i: &str,
        args: &[Ty],
    ) -> Option<(&'p super::Impl, Vec<(String, Ty)>)> {
        self.impl_at_indices(recv, i, args, None)
            .map(|(m, s, _)| (m, s))
    }

    /// The implementation of `I<args; idx>` for a concrete receiver: the
    /// unique one whose head matches by types (`core.check.trait`), with the
    /// types its parameters take and the terms its indices take; with
    /// `idx`, its index constraints hold (`Kernel.implAt`).
    pub fn impl_at_indices(
        &self,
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
                self.impl_match_at(m, &ts, None)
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
        let iota = impl_indices(m, &ts, idx)?;
        self.impl_bounds_hold(m, &s, &iota, true)
            .then_some((m, s, iota))
    }
}

impl<'p> Kernel<'p> {
    pub fn new(program: &'p Program) -> Kernel<'p> {
        Kernel {
            program,
            env: Rc::new(RefCell::new(admit(program))),
            held: Rc::default(),
            tele: Rc::default(),
            scope: vec![],
        }
    }

    /// A kernel whose definitions `checked` names are a library's,
    /// checked when it was built, and admitted without checking again.
    pub fn new_after(program: &'p Program, checked: &dyn Fn(&str) -> bool) -> Kernel<'p> {
        Kernel {
            program,
            env: Rc::new(RefCell::new(admit_after(program, checked))),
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
    pub fn type_var_context(&self, v: &str, bounds: Vec<Bound>) -> Vec<(String, LogicalTy)> {
        self.scoped(vec![TyParam {
            name: v.to_string(),
            bounds,
            maybe_linear: false,
            copy: false,
        }])
        .scope_context()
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
    pub fn admit_definition(&self, d: Definition) -> Result<(), String> {
        match &mut *self.env.borrow_mut() {
            Ok(e) => {
                let name = d.name.clone();
                e.admit(d)
                    .map_err(|e| format!("`{name}` is not admitted: {e}"))
            }
            Err((_, why)) => Err(why.clone()),
        }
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
    pub fn implements(&self, t: &Ty, i: &str, args: &[Ty]) -> bool {
        self.impls().implements(t, i, args)
    }

    /// `T` meets the bound `b`.
    pub fn meets(&self, t: &Ty, b: &Bound) -> bool {
        self.impls().meets(t, b)
    }

    /// The traits a bound on `i` brings ([`Impls::bound_closure`]).
    pub fn bound_closure(&self, i: &str) -> Vec<String> {
        self.impls().bound_closure(i)
    }

    /// [`Impls::impl_match`].
    pub fn impl_match(&self, m: &super::Impl, ts: &[Ty]) -> Option<Vec<(String, Ty)>> {
        self.impls().impl_match(m, ts)
    }

    /// [`Impls::impl_at`].
    pub fn impl_at(
        &self,
        recv: &Ty,
        i: &str,
        args: &[Ty],
    ) -> Option<(&'p super::Impl, Vec<(String, Ty)>)> {
        self.impls().impl_at(recv, i, args)
    }

    pub fn impl_of(&self, recv: &Ty, i: &str, args: &[Ty]) -> Option<&'p super::Impl> {
        self.impl_at(recv, i, args).map(|m| m.0)
    }

    /// A type with each associated type of a concrete receiver replaced by
    /// the type its implementation gives (`Kernel.normTy`).
    pub fn norm_ty(&self, t: &Ty) -> Ty {
        let all = |ts: &[Ty]| ts.iter().map(|t| self.norm_ty(t)).collect::<Vec<_>>();
        match t {
            Ty::Ptr { target } => Ty::Ptr {
                target: Box::new(self.norm_ty(target)),
            },
            Ty::Array { elem, len } => Ty::Array {
                elem: Box::new(self.norm_ty(elem)),
                len: len.clone(),
            },
            Ty::Slice { elem } => Ty::Slice {
                elem: Box::new(self.norm_ty(elem)),
            },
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
                ret: Box::new(self.norm_ty(ret)),
            },
            Ty::ExternFn { params, ret } => Ty::ExternFn {
                params: all(params),
                ret: Box::new(self.norm_ty(ret)),
            },
            Ty::Any {
                binders,
                logicals,
                body,
            } => Ty::Any {
                binders: binders.clone(),
                logicals: logicals.clone(),
                body: Box::new(self.norm_ty(body)),
            },
            Ty::Assoc {
                r#trait,
                name,
                args,
                indices,
            } => {
                let ts = all(args);
                let kept = || Ty::Assoc {
                    r#trait: r#trait.clone(),
                    name: name.clone(),
                    args: ts.clone(),
                    indices: indices.clone(),
                };
                match ts.split_first() {
                    Some((Ty::Param { .. }, _)) | None => kept(),
                    Some((recv, rest)) => {
                        match self
                            .impls()
                            .impl_at_indices(recv, r#trait, rest, None)
                            .and_then(|(m, s, iota)| {
                                lookup(&m.assoc_tys, name.as_str()).map(|u| u.subst(&s, &iota))
                            }) {
                            Some(u) => self.norm_ty(&u),
                            None => kept(),
                        }
                    }
                }
            }
            _ => t.clone(),
        }
    }

    /// A signature with type parameters replaced by types, their logical
    /// variables by terms, and the variables `indices` names by its terms
    /// (`Kernel.substSig`).
    pub fn subst_sig(
        &self,
        types: &[(String, Ty)],
        params: &[TyParam],
        sig: &super::FnSig,
        indices: &[(String, Tm)],
    ) -> super::FnSig {
        let mut s = self.type_terms(&|t| self.image(t), types, params, true);
        s.extend(indices.iter().cloned());
        let ty = |t: &Ty| self.norm_ty(&t.subst(types, &s));
        let mut out = sig.clone();
        out.generic = sig
            .generic
            .iter()
            .map(|(x, a)| (x.clone(), a.subst(&s)))
            .collect();
        out.params = sig
            .params
            .iter()
            .map(|(x, (m, t))| (x.clone(), (*m, ty(t))))
            .collect();
        out.needs = sig
            .needs
            .iter()
            .map(|n| super::NeedsParam {
                ty: n.ty.subst(&s),
                after: n.after.as_ref().map(|a| a.subst(&s)),
                ..n.clone()
            })
            .collect();
        out.ret = match &sig.ret {
            super::FnResult::Owned { ty: t } => super::FnResult::Owned { ty: ty(t) },
            super::FnResult::Places { components } => super::FnResult::Places {
                components: components.iter().map(|(b, t)| (*b, ty(t))).collect(),
            },
        };
        out.gives = sig
            .gives
            .iter()
            .map(|(x, a)| (x.clone(), a.subst(&s)))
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
    pub fn member_sig(&self, i: &str, ts: &[Ty], m: &str, idx: &[Tm]) -> Option<super::FnSig> {
        let t = self.program.traits.iter().find(|t| t.name == i)?;
        let ts: Vec<Ty> = ts.iter().map(|t| self.norm_ty(t)).collect();
        let (recv, args) = ts.split_first()?;
        if args.len() != t.params.len() || idx.len() != t.indices.len() {
            return None;
        }
        let sig = lookup(&t.members, m)?;
        match recv {
            Ty::Param { .. } => {
                if !self.impls().implements_at(recv, i, args, Some(idx)) {
                    return None;
                }
            }
            _ => {
                let (imp, _, _) = self.impls().impl_at_indices(recv, i, args, Some(idx))?;
                if lookup(&imp.members, m).is_none() && lookup(&t.defaults, m).is_none() {
                    return None;
                }
            }
        }
        let mut types = vec![("Self".to_string(), recv.clone())];
        types.extend(t.params.iter().cloned().zip(args.iter().cloned()));
        Some(self.subst_sig(&types, &lead(t), sig, &index_names(&t.indices, idx)))
    }

    /// The dictionary of `T` for `I<args..>` (`Kernel.witnessOf`).
    fn witness_of(&self, t: &Ty, i: &str, args: &[Ty]) -> Option<Tm> {
        match t {
            Ty::Param { name } => self.implements(t, i, args).then(|| Tm::Var {
                x: dict_name(name, i),
            }),
            _ => self.impl_of(t, i, args).map(|m| m.witness.clone()),
        }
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
        image: &dyn Fn(&Ty) -> Tm,
        types: &[(String, Ty)],
        params: &[TyParam],
        models: bool,
    ) -> Vec<(String, Tm)> {
        let vars = |out: &mut Vec<(String, Tm)>, v: String, t: &Ty| {
            out.push((v.clone(), image(t)));
            if models {
                out.push((model_name(&v), self.model_image(t)));
                out.push((model_fn_name(&v), self.model_fn(t)));
            }
        };
        let mut out = vec![];
        for (a, t) in types {
            vars(&mut out, a.clone(), t);
            let Some(q) = params.iter().find(|q| &q.name == a) else {
                continue;
            };
            for b in self.impls().brought_at(q, types, t) {
                let tr = self.program.traits.iter().find(|tr| tr.name == b.r#trait);
                let (Some(tr), Some(w)) = (tr, self.witness_of(t, &b.r#trait, &b.args)) else {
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
                    vars(&mut out, assoc_name(a, &tr.name, n), &assoc);
                }
            }
        }
        out
    }

    fn fields_at(
        &self,
        image: &dyn Fn(&Ty) -> Tm,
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
                    self.implements(t, &b.r#trait, &b.args)
                })
            });
        if !fits {
            return None;
        }
        let types = sigma;
        let mut s = self.type_terms(image, &types, &d.type_params, false);
        s.extend(d.indices.iter().cloned().zip(indices.iter().cloned()));
        Some(
            d.fields
                .iter()
                .map(|(f, t)| (f.clone(), t.subst(&types, &s)))
                .collect(),
        )
    }

    /// The variants of an enum at type arguments (`EnumDecl.variantsAt`).
    fn variants_at(
        &self,
        image: &dyn Fn(&Ty) -> Tm,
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
                    self.implements(t, &b.r#trait, &b.args)
                })
            });
        if !fits {
            return None;
        }
        let types = sigma;
        let s = self.type_terms(image, &types, &d.type_params, false);
        Some(
            d.variants
                .iter()
                .map(|(v, us)| (v.clone(), us.iter().map(|u| u.subst(&types, &s)).collect()))
                .collect(),
        )
    }

    fn shape_of_ty_fuel(&self, fuel: u32, t: &Ty) -> Option<Shape> {
        let scalar = |t: Tm| {
            Some(Shape::Scalar {
                r#type: Box::new(t),
            })
        };
        match t {
            Ty::Bool => scalar(bool_ty()),
            Ty::Tuple { elems } if elems.is_empty() => scalar(unit_ty()),
            Ty::Int { width, signed, .. } => scalar(int_ty(*width, *signed)),
            Ty::Logical {
                ty: LogicalTy::Ty { r#type },
            } => scalar(r#type.clone()),
            Ty::Logical {
                ty: LogicalTy::Perm { .. },
            } => scalar(unit_ty()),
            Ty::Param { name } => scalar(Tm::Var { x: name.clone() }),
            Ty::Ptr { target } if fuel > 0 => scalar(app(
                c("Ptr", &[]),
                Shape::as_type(self.shape_of_ty_fuel(fuel - 1, target)),
            )),
            Ty::Tuple { elems } if fuel > 0 => {
                let shapes = elems
                    .iter()
                    .map(|u| self.shape_of_ty_fuel(fuel - 1, u))
                    .collect::<Option<Vec<_>>>()?;
                Some(positional("()", shapes))
            }
            Ty::Named {
                name,
                args,
                indices,
            } if fuel > 0 => {
                if let Some(e) = self.program.enums.iter().find(|d| &d.name == name) {
                    let image = |t: &Ty| Shape::as_type(self.shape_of_ty_fuel(fuel - 1, t));
                    let vs = self.variants_at(&image, e, args)?;
                    let variants = vs
                        .iter()
                        .map(|(v, us)| {
                            let ps = us
                                .iter()
                                .map(|u| self.shape_of_ty_fuel(fuel - 1, u))
                                .collect::<Option<Vec<_>>>()?;
                            Some((v.clone(), positional(&format!("{name}::{v}"), ps)))
                        })
                        .collect::<Option<Vec<_>>>()?;
                    return Some(Shape::Enum {
                        name: name.clone(),
                        variants,
                    });
                }
                let d = self.program.structs.iter().find(|d| &d.name == name)?;
                let image = |t: &Ty| Shape::as_type(self.shape_of_ty_fuel(fuel - 1, t));
                let fields = self.fields_at(&image, d, args, indices)?;
                let shapes = fields
                    .iter()
                    .map(|(f, t)| self.shape_of_ty_fuel(fuel - 1, t).map(|s| (f.clone(), s)))
                    .collect::<Option<Vec<_>>>()?;
                Some(Shape::Record {
                    name: name.clone(),
                    fields: shapes,
                })
            }
            Ty::Assoc { .. } if fuel > 0 => match self.norm_ty(t) {
                Ty::Assoc {
                    r#trait,
                    name,
                    args,
                    ..
                } => match args.first() {
                    Some(recv @ Ty::Param { name: a })
                        if self.implements(recv, &r#trait, &args[1..]) =>
                    {
                        scalar(Tm::Var {
                            x: assoc_name(a, &r#trait, &name),
                        })
                    }
                    _ => None,
                },
                u => self.shape_of_ty_fuel(fuel - 1, &u),
            },
            // RFC 0031: a slice's contents are a list of its elements'
            // snapshots, an array's that list with the proof of its length
            Ty::Slice { elem } if fuel > 0 => {
                let l = self.program.lang.list.as_ref()?;
                let e = self.shape_of_ty_fuel(fuel - 1, elem)?;
                scalar(list_ty(l, Shape::as_type(Some(e))))
            }
            Ty::Array { elem, len } if fuel > 0 => {
                let l = self.program.lang.list.as_ref()?;
                let e = self.shape_of_ty_fuel(fuel - 1, elem)?;
                scalar(array_ty(l, Shape::as_type(Some(e)), self.len_of(len)))
            }
            Ty::Any { .. } if t.is_logical() || fuel > 0 => self.any_shape(t, &|h| {
                Shape::as_type(self.shape_of_ty_fuel(fuel.saturating_sub(1), h))
            }),
            _ => None,
        }
    }

    /// The snapshot type of a runtime type, where it is represented.
    pub fn shape_of_ty(&self, t: &Ty) -> Option<Shape> {
        self.shape_of_ty_fuel(FUEL, t)
    }

    pub(crate) fn image(&self, t: &Ty) -> Tm {
        Shape::as_type(self.shape_of_ty(t))
    }

    /// The model type of a runtime type (`types.logical.model.structural`),
    /// where it is represented: an integer's is `Nat` or `Int`, any other
    /// scalar and a logical type are their own, a struct or enum's is the
    /// inductive type its declaration names as its model at its type
    /// arguments' models. A type parameter, and an associated type of one,
    /// stands for itself: a run-time parameter's model is not yet a
    /// variable of its own.
    pub fn model_of_ty(&self, t: &Ty) -> Option<Tm> {
        self.model_of_ty_fuel(FUEL, t)
    }

    fn model_of_ty_fuel(&self, fuel: u32, t: &Ty) -> Option<Tm> {
        match t {
            Ty::Bool => Some(bool_ty()),
            Ty::Tuple { elems } if elems.is_empty() => Some(unit_ty()),
            Ty::Int { signed, .. } => Some(c(if *signed { "Int" } else { "Nat" }, &[])),
            Ty::Logical {
                ty: LogicalTy::Ty { r#type },
            } => Some(r#type.clone()),
            Ty::Param { name } => Some(Tm::Var {
                x: model_name(name),
            }),
            Ty::Named { name, args, .. } if fuel > 0 => {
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
                    .map(|u| self.model_of_ty_fuel(fuel - 1, u))
                    .collect::<Option<Vec<_>>>()?;
                Some(apps(c(&m, &[]), args))
            }
            Ty::Assoc { .. } if fuel > 0 => match self.norm_ty(t) {
                Ty::Assoc {
                    r#trait,
                    name,
                    args,
                    ..
                } => match args.first() {
                    Some(recv @ Ty::Param { name: a })
                        if self.implements(recv, &r#trait, &args[1..]) =>
                    {
                        Some(Tm::Var {
                            x: model_name(&assoc_name(a, &r#trait, &name)),
                        })
                    }
                    _ => None,
                },
                u => self.model_of_ty_fuel(fuel - 1, &u),
            },
            // an array's or a slice's is the list of its elements' models
            // (`types.logical.model.structural`)
            Ty::Array { elem, .. } | Ty::Slice { elem } if fuel > 0 => {
                let l = self.program.lang.list.as_ref()?;
                let m = self.model_of_ty_fuel(fuel - 1, elem).or_else(|| {
                    self.shape_of_ty_fuel(fuel - 1, elem)
                        .map(|s| Shape::as_type(Some(s)))
                })?;
                Some(list_ty(l, m))
            }
            _ => None,
        }
    }

    /// The model type of a type argument, as a term; a type whose
    /// declaration names no model, or that holds one, is seen by its
    /// snapshot type.
    pub(crate) fn model_image(&self, t: &Ty) -> Tm {
        self.model_of_ty(t).unwrap_or_else(|| self.image(t))
    }

    /// The function from a type argument's snapshots to its models
    /// (`Kernel.modelFn`): a type variable's is its model function
    /// variable, a type with a model `fun x => model x : M`, and any other
    /// the identity.
    fn model_fn(&self, t: &Ty) -> Tm {
        self.model_fn_fuel(FUEL, t)
    }

    fn model_fn_fuel(&self, fuel: u32, t: &Ty) -> Tm {
        // an array's or a slice's: its list, each element mapped to its
        // model, or the list itself where an element is its own model
        // (RFC 0031)
        let seq = |l: &LangList, u: &Ty, xs: Tm| {
            let body = match (fuel, self.model_of_ty(u)) {
                (1.., Some(m)) => {
                    list_map(l, self.image(u), m, self.model_fn_fuel(fuel - 1, u), xs)
                }
                _ => xs,
            };
            Tm::Lam {
                domain: Box::new(self.image(t)),
                body: Box::new(body),
            }
        };
        match (self.norm_ty(t), self.program.lang.list.as_ref()) {
            (Ty::Array { elem, len }, Some(l)) => {
                return seq(
                    l,
                    &elem,
                    array_list(l, self.image(&elem), self.len_of(&len), Tm::Bound { i: 0 }),
                );
            }
            (Ty::Slice { elem }, Some(l)) => return seq(l, &elem, Tm::Bound { i: 0 }),
            _ => {}
        }
        match self.norm_ty(t) {
            Ty::Param { name } => {
                return Tm::Var {
                    x: model_fn_name(&name),
                };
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
                return Tm::Var {
                    x: model_fn_name(&assoc_name(a, &r#trait, &name)),
                };
            }
            _ => {}
        }
        let body = match self.model_of_ty(t) {
            Some(r) => Tm::Model {
                t: Box::new(Tm::Bound { i: 0 }),
                r: Box::new(r),
            },
            None => Tm::Bound { i: 0 },
        };
        // the binder's domain is the snapshot type as a shape, so that the
        // model reads it (`KTm.shape?`)
        let domain = match self.shape_of_ty(t) {
            Some(s) => Tm::ShapeTy { s },
            None => self.image(t),
        };
        Tm::Lam {
            domain: Box::new(domain),
            body: Box::new(body),
        }
    }

    /// The fields of a struct type.
    pub fn fields_of_named(&self, t: &Ty) -> Option<Vec<(String, Ty)>> {
        match t {
            Ty::Named {
                name,
                args,
                indices,
            } => {
                let d = self.program.structs.iter().find(|d| &d.name == name)?;
                self.fields_at(&|t| self.image(t), d, args, indices)
            }
            _ => None,
        }
    }

    /// The logical variables of the type parameters in scope.
    pub(super) fn scope_context(&self) -> Vec<(String, LogicalTy)> {
        let mut out = vec![];
        for a in &self.scope {
            out.extend(type_var_context(&a.name));
            let me = Ty::Param {
                name: a.name.clone(),
            };
            for b in self.impls().brought_at(a, &[], &me) {
                let i = &b.r#trait;
                if let Some(t) = self.program.traits.iter().find(|t| &t.name == i) {
                    let assocs: Vec<String> =
                        t.assocs.iter().map(|n| assoc_name(&a.name, i, n)).collect();
                    for n in &assocs {
                        out.extend(type_var_context(n));
                    }
                    let args = b.args.iter().map(|u| self.model_image(u)).collect();
                    let assocs = assocs
                        .iter()
                        .map(|x| Tm::Var { x: model_name(x) })
                        .collect();
                    let me = Tm::Var {
                        x: model_name(&a.name),
                    };
                    out.push((
                        dict_name(&a.name, i),
                        LogicalTy::Ty {
                            r#type: dict_ty(t, me, args, assocs),
                        },
                    ));
                }
            }
        }
        out
    }

    pub fn with_env<T>(
        &self,
        f: impl FnOnce(&mut CheckedLogicEnv) -> Result<T, String>,
    ) -> Result<T, String> {
        match &mut *self.env.borrow_mut() {
            Ok(env) => f(env),
            Err((_, why)) => Err(why.clone()),
        }
    }

    /// Run `f` with the proof kernel's kept telescope set to the scope's
    /// context then `l`, lowered (`Kernel.telescope`): `f` is given that
    /// context and the names bound, to lower its terms under. The prefix
    /// shared with the last context is neither lowered nor checked again.
    fn under<T>(
        &self,
        l: &[(String, LogicalTy)],
        f: impl FnOnce(&[(String, LogicalTy)], &[String], &mut CheckedLogicEnv) -> Result<T, String>,
    ) -> Result<T, String> {
        let inds = &self.program.inductives;
        let scope = self.scope_context();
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
        tele.full.truncate(p);
        tele.before.truncate(p);
        tele.names.truncate(keep);
        let mut more = vec![];
        for (x, a) in wanted.skip(p) {
            tele.before.push(tele.names.len());
            tele.full.push((x.clone(), a.clone()));
            // an entry is lowered under those before it, as `telescope`
            if let Ok(t) = lower_ty(inds, &tele.full, &tele.names, &[], a) {
                let value = match a {
                    LogicalTy::Defined { value, .. } => {
                        lower(inds, &tele.full, &tele.names, &[], value).ok()
                    }
                    _ => None,
                };
                tele.names.push(x.clone());
                more.push((t, value));
            }
        }
        let mut bad = false;
        let result = self.with_env(|env| {
            if let Err(why) = env.set_telescope(keep, &more) {
                bad = true;
                return Err(why);
            }
            f(&tele.full, &tele.names, env)
        });
        if bad {
            // forget the context: the kernel kept only part of it
            tele.full.truncate(p);
            tele.before.truncate(p);
            tele.names.truncate(keep);
            let _ = self.with_env(|env| env.set_telescope(keep, &[]));
        }
        result
    }

    /// `L |- t : A`, by the kernel.
    pub fn check(&self, l: &[(String, LogicalTy)], t: &Tm, a: &LogicalTy) -> Result<(), String> {
        let inds = &self.program.inductives;
        self.under(l, |l, names, env| {
            let term = lower(inds, l, names, &[], t)?;
            let ty = lower_ty(inds, l, names, &[], a)?;
            env.check_here(&[], &term, &ty)
        })
    }

    /// Two logical types are equal: permission types of one name whose
    /// indices the kernel converts pairwise, other types where the kernel
    /// converts one to the other.
    pub fn convertible(
        &self,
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
        self.under(l, |l, names, env| match (a, b) {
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
                    .map(|t| lower(inds, l, names, &[], t))
                    .collect::<Result<Vec<_>, _>>()?;
                let js = js
                    .iter()
                    .map(|t| lower(inds, l, names, &[], t))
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
            _ => {
                let a = lower_ty(inds, l, names, &[], a)?;
                let b = lower_ty(inds, l, names, &[], b)?;
                let b = runtime_model::shift(&b, 1, 0)?;
                env.check_here(&[(a, None)], &Term::Bound { index: 0 }, &b)
            }
        })
    }

    // -- `Logic` ----------------------------------------------------------

    pub fn has_type(&self, l: &[(String, LogicalTy)], t: &Tm, a: &LogicalTy) -> bool {
        self.check(l, t, a).is_ok()
    }

    pub fn conv(&self, l: &[(String, LogicalTy)], a: &LogicalTy, b: &LogicalTy) -> bool {
        self.convertible(l, a, b).is_ok()
    }

    /// The first of `candidates` the kernel converts to `t`, under `l`
    /// lowered and checked once ([`Kernel::same`] for each, in one pass).
    pub fn first_same(
        &self,
        l: &[(String, LogicalTy)],
        t: &Tm,
        candidates: &[&Tm],
    ) -> Option<usize> {
        if let Some(i) = candidates.iter().position(|u| *u == t) {
            return Some(i);
        }
        let inds = &self.program.inductives;
        self.under(l, |l, names, env| {
            let lowered = |t| lower(inds, l, names, &[], t);
            let t = lowered(t)?;
            // a candidate the kernel does not represent is left out, by index
            let (index, us): (Vec<usize>, Vec<Term>) = candidates
                .iter()
                .enumerate()
                .filter_map(|(i, u)| Some((i, lowered(u).ok()?)))
                .unzip();
            Ok(env.first_equal_here(&t, &us)?.map(|j| index[j]))
        })
        .ok()?
    }

    /// Two logical terms the kernel converts to each other.
    pub fn same(&self, l: &[(String, LogicalTy)], t: &Tm, u: &Tm) -> bool {
        if t == u {
            return true;
        }
        let inds = &self.program.inductives;
        self.under(l, |l, names, env| {
            let t = lower(inds, l, names, &[], t)?;
            let u = lower(inds, l, names, &[], u)?;
            env.equal_here(&t, &u)
        })
        .unwrap_or(false)
    }

    /// `t` with its head reduced by beta, let, iota and primitive steps,
    /// unfolding no named definition; `None` when the kernel does not
    /// represent it or it is already in that form. A proof-search
    /// convenience: a proof of the result is checked against `t`.
    pub fn reduce_head(&self, l: &[(String, LogicalTy)], t: &Tm) -> Option<Tm> {
        let inds = &self.program.inductives;
        self.under(l, |l, names, env| {
            let lowered = lower(inds, l, names, &[], t)?;
            let w = env.whnf_opaque_here(&lowered)?;
            Ok((w != lowered).then(|| embed_named(&w, names, 0)))
        })
        .ok()?
    }

    /// The standard library's `pow` (language item `logic.pow`), where
    /// the program names one.
    pub fn lang_pow(&self) -> Option<&str> {
        self.program.lang.pow_name()
    }

    pub fn snap(&self, t: &Ty) -> LogicalTy {
        match self.shape_of_ty(t) {
            Some(s) => LogicalTy::Snap { s },
            None => LogicalTy::None,
        }
    }

    pub fn is_perm(&self, a: &LogicalTy) -> bool {
        matches!(a, LogicalTy::Perm { .. } | LogicalTy::Root { .. })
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
            _ => false,
        }
    }

    fn record(&self, name: &str) -> Option<&PermRecord> {
        self.program.records.iter().find(|r| r.name == name)
    }

    pub fn perm_snap(&self, a: &LogicalTy) -> LogicalTy {
        match a {
            LogicalTy::Perm { name, indices } => match self.record(name) {
                Some(r) => LogicalTy::Snap {
                    s: record_shape(r, indices),
                },
                None => LogicalTy::Snap {
                    s: Shape::Scalar {
                        r#type: Box::new(unit_ty()),
                    },
                },
            },
            LogicalTy::Root { .. } => LogicalTy::Snap {
                s: Shape::Scalar {
                    r#type: Box::new(unit_ty()),
                },
            },
            _ => LogicalTy::None,
        }
    }

    fn terms_of(&self, s: &Inst) -> Vec<(String, Tm)> {
        let mut out = self.type_terms(&|t| self.image(t), &s.types, &s.params, true);
        out.extend(s.terms.iter().cloned());
        out
    }

    pub fn subst(&self, s: &Inst, a: &LogicalTy) -> LogicalTy {
        a.subst(&self.terms_of(s))
    }

    pub fn subst_tm(&self, s: &Inst, t: &Tm) -> Tm {
        t.subst(&self.terms_of(s))
    }

    /// A bound under an instantiation: its arguments and its logical
    /// indices, which may name the callee's logical parameters
    /// (`Logic.substBound`).
    pub fn subst_bound(&self, s: &Inst, b: &Bound) -> Bound {
        Bound {
            r#trait: b.r#trait.clone(),
            args: b.args.iter().map(|t| self.subst_ty(s, t)).collect(),
            indices: b.indices.iter().map(|t| self.subst_tm(s, t)).collect(),
        }
    }

    pub fn subst_ty(&self, s: &Inst, t: &Ty) -> Ty {
        t.subst(&s.types, &self.terms_of(s))
    }

    pub fn mentions_final(&self, a: &LogicalTy) -> bool {
        a.any_var(&is_final)
    }

    pub fn conv_ty(&self, t: &Ty, u: &Ty) -> bool {
        self.norm_ty(t) == self.norm_ty(u)
    }

    pub fn const_(&self, k: &Const) -> Tm {
        match k {
            Const::Int {
                value,
                width,
                signed,
                ..
            } => int_const(*value, *width, *signed),
            Const::Bool { value } => c(if *value { "Bool.true" } else { "Bool.false" }, &[]),
            Const::Char { .. } => Tm::Unrepresented {
                what: "a char".into(),
            },
            Const::Unit => c("PUnit.unit", &[1]),
            Const::Str { .. } => Tm::Unrepresented {
                what: "a string".into(),
            },
        }
    }

    pub fn fn_addr(&self, _g: &str) -> Tm {
        Tm::Unrepresented {
            what: "a function pointer".into(),
        }
    }

    pub fn part(&self, t: &Tm, j: &RProj) -> Tm {
        match (t, j) {
            (
                Tm::Record {
                    s: Shape::Record { fields, .. },
                    values,
                },
                RProj::Field(f),
            ) => match fields.iter().zip(values).find(|e| &e.0.0 == f) {
                Some(e) => e.1.clone(),
                None => Tm::Unrepresented {
                    what: format!("no field {f}"),
                },
            },
            (_, RProj::Field(f)) => Tm::Field {
                t: Box::new(t.clone()),
                f: f.clone(),
            },
            (_, RProj::Elem(_) | RProj::Range(..)) => Tm::Unrepresented {
                what: "an element of a sequence".into(),
            },
            (
                Tm::Variant {
                    s: Shape::Enum { variants, .. },
                    v,
                    values,
                },
                RProj::Payload(w),
            ) => match lookup(variants, v.as_str()) {
                Some(ps) if v == w => Tm::Record {
                    s: ps.clone(),
                    values: values.clone(),
                },
                Some(_) => Tm::Unrepresented {
                    what: "the payload of another variant".into(),
                },
                None => Tm::Unrepresented {
                    what: "the payload of a variant".into(),
                },
            },
            (_, RProj::Payload(_)) => Tm::Unrepresented {
                what: "the payload of a value whose variant no case has bound".into(),
            },
            (_, RProj::Any) => Tm::Unrepresented {
                what: "the payload of a trait value".into(),
            },
        }
    }

    pub fn with_part(&self, t: &Tm, j: &RProj, v: Tm) -> Tm {
        match j {
            RProj::Field(f) => Tm::SetField {
                t: Box::new(t.clone()),
                f: f.clone(),
                v: Box::new(v),
            },
            _ => Tm::Unrepresented {
                what: "a sequence or a variant with a part replaced".into(),
            },
        }
    }

    pub fn len(&self, _t: &Tm) -> Tm {
        Tm::Unrepresented {
            what: "the length of a sequence".into(),
        }
    }

    pub fn len_of(&self, n: &Len) -> Tm {
        match n {
            Len::Lit { n } => Tm::Nat { n: n.to_string() },
            Len::Param { name } => Tm::Var { x: name.clone() },
        }
    }

    pub fn struct_(&self, t: &Ty, fs: &[(String, Tm)]) -> Tm {
        match self.shape_of_ty(t) {
            Some(Shape::Record { name, fields }) => {
                let values = fields
                    .iter()
                    .map(|(f, _)| {
                        lookup(fs, f.as_str())
                            .cloned()
                            .unwrap_or(Tm::Unrepresented {
                                what: format!("the missing field {f}"),
                            })
                    })
                    .collect();
                Tm::Record {
                    s: Shape::Record { name, fields },
                    values,
                }
            }
            _ => Tm::Unrepresented {
                what: "a struct value".into(),
            },
        }
    }

    pub fn variant(&self, t: &Ty, v: &str, ys: Vec<Tm>) -> Tm {
        match (t, self.shape_of_ty(t)) {
            (Ty::Bool, _) => c(
                if v == "true" {
                    "Bool.true"
                } else {
                    "Bool.false"
                },
                &[],
            ),
            (_, Some(s @ Shape::Enum { .. })) => Tm::Variant {
                s,
                v: v.into(),
                values: ys,
            },
            _ => Tm::Unrepresented {
                what: "an enum value".into(),
            },
        }
    }

    /// `@(t === V(y..))` (`Logic.variantEq`).
    pub fn variant_eq(&self, ty: &Ty, t: &Tm, v: &str, ys: Vec<Tm>) -> LogicalTy {
        match (ty, self.shape_of_ty(ty)) {
            (Ty::Bool, _) => self.is_variant(t, v),
            (_, Some(s @ Shape::Enum { .. })) => LogicalTy::Ty {
                r#type: apps(
                    c("Eq", &[1]),
                    [
                        Tm::ShapeTy { s: s.clone() },
                        t.clone(),
                        Tm::Variant {
                            s,
                            v: v.into(),
                            values: ys,
                        },
                    ],
                ),
            },
            _ => LogicalTy::None,
        }
    }

    /// A tuple value of the tuple type `t`, from its components.
    pub fn tuple(&self, t: &Ty, ts: Vec<Tm>) -> Tm {
        match self.shape_of_ty(t) {
            Some(Shape::Record { name, fields }) if fields.len() == ts.len() => Tm::Record {
                s: Shape::Record { name, fields },
                values: ts,
            },
            Some(Shape::Record { .. }) => Tm::Unrepresented {
                what: "a tuple value of another length".into(),
            },
            _ => Tm::Unrepresented {
                what: "a tuple value".into(),
            },
        }
    }

    pub fn array(&self) -> Tm {
        Tm::Unrepresented {
            what: "an array value".into(),
        }
    }

    pub fn is_variant(&self, t: &Tm, v: &str) -> LogicalTy {
        LogicalTy::Ty {
            r#type: Tm::IsBool {
                t: Box::new(t.clone()),
                value: v == "true",
            },
        }
    }

    pub fn repeated(&self) -> Tm {
        self.array()
    }

    /// `@False`, what `absurd` takes a proof of (`core.check.absurd`).
    pub fn false_prop(&self) -> LogicalTy {
        LogicalTy::Ty {
            r#type: c("False", &[]),
        }
    }

    // The propositions of element access and of places apart, over the
    // models of unsigned indices, naturals (`core.check.element`).

    /// The model of a snapshot of the unsigned integer type of width `w`.
    pub fn index_model(&self, w: u32, t: &Tm) -> Tm {
        int_model_of(w, false, t.clone())
    }

    /// `@(i < len)`
    pub fn in_bounds(&self, i: &Tm, n: &Tm) -> LogicalTy {
        prop(nat_lt(i.clone(), n.clone()))
    }

    /// `@(lo <= hi && hi <= len)`
    pub fn range_in(&self, lo: &Tm, hi: &Tm, n: &Tm) -> LogicalTy {
        prop(and_prop(
            nat_le(lo.clone(), hi.clone()),
            nat_le(hi.clone(), n.clone()),
        ))
    }

    /// `@(i !== j)`
    pub fn ne(&self, i: &Tm, j: &Tm) -> LogicalTy {
        prop(not_prop(eq(c("Nat", &[]), i.clone(), j.clone())))
    }

    /// `@(i < lo || hi <= i)`
    pub fn outside(&self, i: &Tm, lo: &Tm, hi: &Tm) -> LogicalTy {
        prop(or_prop(
            nat_lt(i.clone(), lo.clone()),
            nat_le(hi.clone(), i.clone()),
        ))
    }

    /// `@(hi1 <= lo2 || hi2 <= lo1)`
    pub fn ranges_apart(&self, lo1: &Tm, hi1: &Tm, lo2: &Tm, hi2: &Tm) -> LogicalTy {
        prop(or_prop(
            nat_le(hi1.clone(), lo2.clone()),
            nat_le(hi2.clone(), lo1.clone()),
        ))
    }

    // -- `Decls` ----------------------------------------------------------

    /// Every signature of the program: its functions, the trusted erased
    /// functions, the functions permission records declare, and the erased
    /// functions with bodies (`Kernel.Program.sigs`).
    pub fn sig(&self, f: &Callee) -> Option<super::FnSig> {
        let g = match f {
            Callee::Fn { g } => g,
            Callee::Member {
                r#trait,
                args,
                m,
                indices,
            } => return self.member_sig(r#trait, args, m, indices),
        };
        if let Some(s) = lookup(&self.program.fns, g.as_str()) {
            return Some(s.clone());
        }
        if let Some(s) = lookup(&self.program.trusted, g.as_str()) {
            return Some(s.clone());
        }
        for r in &self.program.records {
            for (name, s) in record_fns(r) {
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
    pub fn copy(&self, t: &Ty) -> bool {
        self.classes(&|t| self.norm_ty(t)).copy(t)
    }

    /// `Classes::plain` under the type parameters in scope.
    pub fn plain(&self, t: &Ty) -> bool {
        self.classes(&|t| self.norm_ty(t)).plain(t)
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
    pub fn droppable(&self, t: &Ty) -> bool {
        match t {
            Ty::Param { name } => self
                .scope
                .iter()
                .any(|q| q.name == *name && !q.maybe_linear),
            _ => self.discard(64, t) && !self.plain(t),
        }
    }

    /// A value of the type may be discarded (`types.class.discard`):
    /// nothing in it is declared `!Discard`, is a linear permission, or is
    /// a type parameter marked `?Discard` (`Kernel.isDiscardF`). A type with
    /// a `Drop` implementation is `Discard` whatever its fields are.
    fn discard(&self, fuel: u32, t: &Ty) -> bool {
        let Some(n) = fuel.checked_sub(1) else {
            return false;
        };
        let discard = |u: &Ty| self.discard(n, u);
        match self.norm_ty(t) {
            Ty::Tuple { elems } => elems.iter().all(discard),
            Ty::Array { elem, .. } => discard(&elem),
            Ty::Any { binders, body, .. } => self
                .scoped(super::any::in_any(&self.scope, &binders))
                .discard(n, &body),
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
                            || d.fields.iter().all(|f| discard(&f.1.subst(&s, &[]))))
                } else if let Some(d) = self.program.enums.iter().find(|d| d.name == name) {
                    let s = sigma(&d.type_params);
                    d.drop.is_some()
                        || d.variants
                            .iter()
                            .all(|v| v.1.iter().all(|u| discard(&u.subst(&s, &[]))))
                } else {
                    false
                }
            }
            _ => true,
        }
    }

    /// The fields of a struct type, or the components of a tuple by position.
    pub fn fields_of(&self, t: &Ty) -> Option<Vec<(String, Ty)>> {
        match t {
            Ty::Tuple { elems } => Some(
                elems
                    .iter()
                    .enumerate()
                    .map(|(i, u)| (i.to_string(), u.clone()))
                    .collect(),
            ),
            _ => self.fields_of_named(t),
        }
    }

    pub fn depended_on(&self, _t: &Ty, _f: &str) -> bool {
        false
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

    pub fn variants(&self, t: &Ty) -> Option<Vec<(String, Vec<Ty>)>> {
        match t {
            Ty::Bool => Some(vec![("true".into(), vec![]), ("false".into(), vec![])]),
            Ty::Named { name, args, .. } => {
                let e = self.program.enums.iter().find(|d| &d.name == name)?;
                self.variants_at(&|t| self.image(t), e, args)
            }
            _ => None,
        }
    }

    pub fn union(&self, _t: &Ty) -> Option<Vec<(String, Vec<Ty>)>> {
        None
    }

    pub fn statics(&self, x: &str) -> Option<(Ty, Tm)> {
        let d = self
            .program
            .statics
            .iter()
            .find(|d| d.name == x && !d.mutable)?;
        Some((d.ty.clone(), self.const_(&d.init)))
    }

    pub fn exit_of(&self, _f: &super::Target) -> Option<super::Target> {
        None
    }

    pub fn usize(&self) -> u32 {
        64
    }

    pub fn complete(&self, _t: &Ty) -> bool {
        true
    }
}

/// The snapshot type of a permission record at the given indices: its
/// logical values.
fn record_shape(r: &PermRecord, indices: &[Tm]) -> Shape {
    let s: Vec<(String, Tm)> = r
        .indices
        .iter()
        .map(|e| e.0.clone())
        .zip(indices.iter().cloned())
        .collect();
    Shape::Record {
        name: r.name.clone(),
        fields: r
            .values
            .iter()
            .map(|(f, t)| {
                (
                    f.clone(),
                    Shape::Scalar {
                        r#type: Box::new(t.subst(&s)),
                    },
                )
            })
            .collect(),
    }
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
        scope_enter: false,
        scope_exit: false,
        c_abi: false,
        drop_def: false,
        erased: true,
        intrinsic: None,
        closed: vec![],
    }
}

/// The two erased functions a permission record's declaration gives
/// (`fn.erase.generated`).
pub(super) fn record_fns(r: &PermRecord) -> Vec<(String, super::FnSig)> {
    let indices: Vec<Tm> = r
        .indices
        .iter()
        .map(|e| Tm::Var { x: e.0.clone() })
        .collect();
    let shape = record_shape(r, &indices);
    let ty = LogicalTy::Perm {
        name: r.name.clone(),
        indices: indices.clone(),
    };
    let from_snapshot: Vec<(String, Tm)> = r
        .values
        .iter()
        .map(|e| {
            (
                e.0.clone(),
                Tm::Field {
                    t: Box::new(Tm::Var { x: "r".into() }),
                    f: e.0.clone(),
                },
            )
        })
        .collect();
    let generic: Vec<(String, LogicalTy)> = r
        .indices
        .iter()
        .map(|e| {
            (
                e.0.clone(),
                LogicalTy::Ty {
                    r#type: e.1.clone(),
                },
            )
        })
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
    let snapshot = Tm::Record {
        s: shape.clone(),
        values: r
            .values
            .iter()
            .map(|e| Tm::Var { x: e.0.clone() })
            .collect(),
    };
    vec![
        (
            format!("{}::new", r.name),
            erased_sig(
                generic.clone(),
                r.values
                    .iter()
                    .map(|e| {
                        term(
                            &e.0,
                            LogicalTy::Ty {
                                r#type: e.1.clone(),
                            },
                        )
                    })
                    .chain(r.fields.iter().map(|e| perm(&e.0, e.1.clone())))
                    .collect(),
                vec![
                    ("r".into(), ty.clone()),
                    (
                        "is".into(),
                        LogicalTy::Ty {
                            r#type: apps(
                                c("Eq", &[1]),
                                [
                                    Tm::ShapeTy { s: shape },
                                    Tm::Var { x: "r".into() },
                                    snapshot,
                                ],
                            ),
                        },
                    ),
                ],
            ),
        ),
        (
            format!("{}::open", r.name),
            erased_sig(
                generic,
                vec![perm("r", ty)],
                r.fields
                    .iter()
                    .map(|e| (e.0.clone(), e.1.subst(&from_snapshot)))
                    .collect(),
            ),
        ),
    ]
}

// ---------------------------------------------------------------------------
// Lowering to the kernel

/// The shape of a term that names a struct value, read from the context.
fn shape_of(l: &[(String, LogicalTy)], bound: &[Option<Shape>], t: &Tm) -> Result<Shape, String> {
    match t {
        Tm::Bound { i } => (*i as usize)
            .checked_add(1)
            .and_then(|j| bound.len().checked_sub(j))
            .and_then(|j| bound[j].clone())
            .ok_or_else(|| "a bound variable that is not a described runtime value".to_string()),
        Tm::Var { x } => lookup(l, x.as_str())
            .and_then(LogicalTy::shape)
            .cloned()
            .ok_or_else(|| format!("{x} is not a described runtime value")),
        Tm::Field { t, f } => {
            let Shape::Record { fields, .. } = shape_of(l, bound, t)? else {
                return Err(format!("a field {f} of a value that is not a struct"));
            };
            lookup(&fields, f.as_str())
                .cloned()
                .ok_or_else(|| format!("no field {f}"))
        }
        Tm::SetField { t, .. } => shape_of(l, bound, t),
        Tm::Record { s, .. } | Tm::Variant { s, .. } => Ok(s.clone()),
        _ => Err("the type of this term is not a struct's snapshot type".into()),
    }
}

fn var_index(names: &[String], depth: u32, x: &str) -> Result<u32, String> {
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
pub fn lower_closed(t: &Tm) -> Result<Term, String> {
    lower(&[], &[], &[], &[], t)
}

/// A term under binders named `names`, outermost first: a variable named
/// by one of them is that binder's index.
pub fn lower_under(names: &[String], t: &Tm) -> Result<Term, String> {
    lower(&[], &[], names, &[], t)
}

fn lower(
    inds: &[Inductive],
    l: &[(String, LogicalTy)],
    names: &[String],
    bound: &[Option<Shape>],
    t: &Tm,
) -> Result<Term, String> {
    let lo = |t: &Tm| lower(inds, l, names, bound, t).map(Box::new);
    // Under a binder, the binder's domain is known for its snapshot shape.
    let under = |domain: &Tm, t: &Tm| {
        let mut inner = bound.to_vec();
        inner.push(match domain {
            Tm::ShapeTy { s } => Some(s.clone()),
            _ => None,
        });
        lower(inds, l, names, &inner, t).map(Box::new)
    };
    Ok(match t {
        Tm::Var { x } => Term::Bound {
            index: var_index(names, bound.len() as u32, x)?,
        },
        Tm::Bound { i } => Term::Bound { index: *i },
        Tm::Sort { u } => Term::Sort { level: *u },
        Tm::Const { name, levels } => kc(name, levels),
        Tm::App { f, a } => Term::App {
            r#fn: lo(f)?,
            arg: lo(a)?,
        },
        Tm::Lam { domain, body } => Term::Lam {
            domain: lo(domain)?,
            body: under(domain, body)?,
        },
        Tm::Pi { domain, body } => Term::Pi {
            domain: lo(domain)?,
            body: under(domain, body)?,
        },
        Tm::LetE { ty, value, body } => Term::LetE {
            r#type: lo(ty)?,
            value: lo(value)?,
            body: under(ty, body)?,
        },
        Tm::Nat { n } => Term::Nat { value: n.clone() },
        Tm::Field { t: inner, f } => {
            let Shape::Record { name, fields } = shape_of(l, bound, inner)? else {
                return Err(format!("a field {f} of a value that is not a struct"));
            };
            let i = fields
                .iter()
                .position(|e| &e.0 == f)
                .ok_or_else(|| format!("no field {f}"))?;
            let types = fields
                .iter()
                .map(|e| lower_shape(inds, l, names, bound, &e.1))
                .collect::<Result<Vec<_>, _>>()?;
            let tail = runtime_model::marker(&origin(&name))?.0;
            runtime_model::project(&types, &tail, lower(inds, l, names, bound, inner)?, i)?
        }
        Tm::SetField { t: inner, f, v } => {
            let s = shape_of(l, bound, inner)?;
            let Shape::Record { fields, .. } = &s else {
                return Err(format!("a field {f} of a value that is not a struct"));
            };
            if !fields.iter().any(|e| &e.0 == f) {
                return Err(format!("no field {f}"));
            }
            let values = fields
                .iter()
                .map(|e| {
                    if &e.0 == f {
                        (**v).clone()
                    } else {
                        Tm::Field {
                            t: inner.clone(),
                            f: e.0.clone(),
                        }
                    }
                })
                .collect();
            lower(
                inds,
                l,
                names,
                bound,
                &Tm::Record {
                    s: s.clone(),
                    values,
                },
            )?
        }
        Tm::Record { s, values } => {
            let Shape::Record { name, fields } = s else {
                return Err("a struct value of a type that is not a struct".into());
            };
            let types = fields
                .iter()
                .map(|e| lower_shape(inds, l, names, bound, &e.1))
                .collect::<Result<Vec<_>, _>>()?;
            let values = values
                .iter()
                .map(|v| lower(inds, l, names, bound, v))
                .collect::<Result<Vec<_>, _>>()?;
            let (tail, unit) = runtime_model::marker(&origin(name))?;
            runtime_model::product_value(&types, tail, &values, unit)?
        }
        Tm::Variant { s, v, values } => {
            let Shape::Enum { variants, .. } = s else {
                return Err("an enum value of a type that is not an enum".into());
            };
            let i = variants
                .iter()
                .position(|e| &e.0 == v)
                .ok_or_else(|| format!("no variant {v}"))?;
            let payloads = variants
                .iter()
                .map(|e| payload_types(inds, l, names, bound, &e.1))
                .collect::<Result<Vec<_>, _>>()?;
            let values = values
                .iter()
                .map(|v| lower(inds, l, names, bound, v))
                .collect::<Result<Vec<_>, _>>()?;
            runtime_model::enum_payload_value(&payloads, i, &values)?
        }
        Tm::IsBool { t: inner, value } => kapps(
            kc("Eq", &[1]),
            [
                kc("Bool", &[]),
                lower(inds, l, names, bound, inner)?,
                kc(if *value { "Bool.true" } else { "Bool.false" }, &[]),
            ],
        ),
        Tm::ShapeTy { s } => lower_shape(inds, l, names, bound, s)?,
        Tm::Cases { s, t, r, arms } => {
            let Shape::Enum { variants, .. } = s else {
                return Err("a case analysis of a value that is not an enum".into());
            };
            let payloads = variants
                .iter()
                .map(|e| payload_types(inds, l, names, bound, &e.1))
                .collect::<Result<Vec<_>, _>>()?;
            let arms = arms
                .iter()
                .map(|a| lower(inds, l, names, bound, a))
                .collect::<Result<Vec<_>, _>>()?;
            runtime_model::enum_cases(
                &payloads,
                &lower(inds, l, names, bound, r)?,
                &arms,
                lower(inds, l, names, bound, t)?,
            )?
        }
        Tm::Model { t: inner, r } => {
            let s = shape_of(l, bound, inner)?;
            let shape = lowered(inds, l, names, bound, &s)?;
            let value = lower(inds, l, names, bound, inner)?;
            model_term(inds, &shape, value, &lower(inds, l, names, bound, r)?)?
        }
        Tm::Unrepresented { what } => {
            return Err(format!("{what} is not represented in the kernel logic"));
        }
        Tm::Hole { .. } => return Err("a proof is left to find".to_string()),
        Tm::Now { x, .. } => return Err(format!("the value of {x} here is left to fill in")),
    })
}

fn lower_shape(
    inds: &[Inductive],
    l: &[(String, LogicalTy)],
    names: &[String],
    bound: &[Option<Shape>],
    s: &Shape,
) -> Result<Term, String> {
    match s {
        Shape::Scalar { r#type } => lower(inds, l, names, bound, r#type),
        Shape::Record { name, fields } => {
            let types = fields
                .iter()
                .map(|e| lower_shape(inds, l, names, bound, &e.1))
                .collect::<Result<Vec<_>, _>>()?;
            runtime_model::product_type(&types, runtime_model::marker(&origin(name))?.0)
        }
        Shape::Enum { variants, .. } => {
            let payloads = variants
                .iter()
                .map(|e| payload_types(inds, l, names, bound, &e.1))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(runtime_model::enum_payload_type(&payloads)?)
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

fn lowered(
    inds: &[Inductive],
    l: &[(String, LogicalTy)],
    names: &[String],
    bound: &[Option<Shape>],
    s: &Shape,
) -> Result<Lowered, String> {
    let all = |fields: &[(String, Shape)]| {
        fields
            .iter()
            .map(|e| lowered(inds, l, names, bound, &e.1))
            .collect::<Result<Vec<_>, _>>()
    };
    let kind = match s {
        Shape::Scalar { r#type } => LoweredKind::Scalar {
            model_of: match &**r#type {
                Tm::Var { x } if names.contains(&model_fn_name(x)) => Some(lower(
                    inds,
                    l,
                    names,
                    bound,
                    &Tm::Var {
                        x: model_fn_name(x),
                    },
                )?),
                _ => None,
            },
        },
        Shape::Record { name, fields } => LoweredKind::Record {
            fields: all(fields)?,
            tail: runtime_model::marker(&origin(name))?.0,
        },
        Shape::Enum { variants, .. } => LoweredKind::Enum {
            variants: variants
                .iter()
                .map(|(_, p)| match p {
                    Shape::Record { fields, .. } => all(fields),
                    _ => Err("a payload that is not a record".to_string()),
                })
                .collect::<Result<_, _>>()?,
        },
    };
    Ok(Lowered {
        ty: lower_shape(inds, l, names, bound, s)?,
        kind,
    })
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
fn ctors_at(inds: &[Inductive], r: &Term) -> Result<CtorsAt, String> {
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
fn model_term(inds: &[Inductive], x: &Lowered, value: Term, r: &Term) -> Result<Term, String> {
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
        LoweredKind::Enum { variants } => {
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
            Ok(runtime_model::enum_cases(&payloads, r, &arms, value)?)
        }
    }
}

/// The types of a payload's components.
fn payload_types(
    inds: &[Inductive],
    l: &[(String, LogicalTy)],
    names: &[String],
    bound: &[Option<Shape>],
    s: &Shape,
) -> Result<Vec<Term>, String> {
    let Shape::Record { fields, .. } = s else {
        return Err("a payload that is not a record".into());
    };
    fields
        .iter()
        .map(|e| lower_shape(inds, l, names, bound, &e.1))
        .collect()
}

fn lower_ty(
    inds: &[Inductive],
    l: &[(String, LogicalTy)],
    names: &[String],
    bound: &[Option<Shape>],
    a: &LogicalTy,
) -> Result<Term, String> {
    match a {
        LogicalTy::Ty { r#type } => lower(inds, l, names, bound, r#type),
        LogicalTy::Snap { s } => lower_shape(inds, l, names, bound, s),
        LogicalTy::Perm { name, .. } => Err(format!(
            "the permission type {name} is not a type of the kernel"
        )),
        LogicalTy::Root { .. } => Err("a root permission type is not a type of the kernel".into()),
        LogicalTy::None => Err("a type that is not represented in the kernel logic".into()),
        LogicalTy::Defined { r#type, .. } => lower_ty(inds, l, names, bound, r#type),
    }
}

/// The record shape of a tuple or a payload: its components named by
/// position (`Kernel.positional`).
pub fn positional(name: &str, shapes: Vec<Shape>) -> Shape {
    Shape::Record {
        name: name.into(),
        fields: shapes
            .into_iter()
            .enumerate()
            .map(|(i, s)| (i.to_string(), s))
            .collect(),
    }
}
