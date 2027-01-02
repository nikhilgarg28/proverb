//! What the proof fields of a struct say of its numbers (`layout.spare.read`),
//! as conditions with their proofs (`core.check.spare`).
//!
//! A proof field is read as it is written: its `&&`s and its comparisons of
//! one field with a bound. Each comparison is a part of the proof, and the
//! condition, the same on `Int`, follows from that part by arithmetic.

use proverb_core::chapter13 as c;
use proverb_core::chapter13::conditions::{BoundOp, Condition, NumBound};
use proverb_core::chapter13::terms::mk;
use proverb_store::terms::Store;
use proverb_target::layout::Compare;
use proverb_typed as t;

use c::Tm;

/// A struct whose proof fields are read.
pub(super) struct Reading<'a> {
    pub d: &'a t::TypedDecl,
    pub s: &'a t::StructDecl,
    /// Its fields in the core, in the same order.
    pub fields: &'a [(String, c::Ty)],
    /// Where the struct is read at an integer type for one of its type
    /// parameters: that parameter, and the struct at the type.
    pub given: Option<(&'a str, c::Ty)>,
}

/// `Zeroable::zero_value`, which a bound may name.
const ZERO: &str = "std::num::Zeroable::zero_value";

/// A comparison of the field at a position with a bound.
type Read = (usize, Compare, NumBound);

impl Reading<'_> {
    pub fn conditions(&self, st: &mut Store) -> Vec<Condition> {
        let mut out = vec![];
        for (f, (name, ty)) in self.s.fields.iter().zip(self.fields) {
            let (
                t::Ty::Proof(p),
                c::Ty::Logical {
                    ty: c::LogicalTy::Ty { r#type },
                    ..
                },
            ) = (&self.d.tys[f.ty.0 as usize], ty)
            else {
                continue;
            };
            let proof = mk::var(st, SNAPSHOT);
            let proof = mk::field(st, proof, name);
            let read = &self.d.terms[p.0 as usize];
            if let Some(prop) = self.at_given(st, read, *r#type) {
                self.part(st, read, prop, proof, &mut out);
            }
        }
        out
    }

    /// The type of the field at this position here, if it is an integer.
    fn int(&self, field: usize) -> Option<(u32, bool)> {
        let ty = match (&self.fields.get(field)?.1, &self.given) {
            (c::Ty::Param { name }, Some((a, c::Ty::Named { args, .. }))) if **name == **a => {
                let at = (self.s.type_params.iter()).position(|p| p.name == *a)?;
                args.get(at)?
            }
            (ty, _) => ty,
        };
        match ty {
            &c::Ty::Int { width, signed, .. } => Some((width, signed)),
            _ => None,
        }
    }

    /// `prop`, what `e` is in the core, at the integer type given. A comparison
    /// with the type's zero is written with the number 0, which the one that
    /// `zero_value` gives converts to. None if the parameter stands elsewhere.
    fn at_given(&self, st: &mut Store, e: &t::Expr, prop: Tm) -> Option<Tm> {
        use t::LogicOp::*;
        let Some((a, _)) = &self.given else {
            return Some(prop);
        };
        let model = format!("{a}::");
        if !prop.any_var(st, &|x| x.starts_with(&model)) {
            return Some(prop);
        }
        let t::ExprKind::LogicOp { op, args } = &e.kind else {
            return None;
        };
        let not = |st: &mut Store, p| {
            let no = mk::c(st, "False", &[]);
            mk::pi(st, p, no)
        };
        match (op, &args[..]) {
            (And, [x, y]) => {
                let [p, q] = mk::args_of(st, prop, "And")?;
                let (p, q) = (self.at_given(st, x, p)?, self.at_given(st, y, q)?);
                let f = mk::c(st, "And", &[]);
                Some(c::kernel::apps(st, f, [p, q]))
            }
            (Not, [x]) => {
                // `prop` is `p -> False`, and only `p` is looked at
                let p = self.at_given(st, x, prop)?;
                Some(not(st, p))
            }
            (Eq | StrictEq | Ne | StrictNe, [x, y]) => {
                let field = self.number(x).or_else(|| self.number(y))?;
                let (width, signed) = self.int(field)?;
                let side = |st: &mut Store, e: &t::Expr| {
                    if self.number(e) == Some(field) {
                        let x = mk::var(st, &self.fields[field].0);
                        return Some(c::kernel::int_model_of(st, width, signed, x));
                    }
                    let zero = self.zero(e).then(|| mk::nat(st, 0u32))?;
                    Some(match signed {
                        true => {
                            let f = mk::c(st, "Int.ofNat", &[]);
                            c::kernel::apps(st, f, [zero])
                        }
                        false => zero,
                    })
                };
                let (x, y) = (side(st, x)?, side(st, y)?);
                let ty = mk::c(st, if signed { "Int" } else { "Nat" }, &[]);
                let f = mk::c(st, "Eq", &[1]);
                let same = c::kernel::apps(st, f, [ty, x, y]);
                Some(match op {
                    Eq | StrictEq => same,
                    _ => not(st, same),
                })
            }
            _ => None,
        }
    }

    /// Whether `e` is the zero of the parameter that is an integer here.
    fn zero(&self, e: &t::Expr) -> bool {
        let t::ExprKind::Call { callee, .. } = &e.kind else {
            return false;
        };
        let of = (callee.types.first()).map(|t| &self.d.tys[t.0 as usize]);
        self.d.path_of(callee.item) == ZERO
            && matches!((of, &self.given), (Some(t::Ty::Param(b)), Some((a, _))) if b == a)
    }

    /// The conditions that the proposition `e` lists: `prop` in the core,
    /// with the proof `proof`.
    fn part(&self, st: &mut Store, e: &t::Expr, prop: Tm, proof: Tm, out: &mut Vec<Condition>) {
        if let t::ExprKind::LogicOp {
            op: t::LogicOp::And,
            args,
        } = &e.kind
            && let [a, b] = &args[..]
            && let Some([p, q]) = mk::args_of(st, prop, "And")
        {
            for (e, prop, side) in [(a, p, "And.left"), (b, q, "And.right")] {
                let f = mk::c(st, side, &[]);
                let proof = c::kernel::apps(st, f, [p, q, proof]);
                self.part(st, e, prop, proof, out);
            }
            return;
        }
        let Some((field, compare, bound)) = self.comparison(e) else {
            return;
        };
        // a field of an integer type is read once, with nothing given
        if self.given.is_some() && matches!(self.fields[field].1, c::Ty::Int { .. }) {
            return;
        }
        out.extend(self.proved(st, field, compare, bound, prop, proof));
    }

    fn comparison(&self, e: &t::Expr) -> Option<Read> {
        use t::LogicOp::*;
        let t::ExprKind::LogicOp { op, args } = &e.kind else {
            return None;
        };
        if let (Not, [inner]) = (op, &args[..]) {
            if matches!(&inner.kind, t::ExprKind::LogicOp { op: Not, .. }) {
                return None;
            }
            let (field, compare, bound) = self.comparison(inner)?;
            return Some((field, opposite(compare), bound));
        }
        let compare = match op {
            Lt => Compare::Lt,
            Le => Compare::Le,
            Gt => Compare::Gt,
            Ge => Compare::Ge,
            Eq | StrictEq => Compare::Eq,
            Ne | StrictNe => Compare::Ne,
            _ => return None,
        };
        let [a, b] = &args[..] else { return None };
        match (self.number(a), self.number(b)) {
            (Some(field), None) => Some((field, compare, self.bound(b)?)),
            (None, Some(field)) => Some((field, turned(compare), self.bound(a)?)),
            _ => None,
        }
    }

    /// The field of an integer type that `e` is.
    fn number(&self, e: &t::Expr) -> Option<usize> {
        match &e.kind {
            t::ExprKind::Model(e) | t::ExprKind::ToInt(e) => self.number(e),
            t::ExprKind::Local(x) => {
                let field = (x.0 as usize).checked_sub(self.s.indices.len())?;
                self.int(field).map(|_| field)
            }
            _ => None,
        }
    }

    fn bound(&self, e: &t::Expr) -> Option<NumBound> {
        use t::LogicOp::*;
        let boxed = |e: &t::Expr| self.bound(e).map(Box::new);
        Some(match &e.kind {
            t::ExprKind::Model(e) | t::ExprKind::ToInt(e) => self.bound(e)?,
            t::ExprKind::Lit(t::Lit::Int(digits)) => NumBound::Lit {
                n: digits.parse().ok()?,
            },
            t::ExprKind::ConstParam(name) => NumBound::Param {
                name: name.as_str().into(),
            },
            t::ExprKind::LogicOp { op: Neg, args } => NumBound::Neg {
                a: boxed(args.first()?)?,
            },
            t::ExprKind::LogicOp { op, args } => {
                let o = match op {
                    Add => BoundOp::Add,
                    Sub => BoundOp::Sub,
                    Mul => BoundOp::Mul,
                    Div => BoundOp::Div,
                    Rem => BoundOp::Rem,
                    Shl => BoundOp::Shl,
                    _ => return None,
                };
                let [a, b] = &args[..] else { return None };
                NumBound::Op {
                    o,
                    a: boxed(a)?,
                    b: boxed(b)?,
                }
            }
            _ if self.zero(e) => NumBound::Lit { n: 0i128.into() },
            _ => return None,
        })
    }

    /// The condition with its proof from `proof`, which proves `prop`. None
    /// where arithmetic does not find it: the field then has fewer spare values.
    fn proved(
        &self,
        st: &mut Store,
        field: usize,
        compare: Compare,
        bound: NumBound,
        prop: Tm,
        proof: Tm,
    ) -> Option<Condition> {
        let (name, ty) = &self.fields[field];
        let (width, signed) = self.int(field)?;
        let given = matches!(ty, c::Ty::Param { .. })
            .then(|| self.given.as_ref().map(|(_, t)| t.clone()))
            .flatten();
        let value = mk::var(st, name);
        let mut number = c::kernel::int_model_of(st, width, signed, value);
        if !signed {
            let f = mk::c(st, "Int.ofNat", &[]);
            number = c::kernel::apps(st, f, [number]);
        }
        let mut found = Condition {
            field: name.clone(),
            given,
            compare,
            bound,
            proof,
        };
        let goal = found.prop(st, number)?;
        let ty = |r#type| c::LogicalTy::Ty { r#type };
        let mut l = vec![];
        let nat = mk::c(st, "Nat", &[]);
        for p in self.s.type_params.iter().filter(|p| p.r#const) {
            l.push((p.name.clone(), ty(nat)));
        }
        l.push((name.clone(), ty(c::kernel::int_ty(st, width, signed))));
        l.push((FACT.to_string(), ty(prop)));
        let k = c::kernel::Kernel::new(st, c::prelude());
        let by = super::linear::prove(&k, st, &l, goal).ok()?;
        // a name of a field in the proof is that part of the snapshot
        let whole = mk::var(st, SNAPSHOT);
        let parts: Vec<_> = (self.fields.iter())
            .map(|(f, _)| (f.clone(), mk::field(st, whole, f)))
            .collect();
        let proof = proof.subst(st, &parts);
        let value = mk::field(st, whole, name);
        found.proof = by.subst(st, &[(name.clone(), value), (FACT.to_string(), proof)]);
        Some(found)
    }
}

/// The variable of a struct's snapshot in a proof of `core.check.spare`.
const SNAPSHOT: &str = c::conditions::SNAPSHOT;
/// The comparison as it is written. No source name has this form.
const FACT: &str = "%fact";

fn opposite(c: Compare) -> Compare {
    match c {
        Compare::Lt => Compare::Ge,
        Compare::Le => Compare::Gt,
        Compare::Gt => Compare::Le,
        Compare::Ge => Compare::Lt,
        Compare::Eq => Compare::Ne,
        Compare::Ne => Compare::Eq,
    }
}

/// The comparison with its sides exchanged.
fn turned(c: Compare) -> Compare {
    match c {
        Compare::Lt => Compare::Gt,
        Compare::Le => Compare::Ge,
        Compare::Gt => Compare::Lt,
        Compare::Ge => Compare::Le,
        c => c,
    }
}
