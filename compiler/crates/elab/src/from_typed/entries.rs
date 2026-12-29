//! The entries of a contract that are values (`fn.contract.entries`).
use super::*;

/// A `needs` or `gives` entry that is a value: an ordinary parameter
/// or part of the result, erased only when its type is. A
/// proposition is not.
pub(super) fn value_entry(d: &t::TypedDecl, ty: t::TyId) -> bool {
    !t::is_evidence(&d.tys, ty)
        && !matches!(
            d.ty(ty),
            t::Ty::Arrow { .. }
                | t::Ty::Nat
                | t::Ty::IntLogic
                | t::Ty::Prop
                | t::Ty::Proof(_)
                | t::Ty::Snap(_)
                | t::Ty::Infer
        )
}

impl Types<'_> {
    pub(super) fn value_entry(&self, ty: t::TyId) -> bool {
        value_entry(self.d, ty)
    }

    /// Whether `ty` is the unit, which a call supplies when its entry is
    /// omitted (`fn.contract.unit`).
    pub(super) fn unit_entry(&self, ty: t::TyId) -> bool {
        matches!(self.d.ty(ty), t::Ty::Tuple(parts) if parts.is_empty())
    }

    /// The entries of `f`'s `needs` that stay Core `needs` entries, in
    /// order: every one but the values, which are parameters.
    pub(super) fn contract_needs<'f>(&self, f: &'f t::FnDecl) -> Vec<&'f t::Need> {
        f.needs.iter().filter(|q| !self.value_entry(q.ty)).collect()
    }

    /// The value entries of `f`'s `gives`, in order: the parts of its
    /// result after the written one.
    pub(super) fn value_gives<'f>(&self, f: &'f t::FnDecl) -> Vec<&'f t::Give> {
        f.gives.iter().filter(|g| self.value_entry(g.ty)).collect()
    }
}

/// The written binders before a conjunction and on its right. A read can
/// give the latter an extra premise in Core. Only the declaration knows
/// whether that premise was written. Keep counts, never the expressions
/// or their runtime places, in the caller's dependency on the signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(super) struct Conjunction {
    pub before: usize,
    pub right: usize,
}

fn binders(mut e: &t::Expr) -> (usize, &t::Expr) {
    let mut n = 0;
    loop {
        match &e.kind {
            t::ExprKind::Quant {
                quantifier: t::Quantifier::Forall,
                binders,
                body,
            } => {
                n += binders.len();
                e = body;
            }
            t::ExprKind::LogicOp {
                op: t::LogicOp::Implies,
                args,
            } if args.len() == 2 => {
                n += 1;
                e = &args[1];
            }
            _ => return (n, e),
        }
    }
}

impl Conjunction {
    /// A result match can expose a different statement in each arm. Only
    /// carry one shape when every arm which could be a conjunction agrees.
    /// Unknown proposition parameters and nested matches need a written type.
    fn given(e: &t::Expr) -> Option<Self> {
        use t::{ExprKind as E, LogicOp as O};
        let mut found = None;
        let mut visit = |e: &t::Expr| {
            let (before, result) = binders(e);
            match &result.kind {
                E::LogicOp { op: O::And, args } => {
                    let [_, rhs] = args.as_slice() else {
                        return None;
                    };
                    let (right, last) = binders(rhs);
                    // These lower to a fixed head. A proposition variable
                    // might acquire more binders after substitution.
                    if !matches!(
                        last.kind,
                        E::LogicOp {
                            op: O::StrictEq
                                | O::Eq
                                | O::Le
                                | O::Lt
                                | O::Ge
                                | O::Gt
                                | O::And
                                | O::Or
                                | O::Iff,
                            ..
                        } | E::Lit(_)
                    ) {
                        return None;
                    }
                    let shape = Self { before, right };
                    if found.replace(shape).is_some_and(|old| old != shape) {
                        return None;
                    }
                }
                E::LogicOp { op: O::Iff, .. } => return None,
                E::LogicOp { .. } | E::Lit(_) => {}
                _ => return None,
            }
            Some(())
        };
        match &e.kind {
            E::Match { arms, .. } => {
                for arm in arms {
                    visit(&arm.body)?;
                }
            }
            _ => visit(e)?,
        }
        found
    }

    pub(super) fn outputs(d: &t::TypedDecl, f: &t::FnDecl) -> Vec<Option<Self>> {
        let mut shapes = Vec::new();
        for (slot, g) in f.gives.iter().filter(|g| !g.at_release).enumerate() {
            if let t::Ty::Proof(p) = d.ty(g.ty)
                && let Some(shape) = Self::given(d.term(*p))
            {
                shapes.resize(slot + 1, None);
                shapes[slot] = Some(shape);
            }
        }
        shapes
    }

    /// Read the immediate binding. An alias or partial application stores
    /// its own count, so later uses never have to chase initializers.
    pub(super) fn after(e: &t::Expr, shapes: &FxMap<t::LocalId, Self>) -> Option<Self> {
        let (source, passed) = match &e.kind {
            t::ExprKind::ApplyProof { proof, args } => (proof.as_ref(), args.len()),
            _ => (e, 0),
        };
        let mut shape = *shapes.get(&logic::named_local(source)?)?;
        shape.before = shape.before.checked_sub(passed)?;
        Some(shape)
    }
}
