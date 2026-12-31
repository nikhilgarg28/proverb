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
        f.gives
            .iter()
            .filter(|g| g.mode.is_val() && self.value_entry(g.ty))
            .collect()
    }
}
