//! The entries of a contract that are values (`fn.contract.entries`).
use super::*;

impl Types<'_> {
    /// A `needs` or `gives` entry that is a value: an ordinary parameter
    /// or part of the result, erased only when its type is. A
    /// proposition is not.
    pub(super) fn value_entry(&self, ty: t::TyId) -> bool {
        matches!(self.d.ty(ty), t::Ty::Adt { .. })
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
