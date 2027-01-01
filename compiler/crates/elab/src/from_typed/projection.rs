use super::Env;
use proverb_typed as t;

impl Env {
    /// Whether `callee` is std's `Index::index` or `IndexMut::index_mut`,
    /// which `v[i]` calls, of an implementation known here.
    pub(super) fn indexes(&self, d: &t::TypedDecl, callee: &t::Callee) -> bool {
        matches!(
            d.path_of(callee.item),
            "std::ops::Index::index" | "std::ops::IndexMut::index_mut"
        ) && matches!(callee.impls.first(), Some(t::ImplRef::Impl { .. }))
    }

    pub(super) fn projects_element(&self, d: &t::TypedDecl, callee: &t::Callee) -> bool {
        let Some(m) = self.members.get(d.path_of(callee.item)) else {
            return false;
        };
        let Some(t::ImplRef::Impl { path, .. }) = callee.impls.first() else {
            return false;
        };
        self.impl_members
            .get(d.path_of(*path))
            .and_then(|members| members.get(&m.name))
            .is_some_and(|path| self.element_projections.contains(path))
    }
}
