//! Structural comparison for coerce.match (RFC 0111). The result is a
//! derivation, not just a boolean. Each step determines what to prove
//! about a value and which equations a successful conversion gives.
mod route;
pub(super) mod rules;
use super::{Len, Ty, kernel::Kernel, lookup::declared};
use proverb_store::terms::Store;
pub(super) use route::{field_route, store_free};
pub use route::{mismatch, propose};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Side {
    Source,
    Target,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Identical,
    TypeId,
    Record,
    Elements(Box<Step>),
    Field(Side, Box<Step>),
    /// The side containing the nested array, and its inner length.
    Group(Side, Len, Box<Step>),
    Fact,
}

/// Only the caller knows which declarations are transparent and in scope.
/// No search or unfolding is performed to find either kind of fact.
pub trait Context {
    fn field(&mut self, ty: &Ty) -> Option<Ty>;
    fn same_type_id(&self, a: &Ty, b: &Ty) -> bool;
    fn coerces(&self, a: &Ty, b: &Ty) -> bool;
    fn records(&mut self, _a: &Ty, _b: &Ty) -> bool {
        false
    }
}

/// The facts available at the entry, without an attempt at proof search.
pub struct At<'a, 'p> {
    pub kernel: &'a Kernel<'p>,
    pub store: &'a mut Store,
    pub module: Option<&'a str>,
    pub equal: &'a [(Ty, Ty)],
    pub known: &'a [(Ty, Ty)],
}

fn either(facts: &[(Ty, Ty)], a: &Ty, b: &Ty) -> bool {
    facts
        .iter()
        .any(|(x, y)| (x == a && y == b) || (x == b && y == a))
}

/// Give the caller a field and, when available, its reversible
/// projection. One guard on construction would make that projection
/// partial. In particular a zero-size field is not a proof of totality.
type RecordFields = (Option<Len>, Vec<(Ty, Ty)>);

impl At<'_, '_> {
    fn record_fields(&mut self, ty: &Ty) -> Option<RecordFields> {
        use super::{layout, protection};
        let Ty::Named { name, .. } = ty else {
            return None;
        };
        let d = declared(&self.kernel.program.structs, name)?;
        if !d.proofs.is_empty() || !d.indices.is_empty() || d.coerce_field.is_some() {
            return None;
        }
        protection::record(self.kernel, self.store, self.module, ty)?;
        {
            let mut decls = self.kernel.layout_declarations(self.store);
            layout::layout_of(&mut decls, ty)?;
            if layout::exceeds_limit(&mut decls, ty) {
                return None;
            }
        }
        let fields = self.kernel.fields_of_named(self.store, ty)?;
        let mut parts = Vec::with_capacity(fields.len());
        for (_, t) in fields {
            if matches!(t, Ty::Logical { .. }) {
                return None;
            }
            let u = self.total_field(&t).map_or_else(|| t.clone(), |(_, u)| u);
            parts.push((t, u));
        }
        Some((d.align.clone(), parts))
    }

    fn total_field(&mut self, ty: &Ty) -> Option<(String, Ty)> {
        let Ty::Named { name, .. } = ty else {
            return None;
        };
        let d = declared(&self.kernel.program.structs, name)?;
        if !d.fixed_layout || d.c_abi || !d.proofs.is_empty() || !d.indices.is_empty() {
            return None;
        }
        self.projection(ty)
    }

    fn projection(&mut self, ty: &Ty) -> Option<(String, Ty)> {
        let Ty::Named { name, .. } = ty else {
            return None;
        };
        let decl = declared(&self.kernel.program.structs, name)?;
        let i = decl.coerce_field?;
        if !decl.plain
            || decl.linear
            || decl.drop.is_some()
            || decl.phantom
            || decl.align.is_some()
            || !self.kernel.destructible(ty, self.module)
        {
            return None;
        }
        // A zero-sized field is not necessarily irrelevant. Inspect the
        // unsubstituted declaration, so W<T> still opens at T = ().
        for (j, (f, u)) in decl.fields.iter().enumerate() {
            let ignored =
                decl.proofs.contains(f) || matches!(u, Ty::Tuple { elems, .. } if elems.is_empty());
            if (j == i) == ignored {
                return None;
            }
        }
        self.kernel.fields_of_named(self.store, ty)?.get(i).cloned()
    }
}

impl Context for At<'_, '_> {
    fn field(&mut self, ty: &Ty) -> Option<Ty> {
        self.projection(ty).map(|(_, ty)| ty)
    }

    fn same_type_id(&self, a: &Ty, b: &Ty) -> bool {
        either(self.equal, a, b)
    }

    fn coerces(&self, a: &Ty, b: &Ty) -> bool {
        either(self.known, a, b)
    }

    fn records(&mut self, a: &Ty, b: &Ty) -> bool {
        let (Some((la, x)), Some((lb, y))) = (self.record_fields(a), self.record_fields(b)) else {
            return false;
        };
        la == lb && x.iter().map(|p| &p.1).eq(y.iter().map(|p| &p.1))
    }
}

/// One layer per comparison. The evidence for a symbolic length must
/// still prove positivity and, for arrays, the product equality.
fn group<'a>(outer: &'a Ty, flat: &'a Ty) -> Option<(&'a Ty, &'a Len, &'a Ty)> {
    let (inner, elem, counts) = match (outer, flat) {
        (
            Ty::Array {
                elem: nested,
                len: m,
            },
            Ty::Array { elem, len: k },
        ) => (nested, elem, Some((m, k))),
        (Ty::Slice { elem: nested }, Ty::Slice { elem }) => (nested, elem, None),
        _ => return None,
    };
    let Ty::Array { elem: leaf, len } = inner.as_ref() else {
        return None;
    };
    if matches!(len, Len::Lit { n: 0 }) {
        return None;
    }
    if let (Some((Len::Lit { n: m }, Len::Lit { n: k })), Len::Lit { n }) = (counts, len)
        && m.checked_mul(*n) != Some(*k)
    {
        return None;
    }
    Some((leaf, len, elem))
}
