//! Structural comparison for coerce.match (RFC 0111). The result is a
//! derivation, not just a boolean. Each step determines what to prove
//! about a value and which equations a successful conversion gives.
mod route;
pub(super) mod rules;
use super::{Len, Ty, kernel::Kernel, lookup::declared};
use proverb_store::terms::Store;
pub(super) use route::store_free;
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

impl At<'_, '_> {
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
            || !self.kernel.applied(self.store, ty)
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
