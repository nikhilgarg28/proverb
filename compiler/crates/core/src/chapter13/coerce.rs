//! Structural comparison for coerce.match (RFC 0111). The result is a
//! derivation, not just a boolean. Each step determines what to prove
//! about a value and which equations a successful conversion gives.
mod route;
pub(super) mod rules;
use super::{Len, Ty, kernel::Kernel, lookup::declared};
use proverb_store::terms::Store;
pub use route::propose;
pub(super) use route::store_free;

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

/// The exact sequence determines each offset under C layout. Include
/// final size and alignment to account for explicit over-alignment.
/// Neither field names nor bytes in the gaps identify the record.
type RecordKey = ((u128, u128), Vec<Ty>);

impl At<'_, '_> {
    fn record_key(&mut self, ty: &Ty) -> Option<RecordKey> {
        use super::{
            layout,
            protection::{self, Treatment},
        };
        let Ty::Named { name, .. } = ty else {
            return None;
        };
        let d = declared(&self.kernel.program.structs, name)?;
        if !d.proofs.is_empty()
            || !d.indices.is_empty()
            || d.coerce_field.is_some()
            || !protection::record(self.kernel, self.store, self.module, ty)?.is_empty()
        {
            return None;
        }
        let fields = self.kernel.fields_of_named(self.store, ty)?;
        let mut types = Vec::with_capacity(fields.len());
        for (_, t) in fields {
            if protection::treatment(&t) != Treatment::Data
                && !matches!(&t, Ty::Tuple {elems, ..} if elems.is_empty())
            {
                return None;
            }
            types.push(t);
        }
        let extent = layout::dimensions(&mut self.kernel.layout_declarations(self.store), ty)?;
        Some((extent, types))
    }
}

impl Context for At<'_, '_> {
    fn field(&mut self, ty: &Ty) -> Option<Ty> {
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
        self.kernel
            .fields_of_named(self.store, ty)?
            .get(i)
            .map(|(_, t)| t.clone())
    }

    fn same_type_id(&self, a: &Ty, b: &Ty) -> bool {
        either(self.equal, a, b)
    }

    fn coerces(&self, a: &Ty, b: &Ty) -> bool {
        either(self.known, a, b)
    }

    fn records(&mut self, a: &Ty, b: &Ty) -> bool {
        self.record_key(a)
            .is_some_and(|key| self.record_key(b) == Some(key))
    }
}

/// Keep the inner types for the diagnostic when no row applies.
pub type Mismatch = Box<(Ty, Ty)>;

fn direct(cx: &mut impl Context, a: &Ty, b: &Ty) -> Option<Step> {
    if a == b {
        Some(Step::Identical)
    } else if cx.same_type_id(a, b) {
        Some(Step::TypeId)
    } else {
        None
    }
}

fn chain(cx: &mut impl Context, ty: &Ty) -> Option<Vec<Ty>> {
    let mut out = Vec::new();
    let mut next = cx.field(ty);
    while let Some(field) = next {
        // Source validity excludes an infinitely nested value. Stop on
        // a cycle during error recovery as well.
        if &field == ty || out.contains(&field) {
            return None;
        }
        next = cx.field(&field);
        out.push(field);
    }
    Some(out)
}

fn fields(cx: &mut impl Context, a: &Ty, b: &Ty) -> Option<Result<Step, Mismatch>> {
    let left = chain(cx, a)?;
    let right = chain(cx, b)?;
    if left.is_empty() && right.is_empty() {
        return None;
    }
    let wrap = |i: usize, j: usize, step| {
        let target = (0..j).fold(step, |s, _| Step::Field(Side::Target, Box::new(s)));
        (0..i).fold(target, |s, _| Step::Field(Side::Source, Box::new(s)))
    };
    for (i, x) in std::iter::once(a).chain(&left).enumerate() {
        for (j, y) in std::iter::once(b).chain(&right).enumerate() {
            if let Some(s) = direct(cx, x, y) {
                return Some(Ok(wrap(i, j, s)));
            }
        }
    }
    let inner = compare(cx, left.last().unwrap_or(a), right.last().unwrap_or(b));
    Some(inner.map(|s| wrap(left.len(), right.len(), s)))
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

pub fn compare(cx: &mut impl Context, a: &Ty, b: &Ty) -> Result<Step, Mismatch> {
    if let Some(s) = direct(cx, a, b) {
        return Ok(s);
    }
    let mut mismatch = None;
    let elements = match (a, b) {
        (Ty::Array { elem: x, len: m }, Ty::Array { elem: y, len: n }) if m == n => Some((x, y)),
        (Ty::Slice { elem: x }, Ty::Slice { elem: y }) => Some((x, y)),
        _ => None,
    };
    if let Some((x, y)) = elements {
        match compare(cx, x, y) {
            Ok(s) => return Ok(Step::Elements(Box::new(s))),
            Err(pair) => mismatch = Some(pair),
        }
    }
    if let Some(step) = fields(cx, a, b) {
        match step {
            Ok(s) => return Ok(s),
            Err(pair) => mismatch = Some(pair),
        }
    }
    for (side, nested, flat) in [(Side::Source, a, b), (Side::Target, b, a)] {
        if let Some((leaf, n, elem)) = group(nested, flat) {
            let (x, y) = match side {
                Side::Source => (leaf, elem),
                Side::Target => (elem, leaf),
            };
            match compare(cx, x, y) {
                Ok(s) => return Ok(Step::Group(side, n.clone(), Box::new(s))),
                Err(pair) => mismatch = Some(pair),
            }
        }
    }
    if cx.records(a, b) {
        return Ok(Step::Record);
    }
    if cx.coerces(a, b) {
        return Ok(Step::Fact);
    }
    Err(mismatch.unwrap_or_else(|| Box::new((a.clone(), b.clone()))))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn count(n: u64) -> Len {
        Len::Lit { n }
    }

    fn array(t: Ty, n: u64) -> Ty {
        Ty::Array {
            elem: Box::new(t),
            len: count(n),
        }
    }

    fn slice(t: Ty) -> Ty {
        Ty::Slice { elem: Box::new(t) }
    }

    fn leaf(name: &str) -> Ty {
        Ty::Param { name: name.into() }
    }

    // Parameters stand for abstract types. Only these declarations and
    // explicitly entered facts are available to this test's caller.
    #[derive(Default)]
    struct Facts {
        visible: Vec<(Ty, Ty)>,
        equal: Vec<(Ty, Ty)>,
        known: Vec<(Ty, Ty)>,
    }

    impl Context for Facts {
        fn field(&mut self, t: &Ty) -> Option<Ty> {
            self.visible
                .iter()
                .find(|(x, _)| x == t)
                .map(|(_, f)| f.clone())
        }

        fn same_type_id(&self, a: &Ty, b: &Ty) -> bool {
            either(&self.equal, a, b)
        }

        fn coerces(&self, a: &Ty, b: &Ty) -> bool {
            either(&self.known, a, b)
        }
    }

    #[test]
    fn stop_at_a_shared_wrapper_before_opening_its_own_proof() {
        let (a, b, middle) = (leaf("A"), leaf("B"), leaf("Guarded"));
        let mut cx = Facts::default();
        cx.visible.extend([
            (a.clone(), middle.clone()),
            (b.clone(), middle.clone()),
            (middle, Ty::Char),
        ]);
        assert_eq!(
            compare(&mut cx, &a, &b),
            Ok(Step::Field(
                Side::Source,
                Box::new(Step::Field(Side::Target, Box::new(Step::Identical)))
            ))
        );
        cx.equal.push((b.clone(), a.clone()));
        assert_eq!(compare(&mut cx, &a, &b), Ok(Step::TypeId));
    }

    #[test]
    fn an_array_with_the_same_outer_length_can_still_need_regrouping() {
        let a = array(array(Ty::Bool, 1), 3);
        let b = array(Ty::Bool, 3);
        let mut cx = Facts::default();
        for (from, to, side) in [(&a, &b, Side::Source), (&b, &a, Side::Target)] {
            assert_eq!(
                compare(&mut cx, from, to),
                Ok(Step::Group(side, count(1), Box::new(Step::Identical)))
            );
        }
        assert!(compare(&mut cx, &array(array(Ty::Bool, 0), 3), &array(Ty::Bool, 0)).is_err());
        assert!(compare(&mut cx, &slice(array(Ty::Bool, 0)), &slice(Ty::Bool)).is_err());
        let too_large = array(array(Ty::Bool, 2), 1 << 63);
        assert!(compare(&mut cx, &too_large, &array(Ty::Bool, 0)).is_err());
    }

    #[test]
    fn only_a_given_fact_opens_an_opaque_pair() {
        let mut cx = Facts::default();
        let (a, b) = (leaf("Private"), leaf("Public"));
        let left = slice(array(a.clone(), 4));
        let right = slice(b.clone());
        let mismatch = compare(&mut cx, &left, &right).unwrap_err();
        assert_eq!(*mismatch, (a, b));
        cx.known.push((right.clone(), left.clone()));
        assert_eq!(compare(&mut cx, &left, &right), Ok(Step::Fact));
    }

    fn wrapper(name: &str, t: Ty) -> Ty {
        Ty::Named {
            name: name.into(),
            args: vec![t],
            indices: vec![],
            evidence: Default::default(),
        }
    }

    fn declarations() -> crate::chapter13::Program {
        use crate::chapter13::{Program, StructDecl, TyParam};
        let mut p = Program::default();
        for name in ["Local", "Outer", "Public"] {
            p.structs.push(StructDecl {
                fixed_layout: false,
                name: name.into(),
                c_abi: false,
                coerce_field: Some(1),
                type_params: vec![TyParam {
                    name: "T".into(),
                    r#const: false,
                    bounds: vec![],
                    maybe_linear: true,
                    copy: false,
                    byte_extent: false,
                    phantom: false,
                }],
                indices: vec![],
                proof_indices: vec![],
                fields: vec![
                    (
                        "empty".into(),
                        Ty::Tuple {
                            elems: vec![],
                            proofs: vec![],
                        },
                    ),
                    ("inner".into(), leaf("T")),
                ],
                proofs: vec![],
                plain: true,
                linear: false,
                copy: false,
                drop: None,
                model: None,
                own: None,
                phantom: false,
                sealed: (name == "Local").then(|| "vault".into()),
                align: None,
            });
        }
        p
    }

    #[test]
    fn visibility_applies_before_instantiation_and_on_each_side() {
        let p = declarations();
        let mut st = Store::new();
        let k = Kernel::new(&mut st, &p);
        let mut cx = At {
            kernel: &k,
            store: &mut st,
            module: Some("vault2"),
            equal: &[],
            known: &[],
        };
        let unit = Ty::Tuple {
            elems: vec![],
            proofs: vec![],
        };
        let secret = wrapper("Local", unit.clone());
        let wrapped = wrapper("Public", secret.clone());
        assert_eq!(
            *compare(&mut cx, &wrapped, &unit).unwrap_err(),
            (secret.clone(), unit.clone())
        );
        assert!(compare(&mut cx, &wrapped, &secret).is_ok());
        assert!(compare(&mut cx, &unit, &wrapped).is_err());
        cx.module = Some("vault::inner");
        assert!(compare(&mut cx, &unit, &wrapped).is_ok());
        assert!(compare(&mut cx, &wrapped, &unit).is_ok());
    }

    #[test]
    fn compare_with_the_list_of_parts_for_one_join_or_cut() {
        // A deliberately slow oracle. Expand each type alone, with no
        // pairwise steps or arithmetic comparisons between lengths.
        fn parts(t: &Ty) -> Vec<Ty> {
            match t {
                Ty::Named { args, .. } => parts(&args[0]),
                Ty::Array {
                    elem,
                    len: Len::Lit { n },
                } => (0..*n).flat_map(|_| parts(elem)).collect(),
                _ => vec![t.clone()],
            }
        }
        fn wrap(mut t: Ty, n: u64) -> Ty {
            for i in 0..n {
                t = wrapper(if i % 2 == 0 { "Public" } else { "Outer" }, t);
            }
            t
        }
        let p = declarations();
        let mut st = Store::new();
        let k = Kernel::new(&mut st, &p);
        let mut cx = At {
            kernel: &k,
            store: &mut st,
            module: None,
            equal: &[],
            known: &[],
        };
        let mut seed = 111u64;
        let mut next = |limit| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 32) % limit
        };
        for _ in 0..10000 {
            let (n, m) = (1 + next(5), 1 + next(5));
            let atom = if next(2) == 0 { Ty::Char } else { Ty::Bool };
            let other = if next(4) == 0 {
                Ty::Ptr {
                    target: Box::new(atom.clone()),
                }
            } else {
                atom.clone()
            };
            let count = n * m + u64::from(next(4) == 0);
            let a = wrap(array(array(wrap(atom, next(4)), n), m), next(4));
            let b = wrap(array(wrap(other, next(4)), count), next(4));
            let expected = parts(&a) == parts(&b);
            assert_eq!(
                compare(&mut cx, &a, &b).is_ok(),
                expected,
                "{a:?} and {b:?}"
            );
            assert_eq!(
                compare(&mut cx, &b, &a).is_ok(),
                expected,
                "{b:?} and {a:?}"
            );
        }
    }
}
