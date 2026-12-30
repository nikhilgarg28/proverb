//! Quote accessible shapes into the library's closed matching function.
//! Keys are local to a single pair. They are not hashes, type identities
//! usable by a program, or evidence of any equality outside that call.
use super::{At, Context, Len, Side, Step, Ty, group};
use crate::chapter13::{
    Tm,
    terms::{Terms, View, mk},
};
use proverb_store::terms::Store;

#[derive(Default)]
struct Inputs {
    types: Vec<Ty>,
    alignments: Vec<Option<Len>>,
    fields: Vec<Ty>,
    lengths: Vec<Len>,
    fuel: usize,
}

fn key<T: Clone + Eq>(items: &mut Vec<T>, t: &T) -> usize {
    if let Some(i) = items.iter().position(|u| u == t) {
        return i;
    }
    items.push(t.clone());
    items.len() - 1
}

fn call(st: &mut Store, name: &str, args: impl IntoIterator<Item = Tm>) -> Tm {
    let f = mk::c(st, name, &[]);
    mk::apps(st, f, args)
}

/// Present the accessible field positions to Foundation. The result
/// only suggests which positions to keep. No position in this table
/// can establish either a field equality or permission to drop one.
pub(in crate::chapter13) fn field_route(
    k: &super::Kernel<'_>,
    st: &mut Store,
    left: &[(Ty, Tm, u128)],
    right: &[(Ty, Tm, u128)],
) -> Option<Vec<bool>> {
    let mut keys = vec![];
    let mut quote = |fields: &[(Ty, Tm, u128)]| {
        let mut tail = mk::c(st, "foundation::mem::Evidence.Empty", &[]);
        for (ty, _, offset) in fields.iter().rev() {
            let t = mk::nat(st, key(&mut keys, ty));
            let p = crate::chapter13::kernel::nat(st, *offset);
            tail = call(st, "foundation::mem::Evidence.Pair", [t, p, tail]);
        }
        tail
    };
    let args = [quote(left), quote(right)];
    let mut term = call(st, "foundation::mem::field_route", args);
    let mut steps = Vec::with_capacity(left.len());
    // Bound even a malformed suggestion by the input size.
    for _ in 0..=left.len() {
        let normal = k.whnf(st, &[], &term)?;
        let (head, args) = mk::spine(st, normal);
        let tag = mk::as_const(st, head)?.strip_prefix("foundation::mem::FieldRoute.")?;
        match (tag, args.as_slice()) {
            ("End", []) if steps.len() == left.len() => return Some(steps),
            ("Keep" | "Forget", [rest]) => {
                steps.push(tag == "Keep");
                term = *rest;
            }
            _ => return None,
        }
    }
    None
}

impl Inputs {
    fn shape(&mut self, cx: &mut At<'_, '_>, ty: &Ty) -> Option<Tm> {
        let mut spine = vec![];
        let mut t = ty.clone();
        let mut shape = loop {
            let id = key(&mut self.types, &t);
            if spine.contains(&id) {
                return None;
            }
            self.fuel += 1;
            let child = match &t {
                Ty::Array { elem, .. } | Ty::Slice { elem } => Some((**elem).clone()),
                _ => cx.field(&t),
            };
            let Some(child) = child else {
                let k = mk::nat(cx.store, id);
                if let Some((align, fields)) = cx.record_fields(&t) {
                    let id = mk::nat(cx.store, key(&mut self.alignments, &align));
                    let mut slots = mk::c(cx.store, "foundation::mem::Evidence.Empty", &[]);
                    for (ty, part) in fields.iter().rev() {
                        let a = mk::nat(cx.store, key(&mut self.fields, ty));
                        let b = mk::nat(cx.store, key(&mut self.fields, part));
                        slots = call(cx.store, "foundation::mem::Evidence.Pair", [a, b, slots]);
                    }
                    break call(cx.store, "foundation::mem::Shape.Record", [k, id, slots]);
                }
                break call(cx.store, "foundation::mem::Shape.Opaque", [k]);
            };
            spine.push(id);
            t = child;
        };
        let st = &mut *cx.store;
        for id in spine.into_iter().rev() {
            let k = mk::nat(st, id);
            shape = match &self.types[id] {
                Ty::Array { len, .. } => {
                    let j = mk::nat(st, key(&mut self.lengths, len));
                    let n = mk::nat(
                        st,
                        match len {
                            Len::Lit { n } => u128::from(*n) + 1,
                            Len::Param { .. } => 0,
                        },
                    );
                    call(st, "foundation::mem::Shape.Fixed", [k, j, n, shape])
                }
                Ty::Slice { .. } => call(st, "foundation::mem::Shape.Slice", [k, shape]),
                _ => call(st, "foundation::mem::Shape.Wrapper", [k, shape]),
            };
        }
        Some(shape)
    }

    fn evidence(&self, st: &mut Store, pairs: &[(Ty, Ty)]) -> Tm {
        let mut facts = mk::c(st, "foundation::mem::Evidence.Empty", &[]);
        let index = |t: &Ty| self.types.iter().position(|u| u == t);
        for (a, b) in pairs {
            if let (Some(i), Some(j)) = (index(a), index(b)) {
                let i = mk::nat(st, i);
                let j = mk::nat(st, j);
                facts = call(st, "foundation::mem::Evidence.Pair", [i, j, facts]);
            }
        }
        facts
    }
}

/// `is_closed` alone also admits a type with local term IDs. Two
/// siblings can use the same ID for different terms. Only admit keys
/// whose entire structure is independent of any store or scope.
pub(in crate::chapter13) fn store_free(t: &Ty) -> bool {
    match t {
        Ty::Int { .. } | Ty::Bool | Ty::Char | Ty::Float { .. } => true,
        Ty::Array {
            elem,
            len: Len::Lit { .. },
        }
        | Ty::Slice { elem } => store_free(elem),
        Ty::Tuple { elems, .. } => elems.iter().all(store_free),
        Ty::Ptr { target } => store_free(target),
        Ty::Named {
            args,
            indices,
            evidence,
            ..
        } => indices.is_empty() && evidence.0.is_empty() && args.iter().all(store_free),
        _ => false,
    }
}

/// Produce one suggestion, without ever treating it as a proof.
pub fn propose(cx: &mut At<'_, '_>, a: &Ty, b: &Ty) -> Option<Step> {
    // Local facts can change the preferred path, even deep inside a field.
    if !cx.equal.is_empty() || !cx.known.is_empty() {
        return evaluate(cx, a, b);
    }
    // Once Each succeeds, the two counts need only agree. The element
    // types retain *all* their lengths. Never generalize a Join or Cut,
    // including a fallback after a failed elementwise comparison.
    let key = match (a, b) {
        (Ty::Array { elem: x, len: i }, Ty::Array { elem: y, len: j }) if i == j => {
            (cx.module, true, x.as_ref(), y.as_ref())
        }
        _ => (cx.module, false, a, b),
    };
    if let Some(step) = cx.kernel.route_proposal(cx.store, key, None) {
        return Some(step);
    }
    let step = evaluate(cx, a, b)?;
    if !key.1 || matches!(step, Step::Elements(_)) {
        cx.kernel.route_proposal(cx.store, key, Some(&step));
    }
    Some(step)
}

fn evaluate(cx: &mut At<'_, '_>, a: &Ty, b: &Ty) -> Option<Step> {
    let mut inputs = Inputs::default();
    let x = inputs.shape(cx, a)?;
    let y = inputs.shape(cx, b)?;
    let fuel = mk::nat(cx.store, inputs.fuel);
    let ids = inputs.evidence(cx.store, cx.equal);
    let facts = inputs.evidence(cx.store, cx.known);
    let plan = call(
        cx.store,
        "foundation::mem::coerce_route",
        [fuel, x, y, ids, facts],
    );
    replay(cx, a, b, plan)
}

/// After a refusal, ask the library which pair failed. The only names
/// available for printing come from the caller's accessible shapes.
/// This result never participates in proof checking.
pub fn mismatch(cx: &mut At<'_, '_>, a: &Ty, b: &Ty) -> Option<(Ty, Ty)> {
    let mut inputs = Inputs::default();
    let x = inputs.shape(cx, a)?;
    let y = inputs.shape(cx, b)?;
    let fuel = mk::nat(cx.store, inputs.fuel);
    let report = call(cx.store, "foundation::mem::mismatch", [fuel, x, y]);
    let pair = cx.kernel.whnf(cx.store, &[], &report)?;
    let (head, args) = mk::spine(cx.store, pair);
    let [left, right] = args.as_slice() else {
        return None;
    };
    if mk::as_const(cx.store, head)? != "foundation::mem::Disagreement.At" {
        return None;
    }
    let mut get = |index: &Tm| {
        let id = cx.kernel.whnf(cx.store, &[], index)?;
        let View::Nat { n } = cx.store.tm_view(id) else {
            return None;
        };
        inputs
            .types
            .get(cx.store.digits(n).parse::<usize>().ok()?)
            .cloned()
    };
    Some((get(left)?, get(right)?))
}

// Check every constructor against the original types and caller facts.
// Each recursive step consumes a field, array or slice. No argument to
// a strategy (or to this function) can confer access to a private field.
fn replay(cx: &mut At<'_, '_>, a: &Ty, b: &Ty, plan: Tm) -> Option<Step> {
    let normal = cx.kernel.whnf(cx.store, &[], &plan)?;
    let (head, args) = mk::spine(cx.store, normal);
    let tag = mk::as_const(cx.store, head)?.strip_prefix("foundation::mem::Route.")?;
    match (tag, &args[..]) {
        ("Same", []) if a == b => Some(Step::Identical),
        ("ById", []) if cx.same_type_id(a, b) => Some(Step::TypeId),
        ("Record", []) => cx.records(a, b).then_some(Step::Record),
        ("Given", []) if cx.coerces(a, b) => Some(Step::Fact),
        ("Source", [p]) => {
            let x = cx.field(a)?;
            Some(Step::Field(Side::Source, Box::new(replay(cx, &x, b, *p)?)))
        }
        ("Target", [p]) => {
            let y = cx.field(b)?;
            Some(Step::Field(Side::Target, Box::new(replay(cx, a, &y, *p)?)))
        }
        ("Each", [p]) => {
            let (x, y) = match (a, b) {
                (Ty::Array { elem: x, len: i }, Ty::Array { elem: y, len: j }) if i == j => (x, y),
                (Ty::Slice { elem: x }, Ty::Slice { elem: y }) => (x, y),
                _ => return None,
            };
            Some(Step::Elements(Box::new(replay(cx, x, y, *p)?)))
        }
        ("Join", [p]) => {
            let (x, n, y) = group(a, b)?;
            Some(Step::Group(
                Side::Source,
                n.clone(),
                Box::new(replay(cx, x, y, *p)?),
            ))
        }
        ("Cut", [p]) => {
            let (y, n, x) = group(b, a)?;
            Some(Step::Group(
                Side::Target,
                n.clone(),
                Box::new(replay(cx, x, y, *p)?),
            ))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_indices_and_parameters_stay_local() {
        let mut store = Store::new();
        let pair = |ty| Ty::Tuple {
            elems: vec![Ty::Char, ty],
            proofs: vec![],
        };
        let tag = |indices| Ty::Named {
            name: "Tag".into(),
            args: vec![],
            indices,
            evidence: Default::default(),
        };
        assert!(store_free(&pair(tag(vec![]))));
        assert!(!store_free(&pair(tag(vec![mk::nat(&mut store, 1)]))));
        assert!(!store_free(&pair(Ty::Param { name: "T".into() })));
        assert!(!store_free(&Ty::Array {
            elem: Box::new(Ty::Bool),
            len: Len::Param { name: "N".into() },
        }));
    }
}
