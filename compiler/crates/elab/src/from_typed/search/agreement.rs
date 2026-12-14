//! Prove equality of two permission snapshots from their data fields.
//! Evidence fields can depend on those data. Quantify over the evidence
//! while changing the data, then specialize at the right-hand proofs.

use super::{Store, c, field_type, forward, has_type, prop, solve_t, spine};
use crate::from_typed::holes::shift;
use c::ShapeTree as S;
use c::TmTree as T;
use c::tree::{apps, bound, eq};

fn field(value: &T, f: &str) -> T {
    T::Field {
        t: Box::new(value.clone()),
        f: f.to_owned(),
    }
}

/// Given the data fields, build the dependent evidence argument types.
fn premises(evidence: &[(String, S)], data: &[T]) -> Option<Vec<T>> {
    evidence
        .iter()
        .enumerate()
        .map(|(i, (_, shape))| {
            let S::Proof { predicate } = shape else {
                return None;
            };
            Some(apps(
                shift(predicate, i as u32),
                data.iter().map(|v| shift(v, i as u32)),
            ))
        })
        .collect()
}

pub(super) fn agreement(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &T,
) -> Option<T> {
    let ("Eq", [1], args) = spine(goal)? else {
        return None;
    };
    let [ty, x, y] = args[..] else { return None };
    let T::ShapeTy {
        s: s @ S::Record { fields, name },
    } = ty
    else {
        return None;
    };
    if !k.program.records.iter().any(|r| r.name == *name) {
        return None;
    }
    if !matches!(x, T::Var { .. } | T::Field { .. })
        || !matches!(y, T::Var { .. } | T::Field { .. })
    {
        return None;
    }
    let n = fields
        .iter()
        .position(|(_, s)| matches!(s, S::Proof { .. }))
        .unwrap_or(fields.len());
    let (data, evidence) = fields.split_at(n);
    if data.is_empty() {
        return None;
    }
    let mut values: Vec<_> = data.iter().map(|(f, _)| field(x, f)).collect();
    let mut proof = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), x.clone()]);
    for domain in premises(evidence, &values)?.into_iter().rev() {
        proof = T::Lam {
            domain: Box::new(domain),
            body: Box::new(proof),
        };
    }
    // At each step the conclusion is forall h, x = { data, h }.
    // Initially the data are projections of x. At the end they are
    // projections of y. Eta and proof irrelevance handle both endpoints.
    for (i, (name, f)) in data.iter().enumerate() {
        let from = values[i].clone();
        let to = field(y, name);
        let fty = field_type(f);
        let h = solve_t(k, st, l, &eq(fty.clone(), from.clone(), to.clone()))?;
        values[i] = bound(1);
        let count = evidence.len() as u32;
        let made = T::Record {
            s: s.clone(),
            values: values
                .iter()
                .map(|v| shift(v, count))
                .chain((0..count).rev().map(bound))
                .collect(),
        };
        let mut body = eq(ty.clone(), x.clone(), made);
        for domain in premises(evidence, &values)?.into_iter().rev() {
            body = T::Pi {
                domain: Box::new(domain),
                body: Box::new(body),
            };
        }
        proof = forward(&fty, &from, &to, &h, body, proof);
        values[i] = to;
    }
    let proof = apps(proof, evidence.iter().map(|(f, _)| field(y, f)));
    let wanted = prop(st, goal);
    has_type(k, st, l, &proof, &wanted).then_some(proof)
}

// The same index can carry a different proof of its bound at the
// call and at return. Keep the element type, list and index identical.
// The final kernel check validates proof irrelevance at that bound.
fn indexed(t: &T) -> Option<[&T; 3]> {
    let ("std::logical::get" | "List.get", [], args) = spine(t)? else {
        return None;
    };
    let [ty, list, index, _] = args[..] else {
        return None;
    };
    Some([ty, list, index])
}

/// Recover the payload of a one-field variant. If two equalities state
/// u = C(x) and u = C(y), project the same field on both sides. The
/// other cases can return x since both endpoints reduce at C.
pub(super) fn payload(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &T,
) -> Option<T> {
    let ("Eq", [1], args) = spine(goal)? else {
        return None;
    };
    let [ty, x, y] = args[..] else { return None };
    let projection = |t: &T| matches!(t, T::Field { .. }) || indexed(t).is_some();
    if !projection(x) && !projection(y) {
        return None;
    }
    // One equation is usually a projection of a permission and
    // the other is supplied by the accessor that returns the loan.
    let candidates = super::facts(st, l);
    let source = |value: &T| {
        candidates
            .iter()
            .filter_map(|(h, p)| {
                let ("Eq", [1], parts) = spine(p)? else {
                    return None;
                };
                let [et, source, v @ T::Variant { s, v: tag, values }] = parts[..] else {
                    return None;
                };
                let [stored] = values.as_slice() else {
                    return None;
                };
                (stored == value || indexed(value).is_some_and(|at| indexed(stored) == Some(at)))
                    .then_some((h, et, source, v, s, tag))
            })
            .collect::<Vec<_>>()
    };
    let right_facts = source(y);
    for (h, et, a, left, s, tag) in source(x) {
        let S::Enum { variants, .. } = s else {
            continue;
        };
        for &(g, _, b, right, t, other) in &right_facts {
            if s != t || tag != other || !super::same(k, st, l, a, b) {
                continue;
            }
            let arms = variants
                .iter()
                .map(|(v, fields)| {
                    let mut body = if v == tag { bound(0) } else { x.clone() };
                    let S::Record { fields, .. } = fields else {
                        return None;
                    };
                    for (_, field) in fields.iter().rev() {
                        body = T::Lam {
                            domain: Box::new(field_type(field)),
                            body: Box::new(body),
                        };
                    }
                    Some(body)
                })
                .collect::<Option<Vec<_>>>()?;
            let project = T::Cases {
                s: s.clone(),
                t: Box::new(bound(1)),
                r: Box::new(ty.clone()),
                arms,
            };
            let body = eq(ty.clone(), x.clone(), project);
            let refl = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), x.clone()]);
            let p = super::transport(et, a, left, h, body.clone(), refl);
            let proof = forward(et, b, right, g, body, p);
            let wanted = prop(st, goal);
            if has_type(k, st, l, &proof, &wanted) {
                return Some(proof);
            }
        }
    }
    None
}
