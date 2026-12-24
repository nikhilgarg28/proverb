//! Turn temporary names in proof terms back into de Bruijn indices.
//!
//! A caller that owns a proof can close it in place. In particular a
//! sequence of bindings must not copy its growing body at every step.

use proverb_core::chapter13::{ShapeTree as Shape, TmTree as Tm};

/// Replace each matched subterm by its index at the root plus the number
/// of intervening binders. Existing indices are already in their scopes.
/// A match is opaque. A remaining capture cannot be abstracted.
pub(super) fn bind(mut t: Tm, index: &dyn Fn(&Tm) -> Option<u32>) -> Option<Tm> {
    rewrite(&mut t, 0, index)?;
    Some(t)
}

pub(super) fn var(t: Tm, name: &str) -> Option<Tm> {
    bind(t, &|u| match u {
        Tm::Var { x } if x == name => Some(0),
        _ => None,
    })
}

fn rewrite(t: &mut Tm, depth: u32, index: &dyn Fn(&Tm) -> Option<u32>) -> Option<()> {
    if let Some(i) = index(t) {
        *t = Tm::Bound { i: depth + i };
        return Some(());
    }
    let go = |u: &mut Tm| rewrite(u, depth, index);
    match t {
        Tm::App { f, a } | Tm::Model { t: f, r: a } | Tm::SetField { t: f, v: a, .. } => {
            go(f)?;
            go(a)
        }
        Tm::Lam { domain, body } | Tm::Pi { domain, body } => {
            go(domain)?;
            rewrite(body, depth + 1, index)
        }
        Tm::LetE { ty, value, body } => {
            go(ty)?;
            go(value)?;
            rewrite(body, depth + 1, index)
        }
        Tm::Field { t, .. } | Tm::IsBool { t, .. } => go(t),
        Tm::Record { s, values } | Tm::Variant { s, values, .. } => {
            shape(s, depth, index)?;
            values.iter_mut().try_for_each(go)
        }
        Tm::Cases { s, t, r, arms, .. } => {
            shape(s, depth, index)?;
            go(t)?;
            go(r)?;
            arms.iter_mut().try_for_each(go)
        }
        Tm::ShapeTy { s } => shape(s, depth, index),
        Tm::Now { .. } => None,
        Tm::Var { .. }
        | Tm::Bound { .. }
        | Tm::Const { .. }
        | Tm::Sort { .. }
        | Tm::Nat { .. }
        | Tm::Hole { .. }
        | Tm::Unrepresented { .. } => Some(()),
    }
}

/// A record's field is under a binder for each field before it.
fn shape(s: &mut Shape, depth: u32, index: &dyn Fn(&Tm) -> Option<u32>) -> Option<()> {
    match s {
        Shape::Scalar { r#type } => rewrite(r#type, depth, index),
        Shape::Proof { prop } => rewrite(prop, depth, index),
        Shape::Record { fields, .. } => fields
            .iter_mut()
            .enumerate()
            .try_for_each(|(j, (_, s))| shape(s, depth + j as u32, index)),
        Shape::Enum { variants, .. } => variants
            .iter_mut()
            .try_for_each(|(_, s)| shape(s, depth, index)),
    }
}

/// Close a telescope in one pass per component. A type or value sees
/// exactly its predecessors. The body sees all bindings, last one nearest.
/// Names are fresh and in outermost-first order.
pub(super) fn under(t: Tm, names: &[String]) -> Option<Tm> {
    if names.is_empty() {
        return Some(t);
    }
    bind(t, &|u| match u {
        Tm::Var { x } => names.iter().rev().position(|n| x == n).map(|i| i as u32),
        _ => None,
    })
}

/// The definitions `(name, type, value)` of `defs` that `body` uses, itself
/// or through a later one, in their order. A search adds many facts to its
/// scope and its proof uses few of them. A proof that is part of a value is
/// part of every later fact on that value, so one that carried them all would
/// make the next proof a multiple of it.
pub(super) fn used(body: &Tm, defs: Vec<(String, Tm, Tm)>) -> Vec<(String, Tm, Tm)> {
    let needed = std::cell::RefCell::new(vec![false; defs.len()]);
    let read = |t: &Tm| {
        t.any_var(&|x| {
            if let Some(i) = defs.iter().rposition(|(y, ..)| y == x) {
                needed.borrow_mut()[i] = true;
            }
            false
        });
    };
    read(body);
    for (i, (_, ty, value)) in defs.iter().enumerate().rev() {
        if needed.borrow()[i] {
            read(ty);
            read(value);
        }
    }
    let mut needed = needed.into_inner().into_iter();
    defs.into_iter()
        .filter(|_| needed.next() == Some(true))
        .collect()
}

/// Wrap a proof in the local definitions it uses, without rewalking the
/// body.
pub(super) fn lets(body: Tm, defs: Vec<(String, Tm, Tm)>) -> Option<Tm> {
    let defs = used(&body, defs);
    if defs.is_empty() {
        return Some(body);
    }
    let (mut names, values): (Vec<_>, Vec<_>) =
        defs.into_iter().map(|(x, t, v)| (x, (t, v))).unzip();
    let mut out = under(body, &names)?;
    for (ty, value) in values.into_iter().rev() {
        names.pop();
        out = Tm::LetE {
            ty: Box::new(under(ty, &names)?),
            value: Box::new(under(value, &names)?),
            body: Box::new(out),
        };
    }
    Some(out)
}

/// Inspect a proof without copying it. Returning true skips a matched
/// subtree, just as in rewrite. Check the rest even after a match: a
/// capture elsewhere still makes abstraction fail.
pub(super) fn visit(t: &Tm, depth: u32, matched: &mut dyn FnMut(&Tm, u32) -> bool) -> Option<()> {
    if matched(t, depth) {
        return Some(());
    }
    // `k` counts the binders between `t` and the visited term
    let mut go = |u: &Tm, k: u32| visit(u, depth + k, matched);
    match t {
        Tm::App { f, a } | Tm::Model { t: f, r: a } | Tm::SetField { t: f, v: a, .. } => {
            go(f, 0)?;
            go(a, 0)
        }
        Tm::Lam { domain, body } | Tm::Pi { domain, body } => {
            go(domain, 0)?;
            go(body, 1)
        }
        Tm::LetE { ty, value, body } => {
            go(ty, 0)?;
            go(value, 0)?;
            go(body, 1)
        }
        Tm::Field { t, .. } | Tm::IsBool { t, .. } => go(t, 0),
        Tm::Record { s, values } | Tm::Variant { s, values, .. } => {
            visit_shape(s, 0, &mut go)?;
            values.iter().try_for_each(|u| go(u, 0))
        }
        Tm::Cases { s, t, r, arms, .. } => {
            visit_shape(s, 0, &mut go)?;
            go(t, 0)?;
            go(r, 0)?;
            arms.iter().try_for_each(|u| go(u, 0))
        }
        Tm::ShapeTy { s } => visit_shape(s, 0, &mut go),
        Tm::Now { .. } => None,
        Tm::Var { .. }
        | Tm::Bound { .. }
        | Tm::Const { .. }
        | Tm::Sort { .. }
        | Tm::Nat { .. }
        | Tm::Hole { .. }
        | Tm::Unrepresented { .. } => Some(()),
    }
}

/// A record's field is under a binder for each field before it.
fn visit_shape(s: &Shape, k: u32, go: &mut dyn FnMut(&Tm, u32) -> Option<()>) -> Option<()> {
    match s {
        Shape::Scalar { r#type } => go(r#type, k),
        Shape::Proof { prop } => go(prop, k),
        Shape::Record { fields, .. } => fields
            .iter()
            .enumerate()
            .try_for_each(|(j, (_, s))| visit_shape(s, k + j as u32, go)),
        Shape::Enum { variants, .. } => {
            variants.iter().try_for_each(|(_, s)| visit_shape(s, k, go))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::from_typed::search::{abstract_term, occurs};
    use proverb_core::chapter13::tree::{app, bound, lam, nat, pi, var};

    fn let_e(ty: Tm, value: Tm, body: Tm) -> Tm {
        Tm::LetE {
            ty: Box::new(ty),
            value: Box::new(value),
            body: Box::new(body),
        }
    }

    #[test]
    fn later_definitions_see_only_their_predecessors() {
        let body = lam(
            var("b"),
            pi(var("a"), app(var("a"), app(var("b"), bound(0)))),
        );
        let defs = vec![
            ("a".into(), var("outer"), nat(1)),
            ("b".into(), app(var("F"), var("a")), lam(var("a"), var("a"))),
        ];
        let expected = let_e(
            var("outer"),
            nat(1),
            let_e(
                app(var("F"), bound(0)),
                lam(bound(0), bound(1)),
                lam(
                    bound(0),
                    pi(bound(2), app(bound(3), app(bound(2), bound(0)))),
                ),
            ),
        );
        assert_eq!(lets(body, defs), Some(expected));
    }

    /// `b` is used only by `c`, and `a` and `d` by nothing in the result.
    #[test]
    fn a_definition_that_the_body_does_not_need_is_left_out() {
        let defs = vec![
            ("a".into(), var("A"), nat(1)),
            ("b".into(), var("B"), nat(2)),
            ("c".into(), app(var("C"), var("b")), nat(3)),
            ("d".into(), app(var("D"), var("a")), nat(4)),
        ];
        let expected = let_e(
            var("B"),
            nat(2),
            let_e(app(var("C"), bound(0)), nat(3), app(var("f"), bound(0))),
        );
        assert_eq!(lets(app(var("f"), var("c")), defs.clone()), Some(expected));
        assert_eq!(lets(var("f"), defs), Some(var("f")));
    }

    #[test]
    fn dependent_tuple_proofs_participate_in_occurrence_and_binding() {
        let term = |p| {
            lam(
                nat(0),
                Tm::ShapeTy {
                    s: Shape::Proof { prop: Box::new(p) },
                },
            )
        };
        let body = term(var("P"));
        assert!(occurs(&var("P"), &body));
        assert_eq!(super::var(body, "P"), Some(term(bound(1))));
        let captured = term(Tm::Now {
            id: 0,
            x: "x".into(),
        });
        assert!(super::var(captured, "P").is_none());
    }

    #[test]
    fn cases_include_payload_shapes_and_arm_binders() {
        let term = |ty, argument, result, arm| Tm::Cases {
            u: 1,
            s: Shape::Enum {
                name: "E".into(),
                variants: vec![(
                    "A".into(),
                    Shape::Record {
                        name: "A".into(),
                        fields: vec![(
                            "field".into(),
                            Shape::Scalar {
                                r#type: Box::new(ty),
                            },
                        )],
                    },
                )],
            },
            t: Box::new(argument),
            r: Box::new(result),
            arms: vec![arm],
        };
        let body = term(var("a"), var("x"), var("b"), lam(var("b"), var("a")));
        assert!(occurs(&var("a"), &body));
        assert_eq!(
            under(body, &["a".into(), "b".into()]),
            Some(term(bound(1), var("x"), bound(0), lam(bound(0), bound(2))))
        );
    }

    #[test]
    fn occurrence_agrees_with_abstraction_even_for_unresolved_captures() {
        let now = Tm::Now {
            id: 0,
            x: "x".into(),
        };
        let needle = app(var("f"), var("x"));
        let with_capture = app(needle.clone(), now.clone());
        assert!(!occurs(&needle, &with_capture));
        assert_eq!(under(with_capture.clone(), &["x".into()]), None);
        for target in [&needle, &now, &var("x"), &bound(0), &bound(1)] {
            for term in [
                &with_capture,
                &needle,
                &now,
                &bound(0),
                &lam(var("x"), bound(1)),
                &app(var("f"), Tm::Hole { id: 3 }),
            ] {
                let changed = abstract_term(term, target, 0).is_some_and(|u| u != *term);
                assert_eq!(occurs(target, term), changed, "{target:?} in {term:?}");
            }
        }
    }
}
