//! The steps of a hole that prove an equation from equations in scope
//! (`logic.hole.fact`, `logic.hole.goal`), taken after every other step:
//!
//! * [`reversed`]: `a === b` from a fact `b === a`;
//! * [`through`]: `a === c` from facts `a === b` and `b === c`, each read
//!   either way, in one step that never uses its own result;
//! * [`arguments`]: `f(a, ..) === f(b, ..)` from the equation of each
//!   argument that differs, `f` opened nowhere.
//!
//! [`through_not`] reads a fact `!b === v` as `b === !v`.

use super::search::{Facts, derive_t, has_type, known_fact, konst, prop, same};
use super::trees::{forward, spine};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::tree::apps;
use proverb_store::terms::Store;

/// The type and the sides of `t`, where it is the proposition `a = b`
/// between values.
fn sides(t: &c::TmTree) -> Option<(&c::TmTree, &c::TmTree, &c::TmTree)> {
    let Some(("Eq", [1], args)) = spine(t) else {
        return None;
    };
    let &[ty, a, b] = args.as_slice() else {
        return None;
    };
    Some((ty, a, b))
}

/// `b = a` at `ty`, from `h : a = b`.
fn symm(ty: &c::TmTree, a: &c::TmTree, b: &c::TmTree, h: &c::TmTree) -> c::TmTree {
    use super::holes::shift;
    let refl = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), a.clone()]);
    let body = c::tree::eq(shift(ty, 2), c::TmTree::Bound { i: 1 }, shift(a, 2));
    forward(ty, a, b, h, body, refl)
}

/// `a = b` from a fact `b = a`, one that an implication in scope
/// concludes included.
pub(super) fn reversed(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
) -> Option<c::TmTree> {
    let (ty, a, b) = sides(goal)?;
    let back = c::tree::eq(ty.clone(), b.clone(), a.clone());
    let h = known_fact(k, st, l, &back, known)?;
    Some(symm(ty, b, a, &h))
}

/// `a = c` from two facts `a = b` and `b = c`, each as written or turned
/// around. Only facts in scope are paired, so the step does not chain.
pub(super) fn through(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
    known: &Facts,
) -> Option<c::TmTree> {
    let (ty, a, z) = sides(goal)?;
    // `a = b` and `b = z`, by the facts with `a`, or `z`, on one side
    let (mut from, mut to) = (vec![], vec![]);
    for (h, fact) in known {
        let Some((t, x, y)) = sides(fact) else {
            continue;
        };
        if t != ty {
            continue;
        }
        if same(k, st, l, x, a) {
            from.push((y, h.clone()));
        }
        if same(k, st, l, y, a) {
            from.push((x, symm(ty, x, y, h)));
        }
        if same(k, st, l, y, z) {
            to.push((x, h.clone()));
        }
        if same(k, st, l, x, z) {
            to.push((y, symm(ty, x, y, h)));
        }
    }
    let want = prop(st, goal);
    for (b, first) in &from {
        for (b2, second) in &to {
            if !same(k, st, l, b, b2) {
                continue;
            }
            use super::holes::shift;
            let body = c::tree::eq(shift(ty, 2), shift(a, 2), c::TmTree::Bound { i: 1 });
            let proof = forward(ty, b, z, second, body, first.clone());
            if has_type(k, st, l, &proof, &want) {
                return Some(proof);
            }
        }
    }
    None
}

/// `f(a, ..) = f(b, ..)` from `a = b`, for each argument that differs.
/// `f` is one logic fn, function value or operator, and the arguments are
/// replaced from the first on, so where the type of a later argument
/// depends on one that differs, the kernel refuses the result here. A
/// recursor is a `match` or an `if`, which is no function of the program.
pub(super) fn arguments(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    use super::holes::shift;
    let (ty, x, y) = sides(goal)?;
    let ((f, xs), (g, ys)) = (call(x), call(y));
    if f != g || xs.is_empty() || xs.len() != ys.len() {
        return None;
    }
    if matches!(f, c::TmTree::Const { name, .. } if name.ends_with(".rec")) {
        return None;
    }
    // `x = f(at)`, where `at` starts as `xs` and ends as `ys`
    let mut at = xs.clone();
    let mut proof = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), x.clone()]);
    for (i, (a, b)) in xs.into_iter().zip(ys).enumerate() {
        if a == b {
            continue;
        }
        let id = c::tree::id(st, a);
        let (t, _) = k.type_of(st, l, &id)?;
        let t = c::tree::tree(st, t);
        let h = derive_t(k, st, l, &c::tree::eq(t.clone(), a.clone(), b.clone()))?;
        let mut args: Vec<_> = at.iter().map(|t| shift(t, 2)).collect();
        args[i] = c::TmTree::Bound { i: 1 };
        let body = c::tree::eq(shift(ty, 2), shift(x, 2), apps(shift(f, 2), args));
        proof = forward(&t, a, b, &h, body, proof);
        at[i] = b;
    }
    let want = prop(st, goal);
    has_type(k, st, l, &proof, &want).then_some(proof)
}

/// The head of an application and its arguments.
fn call(t: &c::TmTree) -> (&c::TmTree, Vec<&c::TmTree>) {
    let (mut f, mut args) = (t, vec![]);
    while let c::TmTree::App { f: g, a } = f {
        args.push(&**a);
        f = g;
    }
    args.reverse();
    (f, args)
}

/// The fact `b = !v` and its proof, from `p : t`, where `t` is `!b = v`
/// for a constant `v`: by cases on `b`, each of which computes.
pub(super) fn through_not(p: &c::TmTree, t: &c::TmTree) -> Option<(c::TmTree, c::TmTree)> {
    let (ty, x, v) = sides(t)?;
    if *ty != c::tree::bool_ty() {
        return None;
    }
    let Some(("Bool.not", _, args)) = spine(x) else {
        return None;
    };
    let &[b] = args.as_slice() else { return None };
    let not_v = match spine(v)? {
        ("Bool.true", _, _) => konst("Bool.false"),
        ("Bool.false", _, _) => konst("Bool.true"),
        _ => return None,
    };
    let bool_ty = c::tree::bool_ty;
    let given = |b: c::TmTree| c::tree::eq(bool_ty(), apps(konst("Bool.not"), [b]), v.clone());
    let wanted = |b: c::TmTree| c::tree::eq(bool_ty(), b, not_v.clone());
    // `fun b: Bool => !b = v -> b = !v`
    let motive = c::TmTree::Lam {
        domain: Box::new(bool_ty()),
        body: Box::new(c::TmTree::Pi {
            domain: Box::new(given(c::TmTree::Bound { i: 0 })),
            body: Box::new(wanted(c::TmTree::Bound { i: 1 })),
        }),
    };
    // at `!v` by reflexivity, and at `v` the premise computes to `!v = v`
    let case = |b: c::TmTree| c::TmTree::Lam {
        domain: Box::new(given(b.clone())),
        body: Box::new(if b == not_v {
            apps(c::tree::c("Eq.refl", &[1]), [bool_ty(), b])
        } else {
            symm(&bool_ty(), &not_v, &b, &c::TmTree::Bound { i: 0 })
        }),
    };
    let proof = apps(
        c::tree::c("Bool.rec", &[0]),
        [
            motive,
            case(konst("Bool.false")),
            case(konst("Bool.true")),
            b.clone(),
            p.clone(),
        ],
    );
    Some((proof, wanted(b.clone())))
}
