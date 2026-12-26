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

use super::search::{Facts, derive_t, has_type, known_fact, prop, same};
use super::term::{
    Along, At, Tm, args_of, bool_const, bool_eq, bool_value, eq_parts, equation, is_const, tm,
};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{Terms, View, mk, shift};
use proverb_store::terms::Store;

/// `a = b` from a fact `b = a`, one that an implication in scope
/// concludes included.
pub(super) fn reversed(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    known: &Facts,
) -> Option<Tm> {
    let (at, a, b) = equation(st, goal)?;
    let back = at.eq(st, b, a);
    let h = known_fact(k, st, l, back, known)?;
    Some(at.along(b, a, h).back(st).h)
}

/// `a = c` from two facts `a = b` and `b = c`, each as written or turned
/// around. Only facts in scope are paired, so the step does not chain.
pub(super) fn through(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: Tm,
    known: &Facts,
) -> Option<Tm> {
    let (at, a, z) = equation(st, goal)?;
    // `a = b` and `b = z`, by the facts with `a`, or `z`, on one side
    let (mut from, mut to) = (vec![], vec![]);
    for &(h, fact) in known {
        let Some((of, x, y)) = equation(st, fact) else {
            continue;
        };
        if of != at {
            continue;
        }
        let e = at.along(x, y, h);
        if same(k, st, l, x, a) {
            from.push(e);
        }
        if same(k, st, l, y, a) {
            from.push(e.back(st));
        }
        if same(k, st, l, y, z) {
            to.push(e);
        }
        if same(k, st, l, x, z) {
            to.push(e.back(st));
        }
    }
    let want = prop(goal);
    for first in &from {
        for second in &to {
            if !same(k, st, l, first.v, second.t) {
                continue;
            }
            // `a = x`, for the `x` that `second` takes from `b` to `z`
            let body = {
                let (ty, a, x) = (shift(st, at.ty, 2), shift(st, a, 2), mk::bound(st, 1));
                At { ty, ..at }.eq(st, a, x)
            };
            let proof = second.forward(st, body, first.h);
            if has_type(k, st, l, proof, &want) {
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
    goal: Tm,
) -> Option<Tm> {
    let (at, x, y) = equation(st, goal)?;
    let ((f, xs), (g, ys)) = (mk::spine(st, x), mk::spine(st, y));
    if f != g || xs.is_empty() || xs.len() != ys.len() {
        return None;
    }
    if matches!(st.tm_view(f), View::Const { name, .. } if st.name(name).ends_with(".rec")) {
        return None;
    }
    // `x = f(now)`, where `now` starts as `xs` and ends as `ys`
    let mut now = xs.clone();
    let mut proof = at.refl(st, x);
    for (i, (a, b)) in xs.into_iter().zip(ys).enumerate() {
        if a == b {
            continue;
        }
        let (ty, level) = k.type_of(st, l, &a)?;
        let of = At { ty, level };
        let differs = of.eq(st, a, b);
        let h = derive_t(k, st, l, differs)?;
        let body = {
            let [ty, x, f] = [at.ty, x, f].map(|t| shift(st, t, 2));
            let mut args: Vec<Tm> = now.iter().map(|t| shift(st, *t, 2)).collect();
            args[i] = mk::bound(st, 1);
            let applied = mk::apps(st, f, args);
            At { ty, ..at }.eq(st, x, applied)
        };
        proof = of.along(a, b, h).forward(st, body, proof);
        now[i] = b;
    }
    has_type(k, st, l, proof, &prop(goal)).then_some(proof)
}

/// The fact `b = !v` and its proof, from `p : t`, where `t` is `!b = v`
/// for a constant `v`: by cases on `b`, each of which computes.
pub(super) fn through_not(st: &mut Store, p: Tm, t: Tm) -> Option<(Tm, Tm)> {
    let [ty, x, v] = eq_parts(st, t)?;
    if !is_const(st, ty, "Bool") {
        return None;
    }
    let [b] = args_of(st, x, "Bool.not")?;
    let other = !bool_value(st, v)?;
    let not_v = bool_const(st, other);
    // `fun b: Bool => !b = v -> b = !v`
    let motive = tm!(st, [fun ty [pi ["Eq" @[1] ty ["Bool.not" {0}] v]
        ["Eq" @[1] ty {1} not_v]]]);
    // at `!v` by reflexivity, and at `v` the premise computes to `!v = v`
    let mut case = |value: bool| {
        let b = bool_const(st, value);
        let given = tm!(st, ["Eq" @[1] ty ["Bool.not" b] v]);
        let proof = if value == other {
            tm!(st, ["Eq.refl" @[1] ty b])
        } else {
            let h = mk::bound(st, 0);
            Along::new(ty, not_v, b, h).back(st).h
        };
        tm!(st, [fun given proof])
    };
    let (no, yes) = (case(false), case(true));
    let proof = tm!(st, ["Bool.rec" @[0] motive no yes b p]);
    Some((proof, bool_eq(st, b, other)))
}
