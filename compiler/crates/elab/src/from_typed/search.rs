//! Elaboration's search for the proof of a hole (`elab.hole`). The checker
//! asks it at each hole and checks what it returns where the hole stands,
//! so the search proposes terms and never decides validity itself.
//!
//! Three procedures, in order, then the forms below, reflexivity, the
//! order on `Nat` (`order`) and `And` by its parts:
//!
//! * facts: the newest fact in scope whose type converts to the goal;
//! * reflect: a comparison, or its negation, from a fact that its decider
//!   returned `true` or `false` (`D x y = b`, or `Bool.not (D x y) = b`),
//!   which a branch on a comparison's result knows (`core.check.prim`), by
//!   the decider's `sound` or `refute` lemma; `!(b === v)` on a `bool`
//!   from `b === !v`; and `!!P` from a proof of `P`;
//! * compute: a goal with no free variable that a decider of the prelude
//!   covers is proved by its reflection lemma applied to `Eq.refl true`
//!   (`Nat.ble.sound a b rfl : Nat.le a b`), and its negation by the
//!   decider's refutation at `Eq.refl false`, so the kernel decides it by
//!   computing once, when it checks the term. A goal that is closed and
//!   false gets such a term too: nothing else could prove it, and the
//!   checker rejects it.

use proverb_core::chapter13 as c;
use proverb_core::chapter13::kernel::apps;

pub struct FactSearch;

impl c::check::Search for FactSearch {
    fn solve(
        &self,
        k: &c::kernel::Kernel<'_>,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Option<c::Tm> {
        solve(k, l, a)
    }

    fn complete(
        &self,
        k: &c::kernel::Kernel<'_>,
        l: &[(String, c::LogicalTy)],
        t: &c::Tm,
        a: &c::LogicalTy,
    ) -> Option<Vec<(u32, c::Tm)>> {
        complete_holes(k, l, t, a)
    }
}

/// A term for each hole of `t`, written where a term of type `a` is
/// wanted. A call written at its type (`let x: T = f(..); x`) whose
/// logical arguments are holes finds them by matching `T` with the type
/// wanted (first-order, no unfolding); each proof hole, written at its
/// goal outside any binder, is then the search's at that goal.
pub(super) fn complete_holes(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    t: &c::Tm,
    a: &c::LogicalTy,
) -> Option<Vec<(u32, c::Tm)>> {
    k.sealing(|| complete_holes_sealed(k, l, t, a))
}

fn complete_holes_sealed(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    t: &c::Tm,
    a: &c::LogicalTy,
) -> Option<Vec<(u32, c::Tm)>> {
    let mut fills: Vec<(u32, c::Tm)> = vec![];
    if let (c::Tm::LetE { ty, value, body }, c::LogicalTy::Ty { r#type: want }) = (t, a)
        && **body == (c::Tm::Bound { i: 0 })
        && !matches!(**value, c::Tm::Hole { .. })
    {
        let name = |id: u32| format!("?hole{id}");
        let metas: Vec<u32> = ty.holes().into_iter().map(|(i, _)| i).collect();
        let as_vars: Vec<(u32, c::Tm)> = metas
            .iter()
            .map(|i| (*i, c::Tm::Var { x: name(*i) }))
            .collect();
        let pattern = ty.fill(&as_vars);
        let mut solved: Vec<(String, Option<c::Tm>)> =
            metas.iter().map(|i| (name(*i), None)).collect();
        super::logic::first_order_match(&pattern, want, &mut solved);
        for (i, (_, v)) in metas.iter().zip(solved) {
            fills.push((*i, v?));
        }
    }
    proofs(k, l, t, 0, &mut fills)?;
    t.holes()
        .iter()
        .all(|(i, _)| fills.iter().any(|(j, _)| j == i))
        .then_some(fills)
}

/// The proof holes of `t` under `depth` binders, each solved at its goal
/// with the holes `fills` already has filled in.
fn proofs(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    t: &c::Tm,
    depth: u32,
    fills: &mut Vec<(u32, c::Tm)>,
) -> Option<()> {
    match t {
        c::Tm::LetE { ty, value, body }
            if matches!(**value, c::Tm::Hole { .. }) && **body == (c::Tm::Bound { i: 0 }) =>
        {
            let c::Tm::Hole { id } = **value else {
                return None;
            };
            if depth > 0 || fills.iter().any(|(j, _)| *j == id) {
                return (depth == 0).then_some(());
            }
            let goal = ty.fill(fills);
            proofs(k, l, &goal, depth, fills)?;
            let goal = goal.fill(fills);
            if !goal.holes().is_empty() {
                return None;
            }
            let goal = c::LogicalTy::Ty { r#type: goal };
            // what the search proposes is checked before it is taken
            let p = solve(k, l, &goal).filter(|p| k.has_type(l, p, &goal))?;
            fills.push((id, p));
            Some(())
        }
        c::Tm::App { f, a } => {
            proofs(k, l, f, depth, fills)?;
            proofs(k, l, a, depth, fills)
        }
        c::Tm::LetE { ty, value, body } => {
            proofs(k, l, ty, depth, fills)?;
            proofs(k, l, value, depth, fills)?;
            proofs(k, l, body, depth + 1, fills)
        }
        c::Tm::Lam { domain, body } | c::Tm::Pi { domain, body } => {
            proofs(k, l, domain, depth, fills)?;
            proofs(k, l, body, depth + 1, fills)
        }
        _ => Some(()),
    }
}

/// The newest fact in `l` whose type converts to `a`.
fn fact(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::Tm> {
    let c::LogicalTy::Ty { r#type: goal } = a else {
        return l
            .iter()
            .rev()
            .find(|(_, b)| matches!(b, c::LogicalTy::Ty { .. }) && k.conv(l, b, a))
            .map(|(x, _)| c::Tm::Var { x: x.clone() });
    };
    // The facts in scope, newest first, then the parts of conjunctions,
    // compared with the goal in one pass of the kernel.
    let parts: Vec<(c::Tm, c::Tm)> = facts(l)
        .into_iter()
        .filter(|(p, _)| !matches!(p, c::Tm::Var { .. }))
        .collect();
    let mut proofs: Vec<c::Tm> = vec![];
    let mut props: Vec<&c::Tm> = vec![];
    for (x, b) in l.iter().rev() {
        if let c::LogicalTy::Ty { r#type } = b {
            proofs.push(c::Tm::Var { x: x.clone() });
            props.push(r#type);
        }
    }
    for (p, b) in &parts {
        proofs.push(p.clone());
        props.push(b);
    }
    let i = k.first_same(l, goal, &props)?;
    Some(proofs.swap_remove(i))
}

/// [`facts`], for the `linear` procedure.
pub(super) fn facts_in_scope(l: &[(String, c::LogicalTy)]) -> Vec<(c::Tm, c::Tm)> {
    facts(l)
}

/// [`order`] at its usual depth, for the `linear` procedure.
pub(super) fn order_le(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    x: &c::Tm,
    y: &c::Tm,
) -> Option<c::Tm> {
    order(k, l, x, y, ORDER_DEPTH)
}

/// The facts in scope with the parts of each conjunction, as proofs and
/// their propositions: `h`, and for `h : And p q` also `And.left` and
/// `And.right` of it, a few levels deep.
fn facts(l: &[(String, c::LogicalTy)]) -> Vec<(c::Tm, c::Tm)> {
    fn split(p: c::Tm, t: c::Tm, depth: u32, out: &mut Vec<(c::Tm, c::Tm)>) {
        // A fact under a `let` is its body at the value.
        let t = match t {
            c::Tm::LetE { value, body, .. } => super::holes::instantiate(&body, &value),
            t => t,
        };
        if depth > 0
            && let Some(("And", _, args)) = spine(&t)
            && let &[a, b] = args.as_slice()
        {
            let (a, b) = (a.clone(), b.clone());
            let part = |side: &str| apps(konst(side), [a.clone(), b.clone(), p.clone()]);
            split(part("And.left"), a.clone(), depth - 1, out);
            split(part("And.right"), b.clone(), depth - 1, out);
        }
        // A decided comparison at `true` is also the comparison, by its
        // decider's `sound` lemma.
        if let c::Tm::IsBool { t: d, value: true } = &t
            && let Some((name, _, args)) = spine(d)
            && let &[x, y] = args.as_slice()
        {
            let prop = match name {
                "Nat.ble" => Some(apps(konst("Nat.le"), [x.clone(), y.clone()])),
                "Int.ble" => Some(apps(konst("Int.le"), [x.clone(), y.clone()])),
                "Int.blt" => Some(apps(konst("Int.lt"), [x.clone(), y.clone()])),
                "Nat.beq" => Some(c::kernel::eq(konst("Nat"), x.clone(), y.clone())),
                "Int.beq" => Some(c::kernel::eq(konst("Int"), x.clone(), y.clone())),
                _ => None,
            };
            if let Some(prop) = prop {
                let sound = apps(
                    konst(&format!("{name}.sound")),
                    [x.clone(), y.clone(), p.clone()],
                );
                out.push((sound, prop));
            }
        }
        // A comparison decided `false` is its negation, by the decider's
        // `refute` lemma (which is read on as a fact itself); `x != 0` is
        // also `1 <= x` on `Nat`.
        if let c::Tm::IsBool { t: d, value: false } = &t
            && let Some((name, _, args)) = spine(d)
            && let &[x, y] = args.as_slice()
        {
            let prop = match name {
                "Nat.ble" => Some(apps(konst("Nat.le"), [x.clone(), y.clone()])),
                "Int.ble" => Some(apps(konst("Int.le"), [x.clone(), y.clone()])),
                "Int.blt" => Some(apps(konst("Int.lt"), [x.clone(), y.clone()])),
                "Nat.beq" => Some(c::kernel::eq(konst("Nat"), x.clone(), y.clone())),
                "Int.beq" => Some(c::kernel::eq(konst("Int"), x.clone(), y.clone())),
                _ => None,
            };
            if let Some(prop) = prop {
                let ne = apps(
                    konst(&format!("{name}.refute")),
                    [x.clone(), y.clone(), p.clone()],
                );
                if name == "Nat.beq" && matches!(y, c::Tm::Nat { n } if n == "0") {
                    out.push((
                        apps(konst("Nat.pos_of_ne_zero'"), [x.clone(), ne.clone()]),
                        apps(konst("Nat.le"), [c::Tm::Nat { n: "1".into() }, x.clone()]),
                    ));
                }
                let not = c::Tm::Pi {
                    domain: Box::new(prop),
                    body: Box::new(konst("False")),
                };
                split(ne, not, depth, out);
            }
        }
        // `!(b < a)`, the fact `!a` of `a || b`, is also `a <= b`.
        if let Some(d) = negation(&t)
            && let Some(("Nat.le", _, args)) = spine(d)
            && let &[lhs, a] = args.as_slice()
            && let Some(("Nat.succ", _, inner)) = spine(lhs)
            && let &[b] = inner.as_slice()
        {
            out.push((
                apps(konst("Nat.le_of_not_lt"), [a.clone(), b.clone(), p.clone()]),
                apps(konst("Nat.le"), [a.clone(), b.clone()]),
            ));
        }
        out.push((p, t));
    }
    let defs = definitions(l);
    let mut out = vec![];
    for (h, b) in l.iter().rev() {
        if let c::LogicalTy::Ty { r#type } = b {
            split(
                c::Tm::Var { x: h.clone() },
                read_through(&defs, r#type),
                3,
                &mut out,
            );
        }
    }
    out
}

/// The defined variables of `l` (`core.ctx`) that search reads through, each
/// with its value, itself read through: a `bool`'s (a comparison's decider,
/// `!` of one) and a record's (an overflowing operation's pair). An
/// integer's value is not: each value mentions its operands, and reading
/// those in turn would restate every operand at each use; the linear
/// procedure reads an integer's model one definition at a time instead.
fn definitions(l: &[(String, c::LogicalTy)]) -> Vec<(String, c::Tm)> {
    let mut out: Vec<(String, c::Tm)> = vec![];
    for (x, a) in l {
        if let c::LogicalTy::Defined { r#type, value } = a
            && match r#type.shape() {
                Some(c::Shape::Scalar { r#type }) => **r#type == c::kernel::bool_ty(),
                Some(c::Shape::Record { .. }) => true,
                _ => false,
            }
        {
            let value = read_through(&out, value);
            out.push((x.clone(), value));
        }
    }
    out
}

/// `t` with the variables `defs` defines replaced by their values.
fn read_through(defs: &[(String, c::Tm)], t: &c::Tm) -> c::Tm {
    if defs.is_empty() {
        t.clone()
    } else {
        t.subst(defs)
    }
}

/// A logical `if` goal, `Bool.rec M F T d (Eq.refl d)` (the condition
/// `d`, each branch under its proof of `d = v`), by cases on `d`: with
/// the motive `fun x => (e: d = x) -> Bool.rec M F T x e`, each case is
/// its branch under the fact `d = v` (the recursor at a constructor
/// reduces), or, where the facts refute `d = v`, by `False.elim`.
fn if_split(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    use super::holes::shift;
    let Some(("Bool.rec", [1], args)) = spine(goal) else {
        return None;
    };
    let [m, f, t, d, e] = args.as_slice() else {
        return None;
    };
    let refl = apps(
        c::kernel::c("Eq.refl", &[1]),
        [c::kernel::bool_ty(), (*d).clone()],
    );
    if **e != refl || closed_bool(d) {
        return None;
    }
    let bool_ty = c::kernel::bool_ty;
    let rec = |m: c::Tm, f: c::Tm, t: c::Tm, x: c::Tm, e: c::Tm| {
        apps(c::kernel::c("Bool.rec", &[1]), [m, f, t, x, e])
    };
    // `fun x: Bool => (e: d = x) -> Bool.rec M F T x e`
    let motive = c::Tm::Lam {
        domain: Box::new(bool_ty()),
        body: Box::new(c::Tm::Pi {
            domain: Box::new(c::kernel::eq(bool_ty(), shift(d, 1), c::Tm::Bound { i: 0 })),
            body: Box::new(rec(
                shift(m, 2),
                shift(f, 2),
                shift(t, 2),
                c::Tm::Bound { i: 1 },
                c::Tm::Bound { i: 0 },
            )),
        }),
    };
    let case = |v: bool| -> Option<c::Tm> {
        let is = c::kernel::eq(bool_ty(), (*d).clone(), bool_const(v));
        // `(e: d = v) -> Bool.rec M F T v e`
        let branch = c::Tm::Pi {
            domain: Box::new(is.clone()),
            body: Box::new(rec(
                shift(m, 1),
                shift(f, 1),
                shift(t, 1),
                bool_const(v),
                c::Tm::Bound { i: 0 },
            )),
        };
        let refuted = || {
            let no = c::Tm::Pi {
                domain: Box::new(is.clone()),
                body: Box::new(konst("False")),
            };
            let p = solve(k, l, &c::LogicalTy::Ty { r#type: no })?;
            let c::Tm::Pi { body, .. } = &branch else {
                unreachable!()
            };
            Some(c::Tm::Lam {
                domain: Box::new(is.clone()),
                body: Box::new(apps(
                    c::kernel::c("False.elim", &[0]),
                    [
                        (**body).clone(),
                        c::kernel::app(shift(&p, 1), c::Tm::Bound { i: 0 }),
                    ],
                )),
            })
        };
        refuted().or_else(|| {
            solve(
                k,
                l,
                &c::LogicalTy::Ty {
                    r#type: branch.clone(),
                },
            )
        })
    };
    let (no, yes) = (case(false)?, case(true)?);
    Some(apps(
        c::kernel::c("Bool.rec", &[0]),
        [motive, no, yes, (*d).clone(), refl],
    ))
}

/// `Bool.true` or `Bool.false`.
fn closed_bool(t: &c::Tm) -> bool {
    *t == bool_const(true) || *t == bool_const(false)
}

/// `False` from a decided fact `t = b` on `Bool` whose opposite `t = !b`
/// the search proves without it, by the prelude's `Bool.eq_true.ne` or
/// `Bool.eq_false.ne`: an `if`'s else under a condition the arm's facts
/// decide the other way.
fn contradiction(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    if *goal != konst("False") {
        return None;
    }
    decided_both_ways(k, l, false)
}

/// `False` from a `bool` fact `t = v` and a proof of `t = !v`: by
/// reflexivity, or (unless `direct`) by rewriting along a fact.
fn decided_both_ways(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    direct: bool,
) -> Option<c::Tm> {
    for (h, b) in facts(l) {
        let (t, value) = match &b {
            c::Tm::IsBool { t, value } => ((**t).clone(), *value),
            _ => match spine(&b) {
                Some(("Eq", [1], args)) if args.len() == 3 && *args[0] == konst("Bool") => {
                    match args[2] {
                        c::Tm::Const { name, .. } if name == "Bool.true" => {
                            ((*args[1]).clone(), true)
                        }
                        c::Tm::Const { name, .. } if name == "Bool.false" => {
                            ((*args[1]).clone(), false)
                        }
                        _ => continue,
                    }
                }
                _ => continue,
            },
        };
        let other = c::kernel::eq(konst("Bool"), t.clone(), bool_const(!value));
        // By rewriting alone, so the search does not chain through facts.
        let p = reflexivity(k, l, &other);
        let Some(p) = p.or_else(|| (!direct).then(|| rewrite(k, l, &other)).flatten()) else {
            continue;
        };
        let ne = if value {
            "Bool.eq_false.ne"
        } else {
            "Bool.eq_true.ne"
        };
        return Some(apps(konst(ne), [t, p, h]));
    }
    None
}

/// `a = b` from an equation in scope whose sides convert to `a` and `b`
/// (a decided comparison included, see `equations`).
fn equation(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    let ("Eq", levels, args) = spine(goal)? else {
        return None;
    };
    let [_, a, b] = args.as_slice() else {
        return None;
    };
    if levels != [1] {
        return None;
    }
    equations(l)
        .into_iter()
        .find(|(_, t, v, _)| k.same(l, t, a) && k.same(l, v, b))
        .map(|(_, _, _, p)| p)
}

/// Reflexivity: an equation whose sides are the same up to conversion.
fn reflexivity(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    let ("Eq", levels, args) = spine(goal)? else {
        return None;
    };
    let [ty, x, _] = args.as_slice() else {
        return None;
    };
    if levels != [1] {
        return None;
    }
    let refl = c::LogicalTy::Ty {
        r#type: c::kernel::eq((*ty).clone(), (*x).clone(), (*x).clone()),
    };
    let a = c::LogicalTy::Ty {
        r#type: goal.clone(),
    };
    k.conv(l, &a, &refl)
        .then(|| apps(c::kernel::c("Eq.refl", &[1]), [(*ty).clone(), (*x).clone()]))
}

/// The equation of an opening, `f(xs) = unfold!(f(xs))`: the fn's theorem
/// `f.unfold` at the call's arguments (`logic.unfold`). The right side
/// names the fn's opened form `f.open`, or for a fn with a measure its
/// functional `f.body` (`logic.fn.total`).
fn opening(k: &c::kernel::Kernel<'_>, l: &[(String, c::LogicalTy)], goal: &c::Tm) -> Option<c::Tm> {
    let ("Eq", _, args) = spine(goal)? else {
        return None;
    };
    let [_, call, opened] = args.as_slice() else {
        return None;
    };
    let (f, _, xs) = spine(call)?;
    let (body, _, _) = spine(opened)?;
    if body != super::fuel::body_name(f) && body != super::opening::open_name(f) {
        return None;
    }
    let proof = apps(
        c::kernel::c(&super::fuel::unfold_name(f), &[]),
        xs.into_iter().cloned(),
    );
    let a = c::LogicalTy::Ty {
        r#type: goal.clone(),
    };
    k.has_type(l, &proof, &a).then_some(proof)
}

/// A proof of `a` from the facts `l`: the steps, then once more with the
/// facts one forward step adds. The forward step is taken where the facts
/// grow (here, under an [`intro`], in a case of [`bool_split`]), never in
/// another subgoal, so that a failing search does not repeat every step
/// at each level. The search unfolds no logic fn: only `unfold!` opens one
/// (`logic.unfold`), so its comparisons run with the program's logic fns
/// sealed ([`c::kernel::Kernel::sealing`]).
pub(super) fn solve(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::Tm> {
    k.sealing(|| solve_sealed(k, l, a))
}

fn solve_sealed(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::Tm> {
    // A field of a record value written out is that value (iota, no
    // unfolding): a tuple result's parts read where the result is known.
    // A goal is read through the definitions of the variables it names.
    let defs = definitions(l);
    let read;
    let a = match a {
        c::LogicalTy::Ty { r#type } if !defs.is_empty() => {
            read = c::LogicalTy::Ty {
                r#type: read_through(&defs, r#type),
            };
            &read
        }
        _ => a,
    };
    let a = match a {
        c::LogicalTy::Ty { r#type } if has_record_field(r#type) => &c::LogicalTy::Ty {
            r#type: record_fields(r#type),
        },
        _ => a,
    };
    // The equation `unfold!` states is proved by the fn's own, before the
    // opened form it names is read as the body.
    if let c::LogicalTy::Ty { r#type } = a
        && let Some(p) = opening(k, l, r#type)
    {
        return Some(p);
    }
    let (revealed_l, revealed_a);
    let (l, a) = if mentions_open_ty(a) || l.iter().any(|(_, t)| mentions_open_ty(t)) {
        revealed_l = l
            .iter()
            .map(|(x, t)| (x.clone(), reveal_ty(k, l, t)))
            .collect::<Vec<_>>();
        revealed_a = reveal_ty(k, l, a);
        (&revealed_l[..], &revealed_a)
    } else {
        (l, a)
    };
    derive(k, l, a).or_else(|| forward_step(k, l, a))
}

/// Whether a type names a logic fn's opened form, `f.open` (`logic.unfold`).
fn mentions_open_ty(t: &c::LogicalTy) -> bool {
    matches!(t, c::LogicalTy::Ty { r#type } if mentions_open(r#type))
}

fn mentions_open(t: &c::Tm) -> bool {
    match t {
        c::Tm::Const { name, .. } => name.ends_with(".open"),
        c::Tm::App { f, a } => mentions_open(f) || mentions_open(a),
        c::Tm::Lam { domain, body } | c::Tm::Pi { domain, body } => {
            mentions_open(domain) || mentions_open(body)
        }
        c::Tm::LetE { ty, value, body } => {
            mentions_open(ty) || mentions_open(value) || mentions_open(body)
        }
        c::Tm::Field { t, .. } => mentions_open(t),
        c::Tm::Record { values, .. } | c::Tm::Variant { values, .. } => {
            values.iter().any(mentions_open)
        }
        _ => false,
    }
}

fn reveal_ty(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    t: &c::LogicalTy,
) -> c::LogicalTy {
    match t {
        c::LogicalTy::Ty { r#type } if mentions_open(r#type) => c::LogicalTy::Ty {
            r#type: reveal(k, l, r#type, 0),
        },
        t => t.clone(),
    }
}

/// `t` with each application of an opened form `f.open` outside any
/// binder read as `f`'s body at the arguments, its head reduced
/// ([`c::kernel::Kernel::unfold_head`]): the search reads an opened form
/// as `unfold!` means it, one layer of the body, so that its arithmetic
/// and constructors are seen where the arguments are known.
fn reveal(k: &c::kernel::Kernel<'_>, l: &[(String, c::LogicalTy)], t: &c::Tm, depth: u32) -> c::Tm {
    if !mentions_open(t) {
        return t.clone();
    }
    // An opened form applied: its arguments read first, then the body.
    if let Some((head, levels, args)) = spine(t)
        && head.ends_with(".open")
    {
        let t = apps(
            c::Tm::Const {
                name: head.to_string(),
                levels: levels.to_vec(),
            },
            args.into_iter().map(|a| reveal(k, l, a, depth)),
        );
        if depth == 0
            && let Some(body) = k.unfold_head(l, &t, head)
        {
            return body;
        }
        return t;
    }
    let go = |u: &c::Tm| Box::new(reveal(k, l, u, depth));
    let under = |u: &c::Tm| Box::new(reveal(k, l, u, depth + 1));
    match t {
        c::Tm::App { f, a } => c::Tm::App { f: go(f), a: go(a) },
        c::Tm::Lam { domain, body } => c::Tm::Lam {
            domain: go(domain),
            body: under(body),
        },
        c::Tm::Pi { domain, body } => c::Tm::Pi {
            domain: go(domain),
            body: under(body),
        },
        c::Tm::LetE { ty, value, body } => c::Tm::LetE {
            ty: go(ty),
            value: go(value),
            body: under(body),
        },
        c::Tm::Field { t, f } => c::Tm::Field {
            t: go(t),
            f: f.clone(),
        },
        t => t.clone(),
    }
}

fn has_record_field(t: &c::Tm) -> bool {
    match t {
        c::Tm::Field { t, .. } => matches!(**t, c::Tm::Record { .. }) || has_record_field(t),
        c::Tm::App { f, a } => has_record_field(f) || has_record_field(a),
        c::Tm::Lam { domain, body } | c::Tm::Pi { domain, body } => {
            has_record_field(domain) || has_record_field(body)
        }
        c::Tm::LetE { ty, value, body } => {
            has_record_field(ty) || has_record_field(value) || has_record_field(body)
        }
        c::Tm::Record { values, .. } | c::Tm::Variant { values, .. } => {
            values.iter().any(has_record_field)
        }
        _ => false,
    }
}

/// `t` with each field of a record value written out replaced by that
/// field's value.
fn record_fields(t: &c::Tm) -> c::Tm {
    let go = |t: &c::Tm| Box::new(record_fields(t));
    match t {
        c::Tm::Field { t: r, f } => match record_fields(r) {
            c::Tm::Record {
                s: c::Shape::Record { fields, .. },
                values,
            } if fields.len() == values.len() => match fields.iter().position(|(g, _)| g == f) {
                Some(i) => values[i].clone(),
                None => c::Tm::Field {
                    t: go(r),
                    f: f.clone(),
                },
            },
            r => c::Tm::Field {
                t: Box::new(r),
                f: f.clone(),
            },
        },
        c::Tm::App { f, a } => apps(record_fields(f), [record_fields(a)]),
        c::Tm::Lam { domain, body } => c::Tm::Lam {
            domain: go(domain),
            body: go(body),
        },
        c::Tm::Pi { domain, body } => c::Tm::Pi {
            domain: go(domain),
            body: go(body),
        },
        c::Tm::LetE { ty, value, body } => c::Tm::LetE {
            ty: go(ty),
            value: go(value),
            body: go(body),
        },
        c::Tm::Record { s, values } => c::Tm::Record {
            s: s.clone(),
            values: values.iter().map(record_fields).collect(),
        },
        c::Tm::Variant { s, v, values } => c::Tm::Variant {
            s: s.clone(),
            v: v.clone(),
            values: values.iter().map(record_fields).collect(),
        },
        _ => t.clone(),
    }
}

/// A number for the names a step adds, `{stem}{n}` and `{stem}{n}.i`,
/// that no name in scope has: from the scope's length up, since a step
/// that replaces a fact (a case of it) keeps that length.
fn fresh(l: &[(String, c::LogicalTy)], stems: &[&str]) -> usize {
    let taken = |n: usize| {
        l.iter().any(|(x, _)| {
            stems.iter().any(|stem| {
                x.strip_prefix(stem)
                    .and_then(|r| r.strip_prefix(&n.to_string()))
                    .is_some_and(|r| r.is_empty() || r.starts_with('.'))
            })
        })
    };
    (l.len()..).find(|n| !taken(*n)).unwrap_or(l.len())
}

/// The name of a fact [`forward_step`] adds.
const FORWARD: &str = "$forward";

/// The goal with the facts that one modus ponens step adds: for each fact
/// `h : p -> q` in scope (a conjunction's part included) and a fact
/// `a : p` there, the fact `q`, as `(fun (x: q) => ..) (h a)`. Once per
/// search ([`solve`]), and only where the facts are syntactically the
/// premise.
fn forward_step(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::Tm> {
    let known = facts(l);
    let mut added: Vec<(c::Tm, c::Tm)> = vec![];
    for (h, t) in &known {
        let c::Tm::Pi { domain, body } = t else {
            continue;
        };
        let Some(q) = super::holes::unshift(body, 1) else {
            continue;
        };
        if q == konst("False")
            || known.iter().any(|(_, u)| *u == q)
            || added.iter().any(|(_, u)| *u == q)
        {
            continue;
        }
        let Some((p, _)) = known.iter().find(|(_, u)| u == &**domain) else {
            continue;
        };
        added.push((apps(h.clone(), [p.clone()]), q));
    }
    // and each field of an equation between values of one constructor
    for (p, q) in injections(k, l) {
        if !known.iter().any(|(_, u)| *u == q) && !added.iter().any(|(_, u)| *u == q) {
            added.push((p, q));
        }
    }
    if added.is_empty() {
        return None;
    }
    let names: Vec<String> = (0..added.len()).map(|i| format!("{FORWARD}{i}")).collect();
    let mut wider = l.to_vec();
    for (x, (_, q)) in names.iter().zip(&added) {
        wider.push((x.clone(), c::LogicalTy::Ty { r#type: q.clone() }));
    }
    let mut t = derive(k, &wider, a)?;
    // each added fact bound to its proof, innermost last
    for (x, (proof, q)) in names.iter().zip(&added).rev() {
        let body = abstract_var(&t, x, 0)?;
        t = c::Tm::App {
            f: Box::new(c::Tm::Lam {
                domain: Box::new(q.clone()),
                body: Box::new(body),
            }),
            a: Box::new(proof.clone()),
        };
    }
    Some(t)
}

pub(super) fn derive(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::Tm> {
    let c::LogicalTy::Ty { r#type: goal } = a else {
        return fact(k, l, a);
    };
    // A goal under a `let` is its body at the value.
    if let c::Tm::LetE { value, body, .. } = goal {
        let goal = super::holes::instantiate(body, value);
        return derive(k, l, &c::LogicalTy::Ty { r#type: goal });
    }
    // A `match` goal on a known value is its arm: the recursor reduces by
    // iota, unfolding no definition.
    if spine(goal).is_some_and(|(h, _, _)| h.ends_with(".rec"))
        && let Some(arm) = k.reduce_head(l, goal)
    {
        return derive(k, l, &c::LogicalTy::Ty { r#type: arm });
    }
    if let Some(t) = fact(k, l, a)
        .or_else(|| equation(k, l, goal))
        .or_else(|| reflect(k, l, goal))
        .or_else(|| bool_branch(k, l, goal))
        .or_else(|| double_negation(k, l, goal))
        .or_else(|| unfolded(k, l, goal))
        .or_else(|| modus_ponens(k, l, goal))
        .or_else(|| rewrite(k, l, goal))
        .or_else(|| nat_difference(k, l, goal))
        .or_else(|| congruence(k, l, goal))
        .or_else(|| same_constructor(k, l, goal))
        .or_else(|| refine(k, l, goal))
        .or_else(|| contradiction(k, l, goal))
        .or_else(|| absurd(k, l, goal))
        .or_else(|| constructors_differ(k, l, goal))
        .or_else(|| ex_falso(k, l, goal))
        .or_else(|| complete(k, l, goal))
        .or_else(|| intro(k, l, goal))
        .or_else(|| cases(k, l, goal))
        .or_else(|| bool_split(k, l, goal))
        .or_else(|| or_cases(k, l, goal))
        .or_else(|| if_split(k, l, goal))
    {
        return Some(t);
    }
    // A computed proof of a closed goal is checked here: `compute`
    // proposes the decider's proof whatever the decider returns.
    if closed(goal)
        && let Some(t) = compute(goal)
        && k.has_type(l, &t, a)
    {
        return Some(t);
    }
    // `!(a = b)` on `Nat`: by `linear` (`logic.hole.linear.goal`).
    if let c::Tm::Pi { body, .. } = goal
        && **body == konst("False")
    {
        return super::linear::prove(k, l, goal).ok();
    }
    let (head, _, args) = spine(goal)?;
    match (head, args.as_slice()) {
        ("Eq", _) => reflexivity(k, l, goal)
            .or_else(|| opening(k, l, goal))
            .or_else(|| super::linear::prove(k, l, goal).ok()),
        ("False", []) => super::linear::prove(k, l, goal).ok(),
        ("Int.le", [zero, e]) if is_int_zero(zero) => {
            int_nonneg(k, l, e).or_else(|| super::linear::prove(k, l, goal).ok())
        }
        ("Int.le" | "Int.lt", [_, _]) => super::linear::prove(k, l, goal).ok(),
        ("Nat.le", [x, y]) => {
            order(k, l, x, y, ORDER_DEPTH).or_else(|| super::linear::prove(k, l, goal).ok())
        }
        ("And", [p, q]) => {
            let part = |t: &c::Tm| derive(k, l, &c::LogicalTy::Ty { r#type: t.clone() });
            Some(apps(
                konst("And.intro"),
                [(*p).clone(), (*q).clone(), part(p)?, part(q)?],
            ))
        }
        // A disjunction by either side. `derive` proposes terms the
        // checker checks later, so the left side's proof is checked here
        // before the right side is given up.
        ("Or", [p, q]) => {
            let side = |t: &c::Tm| {
                let a = c::LogicalTy::Ty { r#type: t.clone() };
                derive(k, l, &a).filter(|h| k.has_type(l, h, &a))
            };
            let (p, q) = ((*p).clone(), (*q).clone());
            if let Some(h) = side(&p) {
                return Some(apps(konst("Or.inl"), [p, q, h]));
            }
            let h = side(&q)?;
            Some(apps(konst("Or.inr"), [p, q, h]))
        }
        _ => None,
    }
}

/// The goal `q` from a fact `h : p -> q` and a proof of `p`, found without
/// `h`, so a search never applies one implication through itself: `h(a)`.
fn modus_ponens(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    l.iter().enumerate().rev().find_map(|(i, (x, b))| {
        let c::LogicalTy::Ty {
            r#type: c::Tm::Pi { domain, body },
        } = b
        else {
            return None;
        };
        let q = super::holes::unshift(body, 1)?;
        if !k.same(l, &q, goal) {
            return None;
        }
        let rest: Vec<_> = l[..i].iter().chain(&l[i + 1..]).cloned().collect();
        let a = derive(
            k,
            &rest,
            &c::LogicalTy::Ty {
                r#type: (**domain).clone(),
            },
        )?;
        Some(c::Tm::App {
            f: Box::new(c::Tm::Var { x: x.clone() }),
            a: Box::new(a),
        })
    })
}

/// `0` as an `Int`.
fn is_int_zero(t: &c::Tm) -> bool {
    matches!(spine(t), Some(("Int.ofNat", _, args))
        if matches!(args.as_slice(), [c::Tm::Nat { n }] if n == "0"))
}

/// `0 <= e` on `Int` (`logic.int`): for `Int.ofNat x` by `0 <= x` on
/// `Nat`; for the normal form `Int.subNatNat p n` of a sum or difference
/// of `Nat` operands by the prelude's `Int.subNatNat_nonneg` from `n <= p`
/// on `Nat`; for `c * x` with a natural `c`, and for `x % y`, from
/// `0 <= x`.
fn int_nonneg(k: &c::kernel::Kernel<'_>, l: &[(String, c::LogicalTy)], e: &c::Tm) -> Option<c::Tm> {
    let goal = c::LogicalTy::Ty {
        r#type: apps(konst("Int.le"), [int_zero(), e.clone()]),
    };
    let proof = match spine(e)? {
        ("Int.ofNat", _, args) => {
            let [x] = args.as_slice() else { return None };
            apps(konst("Nat.zero_le'"), [(*x).clone()])
        }
        ("Int.subNatNat", _, args) => {
            let [p, n] = args.as_slice() else { return None };
            let h = derive(k, l, &nat_le(n, p))?;
            apps(
                konst("Int.subNatNat_nonneg"),
                [(*p).clone(), (*n).clone(), h],
            )
        }
        ("Int.mul", _, args) => {
            let [c, x] = args.as_slice() else { return None };
            let ("Int.ofNat", _, cs) = spine(c)? else {
                return None;
            };
            let [c] = cs.as_slice() else { return None };
            let h = int_nonneg(k, l, x)?;
            apps(
                konst("Int.mul_ofNat_nonneg"),
                [(*c).clone(), (*x).clone(), h],
            )
        }
        ("Int.tmod", _, args) => {
            let [x, y] = args.as_slice() else { return None };
            let h = int_nonneg(k, l, x)?;
            apps(konst("Int.tmod_nonneg"), [(*x).clone(), (*y).clone(), h])
        }
        _ => return None,
    };
    k.has_type(l, &proof, &goal).then_some(proof)
}

fn int_zero() -> c::Tm {
    apps(konst("Int.ofNat"), [c::Tm::Nat { n: "0".into() }])
}

/// How many facts `order` chains through.
const ORDER_DEPTH: u32 = 3;

fn nat_le(x: &c::Tm, y: &c::Tm) -> c::LogicalTy {
    c::LogicalTy::Ty {
        r#type: apps(konst("Nat.le"), [x.clone(), y.clone()]),
    }
}

/// `x <= y` on `Nat` from the prelude's order lemmas (`Nat.lt_le`,
/// `Nat.le_trans`, `Nat.sub_le`, `Nat.le_add`) and the facts in scope:
/// reflexivity, `x - b <= x`, `x <= x + b`, a fact `x <= y` or `x < y`,
/// or a fact `x <= m` (or `x < m`) followed by `m <= y`, through at most
/// `depth` facts; facts include the parts of conjunctions, and a sum
/// `a + b` is also tried as `b + a` (`Nat.le_add_comm`). Each candidate's type is converted to the goal before it
/// is proposed; the checker checks the term again where the hole stands.
fn order(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    x: &c::Tm,
    y: &c::Tm,
    depth: u32,
) -> Option<c::Tm> {
    let goal = nat_le(x, y);
    let fits = |t: &c::LogicalTy| k.conv(l, t, &goal);
    if fits(&nat_le(x, x)) {
        return Some(apps(konst("Nat.le.refl"), [x.clone()]));
    }
    if let Some(("Nat.sub", _, args)) = spine(x)
        && let [a, b] = args.as_slice()
        && fits(&nat_le(x, a))
    {
        return Some(apps(konst("Nat.sub_le"), [(*a).clone(), (*b).clone()]));
    }
    if let Some(("Nat.add", _, args)) = spine(y)
        && let [a, b] = args.as_slice()
        && fits(&nat_le(a, y))
    {
        return Some(apps(konst("Nat.le_add"), [(*a).clone(), (*b).clone()]));
    }
    // Facts `x <= m` and `x < m`, newest first, as a proof of `x <= m`.
    let mut steps = vec![];
    for (h, r#type) in facts(l).into_iter().rev() {
        let Some(("Nat.le", _, args)) = spine(&r#type) else {
            continue;
        };
        let [_, m] = args.as_slice() else {
            continue;
        };
        let t = c::LogicalTy::Ty {
            r#type: r#type.clone(),
        };
        if k.conv(l, &t, &nat_le(x, m)) {
            steps.push(((*m).clone(), h));
        } else if k.conv(l, &t, &nat_le(&apps(konst("Nat.succ"), [x.clone()]), m)) {
            // `x < m`, written so or by computation (`len(Cons(_, r))`
            // is `len(r) + 1`)
            steps.push((
                (*m).clone(),
                apps(konst("Nat.lt_le"), [x.clone(), (*m).clone(), h]),
            ));
        }
    }
    for (m, h) in &steps {
        if fits(&nat_le(x, m)) {
            return Some(h.clone());
        }
    }
    if depth == 0 {
        return None;
    }
    // `a + b <= y` from `b + a <= y` (`Nat.le_add_comm`): a fact names a
    // sum in the order it was written, the normal form in its own.
    if let Some(("Nat.add", _, args)) = spine(x)
        && let [a, b] = args.as_slice()
        && let swapped = apps(konst("Nat.add"), [(*b).clone(), (*a).clone()])
        && let Some(h) = order(k, l, &swapped, y, depth - 1)
    {
        return Some(apps(
            konst("Nat.le_add_comm"),
            [(*a).clone(), (*b).clone(), y.clone(), h],
        ));
    }
    for (m, h) in steps {
        if let Some(rest) = order(k, l, &m, y, depth - 1) {
            return Some(apps(
                konst("Nat.le_trans"),
                [x.clone(), m, y.clone(), h, rest],
            ));
        }
    }
    None
}

/// A comparison `goal`, or its negation, from a fact about its decider:
/// `D x y = true` (or `Bool.not (D x y) = false`) proves it by `D.sound`,
/// and `D x y = false` (or `Bool.not (D x y) = true`) proves its negation
/// by `D.refute`, through the prelude's `Bool.not.false` and
/// `Bool.not.true`.
fn reflect(k: &c::kernel::Kernel<'_>, l: &[(String, c::LogicalTy)], goal: &c::Tm) -> Option<c::Tm> {
    let (negated, comparison) = match goal {
        c::Tm::Pi { domain, body } if **body == konst("False") => (true, &**domain),
        _ => (false, goal),
    };
    let (d, x, y) = decider(comparison)?;
    let decided = apps(konst(d), [x.clone(), y.clone()]);
    let is = |t: c::Tm, b: bool| c::LogicalTy::Ty {
        r#type: c::kernel::eq(c::kernel::bool_ty(), t, bool_const(b)),
    };
    // The decider's value, directly or through `Bool.not`.
    let direct = fact(k, l, &is(decided.clone(), !negated));
    let through = || {
        let not = apps(konst("Bool.not"), [decided.clone()]);
        let h = fact(k, l, &is(not, negated))?;
        let lemma = if negated {
            "Bool.not.true"
        } else {
            "Bool.not.false"
        };
        Some(apps(konst(lemma), [decided.clone(), h]))
    };
    let h = direct.or_else(through)?;
    let lemma = format!("{d}.{}", if negated { "refute" } else { "sound" });
    Some(apps(konst(&lemma), [x.clone(), y.clone(), h]))
}

/// `D x y = true` from a proof of the comparison `D` decides, by the
/// decider's `complete` lemma.
fn complete(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    let (head, levels, args) = spine(goal)?;
    let ("Eq", [ty, t, v]) = (head, args.as_slice()) else {
        return None;
    };
    if levels != [1]
        || !matches!(spine(ty), Some(("Bool", _, a)) if a.is_empty())
        || **v != bool_const(true)
    {
        return None;
    }
    let (d, _, ds) = spine(t)?;
    let [x, y] = ds.as_slice() else {
        return None;
    };
    // `a || b` is `true` where a side is: the goal at that side `true`
    // reduces to `true = true`; `a && b` where both sides are.
    if matches!(d, "Bool.or" | "Bool.and") {
        let side_true = |side: &c::Tm| {
            derive(
                k,
                l,
                &c::LogicalTy::Ty {
                    r#type: c::kernel::eq(c::kernel::bool_ty(), side.clone(), bool_const(true)),
                },
            )
        };
        let along = |side: &c::Tm, h: c::Tm, goal: &c::Tm, p: c::Tm| -> Option<c::Tm> {
            let body = abstract_term(goal, side, 1)?;
            Some(transport(
                &c::kernel::bool_ty(),
                side,
                &bool_const(true),
                &h,
                body,
                p,
            ))
        };
        let refl = apps(
            c::kernel::c("Eq.refl", &[1]),
            [c::kernel::bool_ty(), bool_const(true)],
        );
        if d == "Bool.or" {
            if let Some(h) = side_true(x)
                && let Some(p) = along(x, h, goal, refl.clone())
            {
                return Some(p);
            }
            // `a || true` computes only at a known `a`: by cases on it.
            let h = side_true(y)?;
            let or_true = |a: c::Tm| {
                c::kernel::eq(
                    c::kernel::bool_ty(),
                    apps(konst("Bool.or"), [a, bool_const(true)]),
                    bool_const(true),
                )
            };
            let motive = c::Tm::Lam {
                domain: Box::new(c::kernel::bool_ty()),
                body: Box::new(or_true(c::Tm::Bound { i: 0 })),
            };
            let at_y = apps(
                c::kernel::c("Bool.rec", &[0]),
                [motive, refl.clone(), refl, (*x).clone()],
            );
            return along(y, h, goal, at_y);
        }
        // `a && b`: `b` rewritten first, inside the goal at `a` true.
        let (ha, hb) = (side_true(x)?, side_true(y)?);
        let open = abstract_term(goal, x, 0)?;
        let at_a = super::holes::instantiate(&open, &bool_const(true));
        let inner = along(y, hb, &at_a, refl)?;
        return along(x, ha, goal, inner);
    }
    let (x, y) = ((*x).clone(), (*y).clone());
    let comparison = match d {
        "Nat.ble" => apps(konst("Nat.le"), [x.clone(), y.clone()]),
        "Int.ble" => apps(konst("Int.le"), [x.clone(), y.clone()]),
        "Int.blt" => apps(konst("Int.lt"), [x.clone(), y.clone()]),
        "Nat.beq" => c::kernel::eq(konst("Nat"), x.clone(), y.clone()),
        "Int.beq" => c::kernel::eq(konst("Int"), x.clone(), y.clone()),
        _ => return None,
    };
    let p = derive(k, l, &c::LogicalTy::Ty { r#type: comparison })?;
    Some(apps(konst(&format!("{d}.complete")), [x, y, p]))
}

/// An implication `P -> Q` whose `Q` does not mention its premise: `Q`
/// with a proof of `P` in scope, abstracted over it.
fn intro(k: &c::kernel::Kernel<'_>, l: &[(String, c::LogicalTy)], goal: &c::Tm) -> Option<c::Tm> {
    let c::Tm::Pi { domain, body } = goal else {
        return None;
    };
    // A closed negation is the deciders' (`complete`).
    if **body == konst("False") && closed(goal) {
        return None;
    }
    let h = format!("$intro{}", fresh(l, &["$intro"]));
    let mut inner = l.to_vec();
    inner.push((
        h.clone(),
        c::LogicalTy::Ty {
            r#type: (**domain).clone(),
        },
    ));
    // The body may use the hypothesis (`a && b` with `b` needing `a`).
    let body = super::holes::instantiate(body, &c::Tm::Var { x: h.clone() });
    // a new fact, so the forward step is taken again
    let proof = solve(k, &inner, &c::LogicalTy::Ty { r#type: body })?;
    Some(c::Tm::Lam {
        domain: domain.clone(),
        body: Box::new(abstract_var(&proof, &h, 0)?),
    })
}

/// `!(b === v)` on a `bool` from the fact `b === !v`, which a branch on a
/// `bool` place knows, by the prelude's `Bool.eq_true.ne` or
/// `Bool.eq_false.ne`.
fn bool_branch(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    let inner = negation(goal)?;
    let (head, levels, args) = spine(inner)?;
    let ("Eq", [ty, b, v]) = (head, args.as_slice()) else {
        return None;
    };
    if levels != [1] || **ty != c::kernel::bool_ty() {
        return None;
    }
    let other = if **v == bool_const(true) {
        false
    } else if **v == bool_const(false) {
        true
    } else {
        return None;
    };
    let is = c::LogicalTy::Ty {
        r#type: c::kernel::eq(c::kernel::bool_ty(), (*b).clone(), bool_const(other)),
    };
    let h = fact(k, l, &is)?;
    let lemma = if other {
        "Bool.eq_true.ne"
    } else {
        "Bool.eq_false.ne"
    };
    Some(apps(konst(lemma), [(*b).clone(), h]))
}

/// `!!P` from a proof `p` of `P`: `fun k => k p`. Only where `p` has no
/// binder index to shift under the new one.
fn double_negation(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    let p = negation(negation(goal)?)?;
    let proof = derive(k, l, &c::LogicalTy::Ty { r#type: p.clone() })?;
    if loose_bound(&proof, 0) {
        return None;
    }
    Some(c::Tm::Lam {
        domain: Box::new(goal_domain(goal)?.clone()),
        body: Box::new(c::kernel::app(c::Tm::Bound { i: 0 }, proof)),
    })
}

/// A goal about a variable whose value a fact gives (`x === c`, `c` with no
/// variable): the goal at `c`, proved by the other procedures, moved back
/// along the fact (`Eq.rec`), as a branch on a `bool` place needs for
/// `!b`.
fn rewrite(k: &c::kernel::Kernel<'_>, l: &[(String, c::LogicalTy)], goal: &c::Tm) -> Option<c::Tm> {
    let facts = facts(l);
    // the terms some equation in scope rewrites
    let rewritten: Vec<&c::Tm> = facts
        .iter()
        .filter_map(|(_, b)| match spine(b) {
            Some(("Eq", [1], args)) if args.len() == 3 => Some(args[1]),
            _ => None,
        })
        .collect();
    for (h, b) in &facts {
        let Some(("Eq", levels, args)) = spine(b) else {
            continue;
        };
        let [ty, t, v] = args.as_slice() else {
            continue;
        };
        if levels != [1] || occurs(t, v) || !occurs(t, goal) || closed(t) {
            continue;
        }
        let Some(body) = abstract_term(goal, t, 1) else {
            continue;
        };
        let Some(open) = abstract_term(goal, t, 0) else {
            continue;
        };
        let at = super::holes::instantiate(&open, v);
        // Along a value that no equation in scope rewrites (a constructor
        // at type variables, a numeral), any derivation of the goal: `t`
        // leaves it and nothing rewritable enters, so a chain of rewrites
        // ends; along one that names a rewritten term (a variant's
        // payload), only reflexivity, `True` or a fact in scope, so
        // rewriting never chains through facts.
        let p = if !rewritten.iter().any(|r| occurs(r, v)) {
            derive(k, l, &c::LogicalTy::Ty { r#type: at })
        } else {
            reflexivity(k, l, &at)
                .or_else(|| trivial(k, l, &at))
                .or_else(|| fact(k, l, &c::LogicalTy::Ty { r#type: at.clone() }))
        };
        let Some(p) = p else {
            continue;
        };
        return Some(transport(ty, t, v, h, body, p));
    }
    None
}

/// The goal from an equation of propositions in scope, `h : P = Q` with
/// `P` the goal up to conversion, and a derivation of `Q`: what `unfold!`
/// of a call of a logic fn to `Prop` states (`logic.unfold`).
fn unfolded(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    for (h, b) in facts(l) {
        let Some(("Eq", levels, args)) = spine(&b) else {
            continue;
        };
        let [ty, p, q] = args.as_slice() else {
            continue;
        };
        if levels != [1] || !matches!(ty, c::Tm::Sort { u: 0 }) || !k.same(l, p, goal) {
            continue;
        }
        let q = beta_head((*q).clone());
        // The equation is used once: its right side is derived without it.
        let c::Tm::Var { x } = &h else {
            continue;
        };
        let rest: Vec<_> = l.iter().filter(|(y, _)| y != x).cloned().collect();
        let Some(proof) = derive(k, &rest, &c::LogicalTy::Ty { r#type: q.clone() }) else {
            continue;
        };
        // The motive's body is the proposition itself.
        let body = c::Tm::Bound { i: 1 };
        return Some(transport(ty, p, &q, &h, body, proof));
    }
    None
}

/// `(fun x => b) a ..` with its head redexes reduced.
pub(super) fn beta_head(t: c::Tm) -> c::Tm {
    let mut t = t;
    loop {
        let c::Tm::App { f, a } = &t else {
            return t;
        };
        let f = beta_head((**f).clone());
        match f {
            c::Tm::Lam { body, .. } => t = super::holes::instantiate(&body, a),
            f => {
                return c::Tm::App {
                    f: Box::new(f),
                    a: a.clone(),
                };
            }
        }
    }
}

/// `t` occurs in `u`.
pub(super) fn occurs(t: &c::Tm, u: &c::Tm) -> bool {
    abstract_term(u, t, 0).is_some_and(|a| a != *u)
}

/// A proof of `body` at `t` from `p`, a proof of it at `v`, and `h`, a
/// proof of `t = v` at `ty`: `Eq.rec` along `v = t`, which is `h` turned
/// around by `Eq.rec`. `body` is the motive's body, under the binders of
/// the value (index 1) and of its equation.
pub(super) fn transport(
    ty: &c::Tm,
    t: &c::Tm,
    v: &c::Tm,
    h: &c::Tm,
    body: c::Tm,
    p: c::Tm,
) -> c::Tm {
    let eq = |a: c::Tm, b: c::Tm| c::kernel::eq(ty.clone(), a, b);
    let rec =
        |motive_eq: c::Tm, motive_body: c::Tm, minor: c::Tm, from: c::Tm, to: c::Tm, h: c::Tm| {
            let motive = c::Tm::Lam {
                domain: Box::new(ty.clone()),
                body: Box::new(c::Tm::Lam {
                    domain: Box::new(motive_eq),
                    body: Box::new(motive_body),
                }),
            };
            apps(
                c::kernel::c("Eq.rec", &[0, 1]),
                [ty.clone(), from, motive, minor, to, h],
            )
        };
    // `v = t`, from `h : t = v`.
    let back = rec(
        eq(t.clone(), c::Tm::Bound { i: 0 }),
        eq(c::Tm::Bound { i: 1 }, t.clone()),
        apps(c::kernel::c("Eq.refl", &[1]), [ty.clone(), t.clone()]),
        t.clone(),
        v.clone(),
        h.clone(),
    );
    rec(
        eq(v.clone(), c::Tm::Bound { i: 0 }),
        body,
        p,
        v.clone(),
        t.clone(),
        back,
    )
}

/// A difference of naturals as an `Int`, `Int.subNatNat a b`, is the
/// natural `a - b` where `b <= a` (the prelude's `Int.subNatNat_ofNat`,
/// its side by `linear`): the goal is rewritten there and derived again.
/// Logic writes `a - b` on `Nat` this way; a contract stated over `Int`
/// meets a result computed over `Nat` through it.
fn nat_difference(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    let mut found = vec![];
    differences(goal, &mut found);
    for t in found {
        let Some(("Int.subNatNat", _, args)) = spine(&t) else {
            continue;
        };
        let [a, b] = args.as_slice() else {
            continue;
        };
        let le = apps(konst("Nat.le"), [(*b).clone(), (*a).clone()]);
        let Ok(h) = super::linear::prove(k, l, &le) else {
            continue;
        };
        let v = apps(
            konst("Int.ofNat"),
            [apps(konst("Nat.sub"), [(*a).clone(), (*b).clone()])],
        );
        let eq = apps(
            konst("Int.subNatNat_ofNat"),
            [(*a).clone(), (*b).clone(), h],
        );
        let (Some(body), Some(open)) = (abstract_term(goal, &t, 1), abstract_term(goal, &t, 0))
        else {
            continue;
        };
        let at = super::holes::instantiate(&open, &v);
        let Some(p) = derive(k, l, &c::LogicalTy::Ty { r#type: at }) else {
            continue;
        };
        return Some(transport(&konst("Int"), &t, &v, &eq, body, p));
    }
    None
}

/// The `Int.subNatNat a b` terms of `t` that name no binder of `t`.
fn differences(t: &c::Tm, out: &mut Vec<c::Tm>) {
    if let Some(("Int.subNatNat", _, args)) = spine(t)
        && args.len() == 2
        && !loose_bound(t, 0)
        && !out.contains(t)
    {
        out.push(t.clone());
    }
    match t {
        c::Tm::App { f, a } => {
            differences(f, out);
            differences(a, out);
        }
        c::Tm::Lam { domain, body } | c::Tm::Pi { domain, body } => {
            differences(domain, out);
            differences(body, out);
        }
        _ => {}
    }
}

/// `logic.match.refine`: a fact that names a variable `x` with a known
/// `x = v`, `v` a constructor applied to terms, is also known at `v`: the
/// goal is that fact at `v`, or the fact at `v` is `False`.
fn refine(k: &c::kernel::Kernel<'_>, l: &[(String, c::LogicalTy)], goal: &c::Tm) -> Option<c::Tm> {
    let ty_of = |t: &c::Tm| c::LogicalTy::Ty { r#type: t.clone() };
    let want = ty_of(goal);
    let falsity = ty_of(&konst("False"));
    for (h, b) in l.iter().rev() {
        let c::LogicalTy::Ty { r#type } = b else {
            continue;
        };
        let Some(("Eq", levels, args)) = spine(r#type) else {
            continue;
        };
        let [ty, c::Tm::Var { x }, v] = args.as_slice() else {
            continue;
        };
        if levels != [1] || v.any_var(&|y| y == x) || !constructor_headed(v) {
            continue;
        }
        for (g, f) in l.iter().rev() {
            let c::LogicalTy::Ty { r#type: f } = f else {
                continue;
            };
            if g == h || !f.any_var(&|y| y == x) {
                continue;
            }
            let Some(body) = abstract_var(f, x, 1) else {
                continue;
            };
            let at = ty_of(&f.subst(&[(x.clone(), (*v).clone())]));
            let var = c::Tm::Var { x: x.clone() };
            let p = forward(
                ty,
                &var,
                v,
                &c::Tm::Var { x: h.clone() },
                body,
                c::Tm::Var { x: g.clone() },
            );
            if k.conv(l, &at, &want) {
                return Some(p);
            }
            if k.conv(l, &at, &falsity) {
                return Some(apps(c::kernel::c("False.elim", &[0]), [goal.clone(), p]));
            }
        }
    }
    None
}

/// A struct or variant value, or a constant applied to terms.
fn constructor_headed(v: &c::Tm) -> bool {
    let mut head = v;
    while let c::Tm::App { f, .. } = head {
        head = f;
    }
    matches!(
        head,
        c::Tm::Const { .. } | c::Tm::Record { .. } | c::Tm::Variant { .. }
    )
}

/// A proof of `body` at `v` from `p`, a proof of it at `t`, and `h`, a
/// proof of `t = v` at `ty`: `Eq.rec` along `h`.
pub(super) fn forward(ty: &c::Tm, t: &c::Tm, v: &c::Tm, h: &c::Tm, body: c::Tm, p: c::Tm) -> c::Tm {
    let motive = c::Tm::Lam {
        domain: Box::new(ty.clone()),
        body: Box::new(c::Tm::Lam {
            domain: Box::new(c::kernel::eq(ty.clone(), t.clone(), c::Tm::Bound { i: 0 })),
            body: Box::new(body),
        }),
    };
    apps(
        c::kernel::c("Eq.rec", &[0, 1]),
        [ty.clone(), t.clone(), motive, p, v.clone(), h.clone()],
    )
}

/// A goal that converts to `True`.
fn trivial(k: &c::kernel::Kernel<'_>, l: &[(String, c::LogicalTy)], goal: &c::Tm) -> Option<c::Tm> {
    let a = c::LogicalTy::Ty {
        r#type: goal.clone(),
    };
    let t = c::LogicalTy::Ty {
        r#type: konst("True"),
    };
    k.conv(l, &a, &t).then(|| konst("True.intro"))
}

/// The facts `t = v` with `v` closed, each with its type and proof: an
/// equation, or a `bool` place's test.
fn equations(l: &[(String, c::LogicalTy)]) -> Vec<(c::Tm, c::Tm, c::Tm, c::Tm)> {
    let mut out = vec![];
    for (h, b) in l.iter().rev() {
        let h = c::Tm::Var { x: h.clone() };
        match b {
            c::LogicalTy::Ty {
                r#type: c::Tm::IsBool { t, value },
            } => {
                // A comparison's decider at `true` is also the equation it
                // decides, by the decider's `sound` lemma.
                if *value
                    && let Some((d, _, a)) = spine(t)
                    && let &[x, y] = a.as_slice()
                    && (d == "Nat.beq" || d == "Int.beq")
                    && closed(y)
                {
                    let ty = konst(if d == "Nat.beq" { "Nat" } else { "Int" });
                    let sound = apps(
                        konst(&format!("{d}.sound")),
                        [x.clone(), y.clone(), h.clone()],
                    );
                    out.push((ty, x.clone(), y.clone(), sound));
                }
                out.push((konst("Bool"), (**t).clone(), bool_const(*value), h))
            }
            c::LogicalTy::Ty { r#type } => {
                if let Some(("Eq", levels, args)) = spine(r#type)
                    && levels == [1]
                    && let [ty, t, v] = args.as_slice()
                    && closed(v)
                {
                    out.push(((*ty).clone(), (*t).clone(), (*v).clone(), h));
                }
            }
            _ => {}
        }
    }
    out
}

/// `C t1 .. tn = C v1 .. vn` where the goal's left side converts to
/// `C t1 .. tn`: each `vi` that a fact `ti = vi` gives is replaced by its
/// `ti`, the others kept, and the facts transport `C v1 .. vn = C v1 .. vn`
/// to it one at a time. A struct's model meets a pattern with literal
/// fields this way (`ops.match.named`).
fn congruence(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    let ("Eq", levels, args) = spine(goal)? else {
        return None;
    };
    let [ty, _, rhs] = args.as_slice() else {
        return None;
    };
    if levels != [1] {
        return None;
    }
    let mut parts = vec![];
    let mut head = *rhs;
    while let c::Tm::App { f, a } = head {
        parts.push((**a).clone());
        head = f;
    }
    if !matches!(head, c::Tm::Const { .. }) || parts.is_empty() {
        return None;
    }
    parts.reverse();
    let facts = equations(l);
    let mut state = parts.clone();
    let mut proof = apps(
        c::kernel::c("Eq.refl", &[1]),
        [(*ty).clone(), (*rhs).clone()],
    );
    let mut any = false;
    for i in 0..parts.len() {
        let Some((fty, t, v, h)) = facts
            .iter()
            .find(|f| f.1 != parts[i] && k.same(l, &f.2, &parts[i]))
        else {
            continue;
        };
        let mut with = state.clone();
        with[i] = c::Tm::Bound { i: 1 };
        let body = c::kernel::eq((*ty).clone(), apps(head.clone(), with), (*rhs).clone());
        proof = transport(fty, t, v, h, body, proof);
        state[i] = t.clone();
        any = true;
    }
    let unfolded = c::LogicalTy::Ty {
        r#type: c::kernel::eq((*ty).clone(), apps(head.clone(), state), (*rhs).clone()),
    };
    let a = c::LogicalTy::Ty {
        r#type: goal.clone(),
    };
    (any && k.conv(l, &a, &unfolded)).then_some(proof)
}

/// `t` with the variable `x` replaced by the binder index `depth` (counted
/// from where `t` stands), shifting under `t`'s own binders; `None` where
/// `t` has a form this walk does not look into.
pub(super) fn abstract_var(t: &c::Tm, x: &str, depth: u32) -> Option<c::Tm> {
    abstract_term(t, &c::Tm::Var { x: x.to_string() }, depth)
}

/// `t` with each occurrence of `target`, a term with no loose binder,
/// replaced by the binder `depth`.
pub(super) fn abstract_term(t: &c::Tm, target: &c::Tm, depth: u32) -> Option<c::Tm> {
    if t == target {
        return Some(c::Tm::Bound { i: depth });
    }
    Some(match t {
        c::Tm::Var { .. } | c::Tm::Const { .. } | c::Tm::Nat { .. } | c::Tm::Sort { .. } => {
            t.clone()
        }
        c::Tm::Bound { .. } => t.clone(),
        c::Tm::App { f, a } => c::kernel::app(
            abstract_term(f, target, depth)?,
            abstract_term(a, target, depth)?,
        ),
        c::Tm::Lam { domain, body } => c::Tm::Lam {
            domain: Box::new(abstract_term(domain, target, depth)?),
            body: Box::new(abstract_term(body, target, depth + 1)?),
        },
        c::Tm::Pi { domain, body } => c::Tm::Pi {
            domain: Box::new(abstract_term(domain, target, depth)?),
            body: Box::new(abstract_term(body, target, depth + 1)?),
        },
        c::Tm::Model { t, r } => c::Tm::Model {
            t: Box::new(abstract_term(t, target, depth)?),
            r: Box::new(abstract_term(r, target, depth)?),
        },
        c::Tm::LetE { ty, value, body } => c::Tm::LetE {
            ty: Box::new(abstract_term(ty, target, depth)?),
            value: Box::new(abstract_term(value, target, depth)?),
            body: Box::new(abstract_term(body, target, depth + 1)?),
        },
        c::Tm::Field { t, f } => c::Tm::Field {
            t: Box::new(abstract_term(t, target, depth)?),
            f: f.clone(),
        },
        c::Tm::SetField { t, f, v } => c::Tm::SetField {
            t: Box::new(abstract_term(t, target, depth)?),
            f: f.clone(),
            v: Box::new(abstract_term(v, target, depth)?),
        },
        c::Tm::Record { s, values } => c::Tm::Record {
            s: s.clone(),
            values: abstract_all(values, target, depth)?,
        },
        c::Tm::Variant { s, v, values } => c::Tm::Variant {
            s: s.clone(),
            v: v.clone(),
            values: abstract_all(values, target, depth)?,
        },
        c::Tm::IsBool { t, value } => c::Tm::IsBool {
            t: Box::new(abstract_term(t, target, depth)?),
            value: *value,
        },
        c::Tm::Cases { s, t, r, arms } => c::Tm::Cases {
            s: s.clone(),
            t: Box::new(abstract_term(t, target, depth)?),
            r: Box::new(abstract_term(r, target, depth)?),
            arms: abstract_all(arms, target, depth)?,
        },
        // A hole names no variable: its goal, beside it, is abstracted.
        c::Tm::ShapeTy { .. } | c::Tm::Unrepresented { .. } | c::Tm::Hole { .. } => t.clone(),
        _ => return None,
    })
}

fn abstract_all(ts: &[c::Tm], target: &c::Tm, depth: u32) -> Option<Vec<c::Tm>> {
    ts.iter().map(|t| abstract_term(t, target, depth)).collect()
}

/// `P` of `P -> False`.
fn negation(t: &c::Tm) -> Option<&c::Tm> {
    match t {
        c::Tm::Pi { domain, body } if **body == konst("False") => Some(domain),
        _ => None,
    }
}

fn goal_domain(t: &c::Tm) -> Option<&c::Tm> {
    match t {
        c::Tm::Pi { domain, .. } => Some(domain),
        _ => None,
    }
}

/// `t` mentions a binder index `depth` or more, or has a form this walk
/// does not look into.
fn loose_bound(t: &c::Tm, depth: u32) -> bool {
    match t {
        c::Tm::Bound { i } => *i >= depth,
        c::Tm::Var { .. } | c::Tm::Const { .. } | c::Tm::Nat { .. } | c::Tm::Sort { .. } => false,
        c::Tm::App { f, a } => loose_bound(f, depth) || loose_bound(a, depth),
        c::Tm::Lam { domain, body } | c::Tm::Pi { domain, body } => {
            loose_bound(domain, depth) || loose_bound(body, depth + 1)
        }
        _ => true,
    }
}

fn bool_const(b: bool) -> c::Tm {
    konst(if b { "Bool.true" } else { "Bool.false" })
}

/// No local and no hole: the goal's truth does not depend on the run.
fn closed(t: &c::Tm) -> bool {
    !t.any_var(&|_| true) && t.holes().is_empty()
}

fn konst(name: &str) -> c::Tm {
    c::kernel::c(name, &[])
}

/// The head constant of `t` and its arguments.
fn spine(t: &c::Tm) -> Option<(&str, &[u32], Vec<&c::Tm>)> {
    let mut args = Vec::new();
    let mut f = t;
    while let c::Tm::App { f: g, a } = f {
        args.push(&**a);
        f = g;
    }
    args.reverse();
    match f {
        c::Tm::Const { name, levels } => Some((name, levels, args)),
        _ => None,
    }
}

/// `Eq.refl.{1} Bool b`, the certificate that a decider returned `b`.
fn decided_as(b: bool) -> c::Tm {
    apps(
        c::kernel::c("Eq.refl", &[1]),
        [c::kernel::bool_ty(), bool_const(b)],
    )
}

/// The decider of a comparison `goal` and its two operands: `Nat.le`,
/// `Int.le`, `Int.lt`, and `=` on `Nat` and `Int`.
fn decider(goal: &c::Tm) -> Option<(&'static str, &c::Tm, &c::Tm)> {
    let (head, levels, args) = spine(goal)?;
    match (head, args.as_slice()) {
        ("Nat.le", [x, y]) => Some(("Nat.ble", x, y)),
        ("Int.le", [x, y]) => Some(("Int.ble", x, y)),
        ("Int.lt", [x, y]) => Some(("Int.blt", x, y)),
        ("Eq", [ty, x, y]) if levels == [1] => match spine(ty)? {
            ("Nat", _, a) if a.is_empty() => Some(("Nat.beq", x, y)),
            ("Int", _, a) if a.is_empty() => Some(("Int.beq", x, y)),
            _ => None,
        },
        _ => None,
    }
}

/// A proof of the closed proposition `goal` by its deciders, when the
/// prelude has one for its form: `True`, `And`, a comparison (`decider`),
/// and the negation of a comparison, by the decider's `refute` lemma at
/// `false`.
fn compute(goal: &c::Tm) -> Option<c::Tm> {
    let by = |lemma: String, x: &c::Tm, y: &c::Tm, b: bool| {
        Some(apps(konst(&lemma), [x.clone(), y.clone(), decided_as(b)]))
    };
    if let c::Tm::Pi { domain, body } = goal
        && **body == konst("False")
    {
        let (d, x, y) = decider(domain)?;
        return by(format!("{d}.refute"), x, y, false);
    }
    if let Some((d, x, y)) = decider(goal) {
        return by(format!("{d}.sound"), x, y, true);
    }
    let (head, _, args) = spine(goal)?;
    match (head, args.as_slice()) {
        ("True", []) => Some(konst("True.intro")),
        ("And", [p, q]) => Some(apps(
            konst("And.intro"),
            [(*p).clone(), (*q).clone(), compute(p)?, compute(q)?],
        )),
        _ => None,
    }
}

/// The goal by cases on a fact that is a logical `if` (`logic.if`): the
/// fact `h : Bool.rec M F T c (refl c)` (the `if` on the decider `c`,
/// each branch under the decision) gives, in each case of `c`, that
/// branch's proposition and the decision, and the goal is derived in both
/// without `h`, so a search splits on each such fact at most once.
fn cases(k: &c::kernel::Kernel<'_>, l: &[(String, c::LogicalTy)], goal: &c::Tm) -> Option<c::Tm> {
    use super::holes::shift;
    for (h, b) in l.iter().rev() {
        let c::LogicalTy::Ty { r#type } = b else {
            continue;
        };
        let Some(("Bool.rec", [1], args)) = spine(r#type) else {
            continue;
        };
        let [m, f, t, d, e] = args.as_slice() else {
            continue;
        };
        let rest: Vec<_> = l.iter().filter(|(y, _)| y != h).cloned().collect();
        // The case of `d` at `b`, from its branch `fun e: d = b => P`.
        let branch = |minor: &c::Tm| -> Option<c::Tm> {
            let c::Tm::Lam { domain, body } = minor else {
                return None;
            };
            let n = fresh(l, &["$case", "$fact"]);
            let (x, y) = (format!("$case{n}"), format!("$fact{n}"));
            let fact = super::holes::instantiate(body, &c::Tm::Var { x: x.clone() });
            let mut inner = rest.clone();
            inner.push((
                x.clone(),
                c::LogicalTy::Ty {
                    r#type: (**domain).clone(),
                },
            ));
            inner.push((
                y.clone(),
                c::LogicalTy::Ty {
                    r#type: fact.clone(),
                },
            ));
            let p = derive(
                k,
                &inner,
                &c::LogicalTy::Ty {
                    r#type: goal.clone(),
                },
            )?;
            let under = c::Tm::Lam {
                domain: Box::new(fact),
                body: Box::new(abstract_var(&p, &y, 0)?),
            };
            Some(c::Tm::Lam {
                domain: domain.clone(),
                body: Box::new(abstract_var(&under, &x, 0)?),
            })
        };
        let (Some(no), Some(yes)) = (branch(f), branch(t)) else {
            continue;
        };
        // `fun x: Bool => (e: d = x) -> Bool.rec M F T x e -> goal`
        let motive = c::Tm::Lam {
            domain: Box::new(c::kernel::bool_ty()),
            body: Box::new(c::Tm::Pi {
                domain: Box::new(c::kernel::eq(
                    c::kernel::bool_ty(),
                    shift(d, 1),
                    c::Tm::Bound { i: 0 },
                )),
                body: Box::new(c::Tm::Pi {
                    domain: Box::new(apps(
                        c::kernel::c("Bool.rec", &[1]),
                        [
                            shift(m, 2),
                            shift(f, 2),
                            shift(t, 2),
                            c::Tm::Bound { i: 1 },
                            c::Tm::Bound { i: 0 },
                        ],
                    )),
                    body: Box::new(shift(goal, 3)),
                }),
            }),
        };
        let proof = apps(
            c::kernel::c("Bool.rec", &[0]),
            [
                motive,
                no,
                yes,
                (*d).clone(),
                (*e).clone(),
                c::Tm::Var { x: h.clone() },
            ],
        );
        return Some(proof);
    }
    None
}

/// The goal from a disjunction in scope, `h : P || Q`, in each case: with
/// `P`, and with `Q`, and without `h` (`Or.elim`).
fn or_cases(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    for (name, a) in l {
        let c::LogicalTy::Ty { r#type: u } = a else {
            continue;
        };
        let Some(("Or", _, args)) = spine(u) else {
            continue;
        };
        let [p, q] = args.as_slice() else {
            continue;
        };
        let rest: Vec<(String, c::LogicalTy)> =
            l.iter().filter(|(y, _)| y != name).cloned().collect();
        let case = |side: &c::Tm| -> Option<c::Tm> {
            let h = format!("{name}.case");
            let mut inner = rest.clone();
            inner.push((
                h.clone(),
                c::LogicalTy::Ty {
                    r#type: side.clone(),
                },
            ));
            let proof = solve(
                k,
                &inner,
                &c::LogicalTy::Ty {
                    r#type: goal.clone(),
                },
            )?;
            Some(c::Tm::Lam {
                domain: Box::new(side.clone()),
                body: Box::new(abstract_var(&proof, &h, 0)?),
            })
        };
        let (Some(left), Some(right)) = (case(p), case(q)) else {
            continue;
        };
        return Some(apps(
            konst("Or.elim"),
            [
                (*p).clone(),
                (*q).clone(),
                goal.clone(),
                c::Tm::Var { x: name.clone() },
                left,
                right,
            ],
        ));
    }
    None
}

/// A goal `X = v` on `Bool` by cases on a `Bool` atom `b` of `X` that a
/// fact in scope states something of (`b = true` in it) and that no fact
/// decides yet: the goal from `b = false`, and from `b = true`, joined by
/// `Bool.rec` at `fun x => b = x -> goal` and `Eq.refl b`. A connective's
/// value under one of its operands' cases (`!r` from what `r` means).
/// A disjunction `P || Q` by cases on a `Bool` atom of a `bool` fact in
/// scope, the facts that mention it carried into each case at its value
/// (`Bool.rec` at `fun x => b = x -> F[x] -> goal`).
fn bool_split(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    fn atoms<'t>(t: &'t c::Tm, out: &mut Vec<&'t c::Tm>) {
        match spine(t) {
            Some(("Bool.not" | "Bool.and" | "Bool.or", _, args)) => {
                for a in args {
                    atoms(a, out);
                }
            }
            Some(("Bool.true" | "Bool.false", _, _)) => {}
            _ => out.push(t),
        }
    }
    let facts = facts(l);
    // A `bool` equation splits on its own atoms; a disjunction on the
    // atoms of a `bool` fact, whose cases each decide one side.
    let mut found = vec![];
    let disjunction = matches!(spine(goal), Some(("Or", _, _)));
    match spine(goal) {
        Some(("Eq", [1], args)) if args.len() == 3 && *args[0] == c::kernel::bool_ty() => {
            atoms(args[1], &mut found);
        }
        Some(("Or", _, args)) if args.len() == 2 => {
            for (_, u) in &facts {
                if let Some(("Eq", [1], args)) = spine(u)
                    && let [ty, x, v] = args.as_slice()
                    && **ty == c::kernel::bool_ty()
                    && matches!(spine(v), Some(("Bool.true" | "Bool.false", _, _)))
                {
                    atoms(x, &mut found);
                }
            }
        }
        _ => return None,
    }
    let is = |b: &c::Tm, v: bool| c::kernel::eq(c::kernel::bool_ty(), b.clone(), bool_const(v));
    let b = found.into_iter().find(|b| {
        let (yes, no) = (is(b, true), is(b, false));
        !facts.iter().any(|(_, u)| *u == yes || *u == no)
            && (disjunction || facts.iter().any(|(_, u)| occurs(&yes, u)))
    })?;
    // For a disjunction, the facts that mention `b` are taken into the
    // cases at its value, so a case of `a || c` reads `c` alone.
    let carried: Vec<(c::Tm, c::Tm)> = if disjunction {
        facts
            .iter()
            .filter(|(_, u)| occurs(b, u))
            .map(|(h, u)| (h.clone(), u.clone()))
            .collect()
    } else {
        vec![]
    };
    let at = |u: &c::Tm, v: &c::Tm| -> Option<c::Tm> {
        Some(super::holes::instantiate(&abstract_term(u, b, 0)?, v))
    };
    // `b = v -> F1[v] -> .. -> goal`, its hypotheses named `names`.
    let premises = |v: &c::Tm| -> Option<Vec<c::Tm>> {
        let mut ps = vec![c::kernel::eq(c::kernel::bool_ty(), b.clone(), v.clone())];
        for (_, u) in &carried {
            ps.push(at(u, v)?);
        }
        Some(ps)
    };
    let close = |ps: &[c::Tm], names: &[String], mut body: c::Tm, binder: bool| -> Option<c::Tm> {
        for (p, x) in ps.iter().zip(names).rev() {
            let inner = abstract_var(&body, x, 0)?;
            body = if binder {
                c::Tm::Lam {
                    domain: Box::new(p.clone()),
                    body: Box::new(inner),
                }
            } else {
                c::Tm::Pi {
                    domain: Box::new(p.clone()),
                    body: Box::new(inner),
                }
            };
        }
        Some(body)
    };
    let n = fresh(l, &["$split"]);
    let names: Vec<String> = (0..=carried.len())
        .map(|i| format!("$split{n}.{i}"))
        .collect();
    let branch = |v: bool| -> Option<c::Tm> {
        let ps = premises(&bool_const(v))?;
        let mut inner = l.to_vec();
        for (x, p) in names.iter().zip(&ps) {
            inner.push((x.clone(), c::LogicalTy::Ty { r#type: p.clone() }));
        }
        // a case adds a fact, so the forward step is taken again
        let p = solve(
            k,
            &inner,
            &c::LogicalTy::Ty {
                r#type: goal.clone(),
            },
        )?;
        close(&ps, &names, p, true)
    };
    let (no, yes) = (branch(false)?, branch(true)?);
    // `fun x: Bool => b = x -> F1[x] -> .. -> goal`
    let x = format!("$split{n}.x");
    let motive_body = close(
        &premises(&c::Tm::Var { x: x.clone() })?,
        &names,
        goal.clone(),
        false,
    )?;
    let motive = c::Tm::Lam {
        domain: Box::new(c::kernel::bool_ty()),
        body: Box::new(abstract_var(&motive_body, &x, 0)?),
    };
    let refl = apps(
        c::kernel::c("Eq.refl", &[1]),
        [c::kernel::bool_ty(), b.clone()],
    );
    Some(apps(
        c::kernel::c("Bool.rec", &[0]),
        [motive, no, yes, b.clone(), refl]
            .into_iter()
            .chain(carried.iter().map(|(h, _)| h.clone())),
    ))
}

/// Any goal from facts `n : P -> False` and `p : P` both in scope (the
/// negation of a comparison its decider refuted, and the comparison).
/// A value whose head reduction (no unfolding) is a constructor of an
/// inductive type of the program, at its parameters and fields.
struct CtorValue<'p> {
    ind: &'p proverb_core::proof_kernel::Inductive,
    ctor: usize,
    params: Vec<c::Tm>,
    fields: Vec<c::Tm>,
}

impl<'p> CtorValue<'p> {
    fn of(k: &c::kernel::Kernel<'p>, l: &[(String, c::LogicalTy)], t: &c::Tm) -> Option<Self> {
        let t = k.reduce_head(l, t).unwrap_or_else(|| t.clone());
        let (name, _, args) = spine(&t)?;
        k.program.inductives.iter().find_map(|ind| {
            let ctor = ind.ctors.iter().position(|c| c.name == name)?;
            let n = ind.params as usize;
            let params = args.get(..n)?.iter().map(|a| (*a).clone()).collect();
            let fields = args[n..].iter().map(|a| reduced(k, l, a)).collect();
            Some(CtorValue {
                ind,
                ctor,
                params,
                fields,
            })
        })
    }

    /// The constructor `j`'s field types at the parameters, each under the
    /// fields before it, and how many fields are recursive; `None` for a
    /// recursive field under arguments.
    fn telescope(&self, j: usize) -> Option<(Vec<c::Tm>, usize)> {
        let mut t = c::kernel::embed(&self.ind.ctors[j].r#type);
        for a in &self.params {
            let c::Tm::Pi { body, .. } = t else {
                return None;
            };
            t = super::holes::instantiate(&body, a);
        }
        let (mut fields, mut recursive) = (vec![], 0);
        let me = konst(&self.ind.name);
        while let c::Tm::Pi { domain, body } = t {
            if spine(&domain).is_some_and(|(n, _, _)| n == self.ind.name) {
                recursive += 1;
            } else if occurs(&me, &domain) {
                return None;
            }
            fields.push(*domain);
            t = *body;
        }
        Some((fields, recursive))
    }

    /// `fun z _ => T.rec params (fun _ => Prop) minors z` under the two
    /// binders of [`forward`]'s motive: a proposition about `z` by its
    /// constructor, `at(j, fields)` for constructor `j`'s fields (bound
    /// variables, the last field innermost) and `True` for the others
    /// when `only` names one.
    fn by_cases(&self, at: impl Fn(usize, usize) -> c::Tm, only: Option<usize>) -> Option<c::Tm> {
        let mut minors = vec![];
        for j in 0..self.ind.ctors.len() {
            let (fields, recursive) = self.telescope(j)?;
            let mut m = match only {
                Some(o) if o != j => konst("True"),
                _ => {
                    // under the fields and the recursive hypotheses
                    let shifted = at(j, fields.len());
                    super::holes::shift(&shifted, recursive as u32)
                }
            };
            for _ in 0..recursive {
                m = c::Tm::Lam {
                    domain: Box::new(c::Tm::Sort { u: 0 }),
                    body: Box::new(m),
                };
            }
            for f in fields.into_iter().rev() {
                m = c::Tm::Lam {
                    domain: Box::new(f),
                    body: Box::new(m),
                };
            }
            minors.push(m);
        }
        let self_ty = apps(konst(&self.ind.name), self.params.iter().cloned());
        let motive = c::Tm::Lam {
            domain: Box::new(self_ty),
            body: Box::new(c::Tm::Sort { u: 0 }),
        };
        Some(apps(
            c::kernel::c(&format!("{}.rec", self.ind.name), &[1]),
            self.params
                .iter()
                .cloned()
                .chain([motive])
                .chain(minors)
                .chain([c::Tm::Bound { i: 1 }]),
        ))
    }
}

/// `t` with its head reduced (no unfolding) and its arguments in turn:
/// a field of a value read back from its encoding (`PSigma.fst (..)`).
fn reduced(k: &c::kernel::Kernel<'_>, l: &[(String, c::LogicalTy)], t: &c::Tm) -> c::Tm {
    let t = k.reduce_head(l, t).unwrap_or_else(|| t.clone());
    match t {
        c::Tm::App { f, a } => c::kernel::app(reduced(k, l, &f), reduced(k, l, &a)),
        t => t,
    }
}

/// Whether `t` names a variable bound outside it.
fn has_loose(t: &c::Tm) -> bool {
    super::holes::unshift(t, u32::MAX).is_none()
}

/// The equations of type `Eq ty x y` in scope whose sides are
/// constructor values of one inductive type.
fn constructor_equations<'p>(
    k: &c::kernel::Kernel<'p>,
    l: &[(String, c::LogicalTy)],
) -> Vec<(c::Tm, c::Tm, c::Tm, c::Tm, CtorValue<'p>, CtorValue<'p>)> {
    let mut out = vec![];
    for (h, b) in facts(l) {
        let Some(("Eq", [1], args)) = spine(&b) else {
            continue;
        };
        let [ty, x, y] = args.as_slice() else {
            continue;
        };
        if let (Some(cx), Some(cy)) = (CtorValue::of(k, l, x), CtorValue::of(k, l, y))
            && std::ptr::eq(cx.ind, cy.ind)
        {
            out.push((h, (*ty).clone(), (*x).clone(), (*y).clone(), cx, cy));
        }
    }
    out
}

/// `False` from an equation in scope between two different constructors
/// of one inductive type (after head reduction, no unfolding): along it,
/// `T.rec` at `fun _ => Prop` with `True` at the left constructor and
/// `False` at every other turns `True.intro` into a proof of `False`.
fn constructors_differ(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    if *goal != konst("False") {
        return None;
    }
    for (h, ty, x, y, cx, cy) in constructor_equations(k, l) {
        if cx.ctor == cy.ctor {
            continue;
        }
        let left = cx.ctor;
        let Some(motive) =
            cx.by_cases(|j, _| konst(if j == left { "True" } else { "False" }), None)
        else {
            continue;
        };
        return Some(forward(&ty, &x, &y, &h, motive, konst("True.intro")));
    }
    None
}

/// The field equations of the equations in scope between values of one
/// constructor, each with its proof: field `i` of `C xs = C ys` is
/// `xs_i = ys_i`, along the equation from `Eq.refl xs_i` at the motive
/// that is `xs_i = z_i` at `C`'s fields `z` (and `True` elsewhere).
fn injections(k: &c::kernel::Kernel<'_>, l: &[(String, c::LogicalTy)]) -> Vec<(c::Tm, c::Tm)> {
    let mut out = vec![];
    for (h, ty, x, y, cx, cy) in constructor_equations(k, l) {
        if cx.ctor != cy.ctor {
            continue;
        }
        let Some((tys, _)) = cx.telescope(cx.ctor) else {
            continue;
        };
        for (i, fty) in tys.iter().enumerate() {
            let (xi, yi) = (&cx.fields[i], &cy.fields[i]);
            // a field type that depends on earlier fields is left alone
            if xi == yi || has_loose(fty) {
                continue;
            }
            let fty = fty.clone();
            let Some(motive) = cx.by_cases(
                |_, k| {
                    // under the fields (field i is bound k - 1 - i) and
                    // the motive's two binders
                    c::kernel::eq(
                        fty.clone(),
                        xi.clone(),
                        c::Tm::Bound {
                            i: (k - 1 - i) as u32,
                        },
                    )
                },
                Some(cx.ctor),
            ) else {
                continue;
            };
            let refl = apps(c::kernel::c("Eq.refl", &[1]), [fty.clone(), xi.clone()]);
            out.push((
                forward(&ty, &x, &y, &h, motive, refl),
                c::kernel::eq(fty, xi.clone(), yi.clone()),
            ));
        }
    }
    out
}

/// `C xs = C ys` (after head reduction) from each field's equation,
/// derived: `Eq.rec` along each field's proof in turn from `Eq.refl`.
fn same_constructor(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    let Some(("Eq", [1], args)) = spine(goal) else {
        return None;
    };
    let [ty, x, y] = args.as_slice() else {
        return None;
    };
    let (cx, cy) = (CtorValue::of(k, l, x)?, CtorValue::of(k, l, y)?);
    if !std::ptr::eq(cx.ind, cy.ind) || cx.ctor != cy.ctor {
        return None;
    }
    let (tys, _) = cx.telescope(cx.ctor)?;
    if tys.iter().any(has_loose) || !cx.fields.iter().zip(&cy.fields).any(|(a, b)| a != b) {
        return None;
    }
    let ctor = konst(&cx.ind.ctors[cx.ctor].name);
    let made = |fields: Vec<c::Tm>| apps(ctor.clone(), cx.params.iter().cloned().chain(fields));
    // `x = C ys_<i xs_>=i`, from `Eq.refl x` (x converts to `C xs`)
    let mut proof = apps(c::kernel::c("Eq.refl", &[1]), [(*ty).clone(), (*x).clone()]);
    for i in 0..tys.len() {
        let (xi, yi) = (&cx.fields[i], &cy.fields[i]);
        if xi == yi {
            continue;
        }
        let p = derive(
            k,
            l,
            &c::LogicalTy::Ty {
                r#type: c::kernel::eq(tys[i].clone(), xi.clone(), yi.clone()),
            },
        )?;
        let fields: Vec<c::Tm> = (0..tys.len())
            .map(|j| match j.cmp(&i) {
                std::cmp::Ordering::Less => cy.fields[j].clone(),
                std::cmp::Ordering::Equal => c::Tm::Bound { i: 1 },
                std::cmp::Ordering::Greater => cx.fields[j].clone(),
            })
            .collect();
        let body = c::kernel::eq((*ty).clone(), (*x).clone(), made(fields));
        proof = forward(&tys[i], xi, yi, &p, body, proof);
    }
    Some(proof)
}

/// Any other goal from `False` by contradictory facts in scope
/// ([`contradiction`], [`constructors_differ`]): `False.elim`.
fn ex_falso(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    goal: &c::Tm,
) -> Option<c::Tm> {
    let falsity = konst("False");
    if *goal == falsity {
        return None;
    }
    // directly, so that this step, tried at every goal, never searches
    let p = decided_both_ways(k, l, true).or_else(|| constructors_differ(k, l, &falsity))?;
    Some(apps(c::kernel::c("False.elim", &[0]), [goal.clone(), p]))
}

fn absurd(k: &c::kernel::Kernel<'_>, l: &[(String, c::LogicalTy)], goal: &c::Tm) -> Option<c::Tm> {
    for (n, b) in facts(l) {
        let Some(p) = negation(&b) else {
            continue;
        };
        let Some(proof) = fact(k, l, &c::LogicalTy::Ty { r#type: p.clone() }) else {
            continue;
        };
        let falsity = c::kernel::app(n, proof);
        if *goal == konst("False") {
            return Some(falsity);
        }
        return Some(apps(
            c::kernel::c("False.elim", &[0]),
            [goal.clone(), falsity],
        ));
    }
    None
}
