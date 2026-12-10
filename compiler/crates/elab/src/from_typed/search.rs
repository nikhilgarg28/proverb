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
        derive(k, l, a)
    }
}

/// The newest fact in `l` whose type converts to `a`.
fn fact(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::Tm> {
    if let Some((x, _)) = l
        .iter()
        .rev()
        .find(|(_, b)| matches!(b, c::LogicalTy::Ty { .. }) && k.conv(l, b, a))
    {
        return Some(c::Tm::Var { x: x.clone() });
    }
    facts(l)
        .into_iter()
        .filter(|(p, _)| !matches!(p, c::Tm::Var { .. }))
        .find(|(_, b)| k.conv(l, &c::LogicalTy::Ty { r#type: b.clone() }, a))
        .map(|(p, _)| p)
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
    let mut out = vec![];
    for (h, b) in l.iter().rev() {
        if let c::LogicalTy::Ty { r#type } = b {
            split(c::Tm::Var { x: h.clone() }, r#type.clone(), 3, &mut out);
        }
    }
    out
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
        let Some(p) = rewrite(k, l, &other) else {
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
    if let Some(t) = fact(k, l, a)
        .or_else(|| equation(k, l, goal))
        .or_else(|| reflect(k, l, goal))
        .or_else(|| bool_branch(k, l, goal))
        .or_else(|| double_negation(k, l, goal))
        .or_else(|| unfolded(k, l, goal))
        .or_else(|| modus_ponens(k, l, goal))
        .or_else(|| rewrite(k, l, goal))
        .or_else(|| congruence(k, l, goal))
        .or_else(|| refine(k, l, goal))
        .or_else(|| contradiction(k, l, goal))
        .or_else(|| absurd(k, l, goal))
        .or_else(|| complete(k, l, goal))
        .or_else(|| intro(k, l, goal))
        .or_else(|| cases(k, l, goal))
    {
        return Some(t);
    }
    if closed(goal)
        && let Some(t) = compute(goal)
    {
        return Some(t);
    }
    let (head, _, args) = spine(goal)?;
    match (head, args.as_slice()) {
        ("Eq", _) => reflexivity(k, l, goal),
        ("Int.le", [zero, e]) if is_int_zero(zero) => int_nonneg(k, l, e),
        ("Nat.le", [x, y]) => order(k, l, x, y, ORDER_DEPTH).or_else(|| linear_le(k, l, x, y)),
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
    let h = format!("$intro{}", l.len());
    let mut inner = l.to_vec();
    inner.push((
        h.clone(),
        c::LogicalTy::Ty {
            r#type: (**domain).clone(),
        },
    ));
    // The body may use the hypothesis (`a && b` with `b` needing `a`).
    let body = super::holes::instantiate(body, &c::Tm::Var { x: h.clone() });
    let proof = derive(k, &inner, &c::LogicalTy::Ty { r#type: body })?;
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
    for (h, b) in facts(l) {
        let Some(("Eq", levels, args)) = spine(&b) else {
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
        // Along a closed value, any derivation of the closed goal; along
        // one that names other variables (a variant's payload), only
        // reflexivity, `True` or a fact in scope, so rewriting never
        // chains through facts.
        let p = if closed(v) && closed(&at) {
            derive(k, l, &c::LogicalTy::Ty { r#type: at })
        } else {
            reflexivity(k, l, &at)
                .or_else(|| trivial(k, l, &at))
                .or_else(|| fact(k, l, &c::LogicalTy::Ty { r#type: at.clone() }))
        };
        let Some(p) = p else {
            continue;
        };
        return Some(transport(ty, t, v, &h, body, p));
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
fn beta_head(t: c::Tm) -> c::Tm {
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
fn occurs(t: &c::Tm, u: &c::Tm) -> bool {
    abstract_term(u, t, 0).is_some_and(|a| a != *u)
}

/// A proof of `body` at `t` from `p`, a proof of it at `v`, and `h`, a
/// proof of `t = v` at `ty`: `Eq.rec` along `v = t`, which is `h` turned
/// around by `Eq.rec`. `body` is the motive's body, under the binders of
/// the value (index 1) and of its equation.
fn transport(ty: &c::Tm, t: &c::Tm, v: &c::Tm, h: &c::Tm, body: c::Tm, p: c::Tm) -> c::Tm {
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
fn forward(ty: &c::Tm, t: &c::Tm, v: &c::Tm, h: &c::Tm, body: c::Tm, p: c::Tm) -> c::Tm {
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
        c::Tm::ShapeTy { .. } | c::Tm::Unrepresented { .. } => t.clone(),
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

/// How many atoms the linear search ([`linear_le`]) considers: past this
/// it gives up, so a goal in a large context costs a bounded amount.
const LINEAR_ATOMS: usize = 48;

/// `t` as an offset `atom + n` (`logic.int`): a numeral is the atom `0`
/// at its value, `x + 1` written `Nat.succ x` or `x + n` with a numeral
/// `n` is `x` at that offset, anything else an atom at offset `0`.
fn offset_form(t: &c::Tm) -> (c::Tm, u128) {
    if let c::Tm::Nat { n } = t
        && let Ok(v) = n.parse::<u128>()
    {
        return (c::Tm::Nat { n: "0".into() }, v);
    }
    match spine(t) {
        Some(("Nat.succ", _, args)) if args.len() == 1 => {
            let (a, o) = offset_form(args[0]);
            match o.checked_add(1) {
                Some(o) => (a, o),
                None => (t.clone(), 0),
            }
        }
        Some(("Nat.add", _, args))
            if args.len() == 2
                && let c::Tm::Nat { n } = args[1]
                && let Ok(v) = n.parse::<u128>() =>
        {
            let (a, o) = offset_form(args[0]);
            match o.checked_add(v) {
                Some(o) => (a, o),
                None => (t.clone(), 0),
            }
        }
        _ => (t.clone(), 0),
    }
}

fn numeral(n: u128) -> c::Tm {
    c::Tm::Nat { n: n.to_string() }
}

/// A fact `from + a <= to + b` and its proof, atoms by index.
struct Offset {
    from: usize,
    to: usize,
    a: u128,
    b: u128,
    proof: c::Tm,
}

/// `x <= y` on `Nat` by offset (difference) constraints (`logic.int`):
/// each fact `s <= t` or `s = t` in scope, each atom's bound from its
/// snapshot type (`PSigma.snd`) and `0 <= x` is an edge between the atoms
/// of its sides, weighted by their offsets; a shortest path from `x`'s
/// atom to `y`'s that is short enough proves the goal, composed by the
/// prelude's `Nat.le_chain` and moved to the goal's offsets by
/// `Nat.le_shift`. The proof is checked before it is proposed.
fn linear_le(
    k: &c::kernel::Kernel<'_>,
    l: &[(String, c::LogicalTy)],
    x: &c::Tm,
    y: &c::Tm,
) -> Option<c::Tm> {
    let (gx, p) = offset_form(x);
    let (gz, q) = offset_form(y);
    let mut atoms: Vec<c::Tm> = vec![c::Tm::Nat { n: "0".into() }];
    fn atom(t: c::Tm, atoms: &mut Vec<c::Tm>) -> Option<usize> {
        if let Some(i) = atoms.iter().position(|a| *a == t) {
            return Some(i);
        }
        if atoms.len() >= LINEAR_ATOMS {
            return None;
        }
        atoms.push(t);
        Some(atoms.len() - 1)
    }
    let src = atom(gx.clone(), &mut atoms)?;
    let dst = atom(gz.clone(), &mut atoms)?;
    let mut edges: Vec<Offset> = vec![];
    fn add(edges: &mut Vec<Offset>, s: &c::Tm, t: &c::Tm, proof: c::Tm, atoms: &mut Vec<c::Tm>) {
        let ((u, a), (v, b)) = (offset_form(s), offset_form(t));
        if let (Some(from), Some(to)) = (atom(u, atoms), atom(v, atoms)) {
            edges.push(Offset {
                from,
                to,
                a,
                b,
                proof,
            });
        }
    }
    for (h, prop) in facts(l) {
        match spine(&prop) {
            Some(("Nat.le", _, args)) if args.len() == 2 => {
                add(&mut edges, args[0], args[1], h.clone(), &mut atoms);
            }
            Some(("Eq", _, args)) if args.len() == 3 && *args[0] == konst("Nat") => {
                let (s, t) = (args[1].clone(), args[2].clone());
                let le = apps(konst("Nat.le_of_eq'"), [s.clone(), t.clone(), h.clone()]);
                let ge = apps(konst("Nat.ge_of_eq'"), [s.clone(), t.clone(), h]);
                add(&mut edges, &s, &t, le, &mut atoms);
                add(&mut edges, &t, &s, ge, &mut atoms);
            }
            _ => {}
        }
    }
    // Each atom is at least `0`, and an integer snapshot's value is at most
    // its bound (`PSigma.snd`).
    let mut i = 1;
    while i < atoms.len() {
        let a = atoms[i].clone();
        edges.push(Offset {
            from: 0,
            to: i,
            a: 0,
            b: 0,
            proof: apps(konst("Nat.zero_le'"), [a.clone()]),
        });
        if let Some(("PSigma.fst", levels, args)) = spine(&a)
            && let [ty, fam, r] = args.as_slice()
            && let c::Tm::Lam { body, .. } = fam
            && let Some(("Nat.le", _, le)) = spine(body)
            && let [c::Tm::Bound { i: 0 }, c::Tm::Nat { n }] = le.as_slice()
            && let Ok(bound) = n.parse::<u128>()
        {
            let snd = apps(
                c::kernel::c("PSigma.snd", levels),
                [(*ty).clone(), (*fam).clone(), (*r).clone()],
            );
            edges.push(Offset {
                from: i,
                to: 0,
                a: 0,
                b: bound,
                proof: snd,
            });
        }
        // `to_nat(a - b) + b = a` where `b <= a`
        // (`Int.toNat_subNatNat_add`).
        if let Some(("Int.toNat", _, args)) = spine(&a)
            && let [d, h0] = args.as_slice()
            && let Some(("Int.subNatNat", _, ab)) = spine(d)
            && let [m, s] = ab.as_slice()
            && let Some(h) = order(k, l, s, m, ORDER_DEPTH)
        {
            let sum = apps(konst("Nat.add"), [a.clone(), (*s).clone()]);
            let eq = apps(
                konst("Int.toNat_subNatNat_add"),
                [(*m).clone(), (*s).clone(), (*h0).clone(), h],
            );
            let le = apps(
                konst("Nat.le_of_eq'"),
                [sum.clone(), (*m).clone(), eq.clone()],
            );
            let ge = apps(konst("Nat.ge_of_eq'"), [sum.clone(), (*m).clone(), eq]);
            add(&mut edges, &sum, m, le, &mut atoms);
            add(&mut edges, m, &sum, ge, &mut atoms);
        }
        i += 1;
    }
    // Bellman-Ford from `src`: `dist[v]` the least `b - a` of a path.
    let n = atoms.len();
    let mut dist: Vec<Option<i128>> = vec![None; n];
    let mut pred: Vec<Option<usize>> = vec![None; n];
    dist[src] = Some(0);
    for _ in 0..n {
        let mut changed = false;
        for (j, e) in edges.iter().enumerate() {
            let Some(d) = dist[e.from] else { continue };
            let w = e.b as i128 - e.a as i128;
            if dist[e.to].is_none_or(|old| d + w < old) && e.to != src {
                dist[e.to] = Some(d + w);
                pred[e.to] = Some(j);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let goal = c::LogicalTy::Ty {
        r#type: apps(konst("Nat.le"), [x.clone(), y.clone()]),
    };
    // The path's edges, `src` to `dst`.
    let mut path = vec![];
    let mut at = dst;
    while at != src {
        let j = pred[at]?;
        path.push(j);
        at = edges[j].from;
        if path.len() > n {
            return None;
        }
    }
    path.reverse();
    let d = dist[dst]?;
    if d > q as i128 - p as i128 {
        return None;
    }
    // `src + a <= cur + b`, composed edge by edge.
    let mut acc: Option<(u128, u128, c::Tm)> = None;
    let mut cur = src;
    for j in path {
        let e = &edges[j];
        if let Some((a, b, proof)) = acc {
            let proof = apps(
                konst("Nat.le_chain"),
                [
                    gx.clone(),
                    atoms[cur].clone(),
                    atoms[e.to].clone(),
                    numeral(a),
                    numeral(b),
                    numeral(e.a),
                    numeral(e.b),
                    proof,
                    e.proof.clone(),
                ],
            );
            acc = Some((a.checked_add(e.a)?, e.b.checked_add(b)?, proof));
        } else {
            acc = Some((e.a, e.b, e.proof.clone()));
        }
        cur = e.to;
    }
    let (a, b, proof) = acc.unwrap_or((0, 0, apps(konst("Nat.le.refl"), [gx.clone()])));
    let side = apps(
        konst("Nat.le"),
        [numeral(p.checked_add(b)?), numeral(a.checked_add(q)?)],
    );
    let side = compute(&side)?;
    let proof = apps(
        konst("Nat.le_shift"),
        [
            gx,
            gz,
            numeral(a),
            numeral(b),
            numeral(p),
            numeral(q),
            proof,
            side,
        ],
    );
    k.has_type(l, &proof, &goal).then_some(proof)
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
            let (x, y) = (format!("$case{}", l.len()), format!("$fact{}", l.len()));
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

/// Any goal from facts `n : P -> False` and `p : P` both in scope (the
/// negation of a comparison its decider refuted, and the comparison).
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
