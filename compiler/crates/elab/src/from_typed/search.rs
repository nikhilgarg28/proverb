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
    l.iter()
        .rev()
        .find(|(_, b)| matches!(b, c::LogicalTy::Ty { .. }) && k.conv(l, b, a))
        .map(|(x, _)| c::Tm::Var { x: x.clone() })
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
    if let Some(t) = fact(k, l, a)
        .or_else(|| reflect(k, l, goal))
        .or_else(|| bool_branch(k, l, goal))
        .or_else(|| double_negation(k, l, goal))
        .or_else(|| rewrite(k, l, goal))
        .or_else(|| congruence(k, l, goal))
        .or_else(|| refine(k, l, goal))
        .or_else(|| complete(k, l, goal))
        .or_else(|| intro(k, l, goal))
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
        ("Nat.le", [x, y]) => order(k, l, x, y, ORDER_DEPTH),
        ("And", [p, q]) => {
            let part = |t: &c::Tm| derive(k, l, &c::LogicalTy::Ty { r#type: t.clone() });
            Some(apps(
                konst("And.intro"),
                [(*p).clone(), (*q).clone(), part(p)?, part(q)?],
            ))
        }
        _ => None,
    }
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
/// `depth` facts. Each candidate's type is converted to the goal before it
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
    for (h, t) in l.iter().rev() {
        let c::LogicalTy::Ty { r#type } = t else {
            continue;
        };
        let Some(("Nat.le", _, args)) = spine(r#type) else {
            continue;
        };
        let [lo, m] = args.as_slice() else {
            continue;
        };
        let h = c::Tm::Var { x: h.clone() };
        if k.conv(l, t, &nat_le(x, m)) {
            steps.push(((*m).clone(), h));
        } else if let Some(("Nat.succ", _, s)) = spine(lo)
            && let [lo] = s.as_slice()
            && k.conv(l, &nat_le(lo, m), &nat_le(x, m))
        {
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
    if **body == konst("False") || loose_bound(body, 0) {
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
    let proof = derive(
        k,
        &inner,
        &c::LogicalTy::Ty {
            r#type: (**body).clone(),
        },
    )?;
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
        if levels != [1] || v.any_var(&|y| y == x) || !goal.any_var(&|y| y == x) {
            continue;
        }
        let at = goal.subst(&[(x.clone(), (*v).clone())]);
        // Along a closed value, any derivation of the closed goal; along
        // one that names other variables (a variant's payload), only
        // reflexivity, so rewriting never chains through facts.
        let p = if closed(v) && closed(&at) {
            derive(k, l, &c::LogicalTy::Ty { r#type: at })
        } else {
            reflexivity(k, l, &at).or_else(|| trivial(k, l, &at))
        };
        let Some(p) = p else {
            continue;
        };
        let Some(body) = abstract_var(goal, x, 1) else {
            continue;
        };
        let var = c::Tm::Var { x: x.clone() };
        let h = c::Tm::Var { x: h.clone() };
        return Some(transport(ty, &var, v, &h, body, p));
    }
    None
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
    Some(match t {
        c::Tm::Var { x: y } if y == x => c::Tm::Bound { i: depth },
        c::Tm::Var { .. } | c::Tm::Const { .. } | c::Tm::Nat { .. } | c::Tm::Sort { .. } => {
            t.clone()
        }
        c::Tm::Bound { .. } => t.clone(),
        c::Tm::App { f, a } => {
            c::kernel::app(abstract_var(f, x, depth)?, abstract_var(a, x, depth)?)
        }
        c::Tm::Lam { domain, body } => c::Tm::Lam {
            domain: Box::new(abstract_var(domain, x, depth)?),
            body: Box::new(abstract_var(body, x, depth + 1)?),
        },
        c::Tm::Pi { domain, body } => c::Tm::Pi {
            domain: Box::new(abstract_var(domain, x, depth)?),
            body: Box::new(abstract_var(body, x, depth + 1)?),
        },
        c::Tm::Model { t, r } => c::Tm::Model {
            t: Box::new(abstract_var(t, x, depth)?),
            r: Box::new(abstract_var(r, x, depth)?),
        },
        c::Tm::LetE { ty, value, body } => c::Tm::LetE {
            ty: Box::new(abstract_var(ty, x, depth)?),
            value: Box::new(abstract_var(value, x, depth)?),
            body: Box::new(abstract_var(body, x, depth + 1)?),
        },
        c::Tm::Field { t, f } => c::Tm::Field {
            t: Box::new(abstract_var(t, x, depth)?),
            f: f.clone(),
        },
        c::Tm::SetField { t, f, v } => c::Tm::SetField {
            t: Box::new(abstract_var(t, x, depth)?),
            f: f.clone(),
            v: Box::new(abstract_var(v, x, depth)?),
        },
        c::Tm::Record { s, values } => c::Tm::Record {
            s: s.clone(),
            values: abstract_all(values, x, depth)?,
        },
        c::Tm::Variant { s, v, values } => c::Tm::Variant {
            s: s.clone(),
            v: v.clone(),
            values: abstract_all(values, x, depth)?,
        },
        c::Tm::IsBool { t, value } => c::Tm::IsBool {
            t: Box::new(abstract_var(t, x, depth)?),
            value: *value,
        },
        c::Tm::Cases { s, t, r, arms } => c::Tm::Cases {
            s: s.clone(),
            t: Box::new(abstract_var(t, x, depth)?),
            r: Box::new(abstract_var(r, x, depth)?),
            arms: abstract_all(arms, x, depth)?,
        },
        c::Tm::ShapeTy { .. } | c::Tm::Unrepresented { .. } => t.clone(),
        _ => return None,
    })
}

fn abstract_all(ts: &[c::Tm], x: &str, depth: u32) -> Option<Vec<c::Tm>> {
    ts.iter().map(|t| abstract_var(t, x, depth)).collect()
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
