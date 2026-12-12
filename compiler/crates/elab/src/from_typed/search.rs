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
use proverb_core::chapter13::tree::apps;
use proverb_store::terms::Store;

// The kernel's questions, asked of trees: each term is put in the store
// first, and the context `l` is the store's as the checker gave it.

/// The proposition `t`, as a logical type of the store.
pub(super) fn prop(st: &mut Store, t: &c::TmTree) -> c::LogicalTy {
    c::LogicalTy::Ty {
        r#type: c::tree::id(st, t),
    }
}

/// The proposition of `a`, as a tree, where `a` is one.
pub(super) fn prop_of(st: &Store, a: &c::LogicalTy) -> Option<c::TmTree> {
    match a {
        c::LogicalTy::Ty { r#type } => Some(c::tree::tree(st, *r#type)),
        _ => None,
    }
}

/// `L |- t : a`.
pub(super) fn has_type(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    a: &c::LogicalTy,
) -> bool {
    let t = c::tree::id(st, t);
    k.has_type(st, l, &t, a)
}

/// `t` and `u` convert under `l`.
pub(super) fn same(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    u: &c::TmTree,
) -> bool {
    if t == u {
        return true;
    }
    let (t, u) = (c::tree::id(st, t), c::tree::id(st, u));
    k.same(st, l, &t, &u)
}

/// The first of `candidates` that converts to `t` under `l`.
pub(super) fn first_same(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    candidates: &[&c::TmTree],
) -> Option<usize> {
    let t = c::tree::id(st, t);
    let ids: Vec<c::Tm> = candidates.iter().map(|u| c::tree::id(st, u)).collect();
    let refs: Vec<&c::Tm> = ids.iter().collect();
    k.first_same(st, l, &t, &refs)
}

/// `t` with its head reduced under `l`, where it reduces.
pub(super) fn reduce_head(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<c::TmTree> {
    let t = c::tree::id(st, t);
    k.reduce_head(st, l, &t).map(|r| c::tree::tree(st, r))
}

/// [`derive`] at the proposition `t`.
fn derive_t(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<c::TmTree> {
    let a = prop(st, t);
    derive(k, st, l, &a)
}

/// [`fact`] at the proposition `t`.
fn fact_t(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<c::TmTree> {
    let a = prop(st, t);
    fact(k, st, l, &a)
}

/// [`solve`] at the proposition `t`.
fn solve_t(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<c::TmTree> {
    let a = prop(st, t);
    solve(k, st, l, &a)
}

pub struct FactSearch;

impl c::check::Search for FactSearch {
    fn solve(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Option<c::Tm> {
        let p = solve(k, st, l, a)?;
        Some(c::tree::id(st, &p))
    }

    fn complete(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        t: &c::Tm,
        a: &c::LogicalTy,
    ) -> Option<Vec<(u32, c::Tm)>> {
        let t = c::tree::tree(st, *t);
        let fills = complete_holes(k, st, l, &t, a)?;
        Some(
            fills
                .into_iter()
                .map(|(i, f)| (i, c::tree::id(st, &f)))
                .collect(),
        )
    }

    fn why(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Option<String> {
        closed_reason(k, st, l, a)
    }
}

/// Why a goal is not proved, where a closed logic fn explains it
/// (`logic.unfold.diagnostic`): an unfolding equation in scope that no
/// rewrite uses, else the first closed fn the goal applies. Each names
/// the remedy that stays local: the rewrite that opens one application.
fn closed_reason(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<String> {
    let sealed = |n: &str| k.program.sealed.iter().any(|x| x == n);
    let shown = |n: &str| n.rsplit("::").next().unwrap_or(n).to_string();
    let rewritten: Vec<c::TmTree> = active_rewrites(st, l).into_iter().map(|r| r.0).collect();
    // an equation `f(..) === f.open(..)` no rewrite uses
    for (x, t) in l {
        if x.starts_with("$rewrite") {
            continue;
        }
        let Some(t) = prop_of(st, t) else { continue };
        let Some(("Eq", _, args)) = spine(&t) else {
            continue;
        };
        let [_, lhs, rhs] = args[..] else { continue };
        for (call, open) in [(lhs, rhs), (rhs, lhs)] {
            if let (Some((f, _, _)), Some((g, _, _))) = (spine(call), spine(open))
                && g.strip_suffix(".open") == Some(f)
                && !rewritten.contains(call)
            {
                let f = shown(f);
                return Some(format!(
                    "An equation `{f}(..) === unfold!({f}(..))` opens nothing by itself. Write `rewrite {f}(..) => unfold!({f}(..));` before this point to compare through `{f}`'s body."
                ));
            }
        }
    }
    // a closed fn the goal applies, else one a fact applies
    let mut apps = vec![];
    if let Some(goal) = prop_of(st, a) {
        closed_apps(&goal, &sealed, &mut apps);
    }
    let in_goal = !apps.is_empty();
    if !in_goal {
        for (x, t) in l {
            if !x.starts_with('$')
                && let Some(t) = prop_of(st, t)
            {
                closed_apps(&t, &sealed, &mut apps);
            }
        }
    }
    let f = shown(apps.first()?);
    let what = if in_goal {
        "what is needed here"
    } else {
        "a fact in scope"
    };
    Some(format!(
        "`{f}` is closed to proof search, and {what} applies it. Write `rewrite {f}(..) => unfold!({f}(..));` before this point to open that application, or use a lemma about `{f}`."
    ))
}

/// The closed logic fns `t` applies, outermost first.
fn closed_apps(t: &c::TmTree, sealed: &dyn Fn(&str) -> bool, out: &mut Vec<String>) {
    if let Some((f, _, args)) = spine(t) {
        if sealed(f) && !out.iter().any(|g| g == f) {
            out.push(f.to_string());
        }
        for a in args {
            closed_apps(a, sealed, out);
        }
    } else if let c::TmTree::App { f, a } = t {
        closed_apps(f, sealed, out);
        closed_apps(a, sealed, out);
    } else if let c::TmTree::Pi { domain, body } | c::TmTree::Lam { domain, body } = t {
        closed_apps(domain, sealed, out);
        closed_apps(body, sealed, out);
    }
}

/// A term for each hole of `t`, written where a term of type `a` is
/// wanted. A call written at its type (`let x: T = f(..); x`) whose
/// logical arguments are holes finds them by matching `T` with the type
/// wanted (first-order, no unfolding); each proof hole, written at its
/// goal outside any binder, is then the search's at that goal.
pub(super) fn complete_holes(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    a: &c::LogicalTy,
) -> Option<Vec<(u32, c::TmTree)>> {
    k.sealing(|| complete_holes_sealed(k, st, l, t, a))
}

fn complete_holes_sealed(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    a: &c::LogicalTy,
) -> Option<Vec<(u32, c::TmTree)>> {
    let mut fills: Vec<(u32, c::TmTree)> = vec![];
    let want = prop_of(st, a);
    if let (c::TmTree::LetE { ty, value, body }, Some(want)) = (t, &want)
        && **body == (c::TmTree::Bound { i: 0 })
        && !matches!(**value, c::TmTree::Hole { .. })
    {
        let name = |id: u32| format!("?hole{id}");
        let metas: Vec<u32> = ty.holes().into_iter().map(|(i, _)| i).collect();
        let as_vars: Vec<(u32, c::TmTree)> = metas
            .iter()
            .map(|i| (*i, c::TmTree::Var { x: name(*i) }))
            .collect();
        let pattern = ty.fill(&as_vars);
        let mut solved: Vec<(String, Option<c::TmTree>)> =
            metas.iter().map(|i| (name(*i), None)).collect();
        super::logic::first_order_match(&pattern, want, &mut solved);
        for (i, (_, v)) in metas.iter().zip(solved) {
            fills.push((*i, v?));
        }
    }
    proofs(k, st, l, t, 0, &mut fills)?;
    t.holes()
        .iter()
        .all(|(i, _)| fills.iter().any(|(j, _)| j == i))
        .then_some(fills)
}

/// The proof holes of `t` under `depth` binders, each solved at its goal
/// with the holes `fills` already has filled in.
fn proofs(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    depth: u32,
    fills: &mut Vec<(u32, c::TmTree)>,
) -> Option<()> {
    match t {
        c::TmTree::LetE { ty, value, body }
            if matches!(**value, c::TmTree::Hole { .. })
                && **body == (c::TmTree::Bound { i: 0 }) =>
        {
            let c::TmTree::Hole { id } = **value else {
                return None;
            };
            if depth > 0 || fills.iter().any(|(j, _)| *j == id) {
                return (depth == 0).then_some(());
            }
            let goal = ty.fill(fills);
            proofs(k, st, l, &goal, depth, fills)?;
            let goal = goal.fill(fills);
            if !goal.holes().is_empty() {
                return None;
            }
            let goal = prop(st, &goal);
            // what the search proposes is checked before it is taken
            let p = solve(k, st, l, &goal)?;
            if !has_type(k, st, l, &p, &goal) {
                return None;
            }
            fills.push((id, p));
            Some(())
        }
        c::TmTree::App { f, a } => {
            proofs(k, st, l, f, depth, fills)?;
            proofs(k, st, l, a, depth, fills)
        }
        c::TmTree::LetE { ty, value, body } => {
            proofs(k, st, l, ty, depth, fills)?;
            proofs(k, st, l, value, depth, fills)?;
            proofs(k, st, l, body, depth + 1, fills)
        }
        c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
            proofs(k, st, l, domain, depth, fills)?;
            proofs(k, st, l, body, depth + 1, fills)
        }
        _ => Some(()),
    }
}

/// The newest fact in `l` whose type converts to `a`.
fn fact(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::TmTree> {
    let Some(goal) = &prop_of(st, a) else {
        return l
            .iter()
            .rev()
            .find(|(_, b)| matches!(b, c::LogicalTy::Ty { .. }) && k.conv(st, l, b, a))
            .map(|(x, _)| c::TmTree::Var { x: x.clone() });
    };
    // The facts in scope, newest first, then the parts of conjunctions,
    // compared with the goal in one pass of the kernel.
    let parts: Vec<(c::TmTree, c::TmTree)> = facts(st, l)
        .into_iter()
        .filter(|(p, _)| !matches!(p, c::TmTree::Var { .. }))
        .collect();
    // the facts' own propositions by their ids, with no tree made
    let mut proofs: Vec<c::TmTree> = vec![];
    let mut props: Vec<c::Tm> = vec![];
    for (x, b) in l.iter().rev() {
        if let c::LogicalTy::Ty { r#type } = b {
            proofs.push(c::TmTree::Var { x: x.clone() });
            props.push(*r#type);
        }
    }
    for (p, b) in &parts {
        proofs.push(p.clone());
        props.push(c::tree::id(st, b));
    }
    let goal = c::tree::id(st, goal);
    let refs: Vec<&c::Tm> = props.iter().collect();
    let i = k.first_same(st, l, &goal, &refs)?;
    Some(proofs.swap_remove(i))
}

/// [`facts`], for the `linear` procedure.
pub(super) fn facts_in_scope(
    st: &Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<(c::TmTree, c::TmTree)> {
    facts(st, l)
}

/// [`order`] at its usual depth, for the `linear` procedure.
pub(super) fn order_le(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    x: &c::TmTree,
    y: &c::TmTree,
) -> Option<c::TmTree> {
    order(k, st, l, x, y, ORDER_DEPTH)
}

/// The facts in scope with the parts of each conjunction, as proofs and
/// their propositions: `h`, and for `h : And p q` also `And.left` and
/// `And.right` of it, a few levels deep.
fn facts(st: &Store, l: &[(String, c::LogicalTy)]) -> Vec<(c::TmTree, c::TmTree)> {
    fn split(p: c::TmTree, t: c::TmTree, depth: u32, out: &mut Vec<(c::TmTree, c::TmTree)>) {
        // A fact under a `let` is its body at the value.
        let t = match t {
            c::TmTree::LetE { value, body, .. } => super::holes::instantiate(&body, &value),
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
        // `b` known `true` (or `false`) is also the equation `b === true`,
        // which it is in the kernel: so the halves of a `<==>` about `b`
        // apply to it.
        if let c::TmTree::IsBool { t: b, value } = &t {
            let v = konst(if *value { "Bool.true" } else { "Bool.false" });
            out.push((p.clone(), c::tree::eq(c::tree::bool_ty(), (**b).clone(), v)));
        }
        // A decided comparison at `true` is also the comparison, by its
        // decider's `sound` lemma.
        if let c::TmTree::IsBool { t: d, value: true } = &t
            && let Some((name, _, args)) = spine(d)
            && let &[x, y] = args.as_slice()
        {
            let prop = match name {
                "Nat.ble" => Some(apps(konst("Nat.le"), [x.clone(), y.clone()])),
                "Int.ble" => Some(apps(konst("Int.le"), [x.clone(), y.clone()])),
                "Int.blt" => Some(apps(konst("Int.lt"), [x.clone(), y.clone()])),
                "Nat.beq" => Some(c::tree::eq(konst("Nat"), x.clone(), y.clone())),
                "Int.beq" => Some(c::tree::eq(konst("Int"), x.clone(), y.clone())),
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
        if let c::TmTree::IsBool { t: d, value: false } = &t
            && let Some((name, _, args)) = spine(d)
            && let &[x, y] = args.as_slice()
        {
            let prop = match name {
                "Nat.ble" => Some(apps(konst("Nat.le"), [x.clone(), y.clone()])),
                "Int.ble" => Some(apps(konst("Int.le"), [x.clone(), y.clone()])),
                "Int.blt" => Some(apps(konst("Int.lt"), [x.clone(), y.clone()])),
                "Nat.beq" => Some(c::tree::eq(konst("Nat"), x.clone(), y.clone())),
                "Int.beq" => Some(c::tree::eq(konst("Int"), x.clone(), y.clone())),
                _ => None,
            };
            if let Some(prop) = prop {
                let ne = apps(
                    konst(&format!("{name}.refute")),
                    [x.clone(), y.clone(), p.clone()],
                );
                if name == "Nat.beq" && matches!(y, c::TmTree::Nat { n } if n == "0") {
                    out.push((
                        apps(konst("Nat.pos_of_ne_zero'"), [x.clone(), ne.clone()]),
                        apps(
                            konst("Nat.le"),
                            [c::TmTree::Nat { n: "1".into() }, x.clone()],
                        ),
                    ));
                }
                let not = c::TmTree::Pi {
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
    let defs = definitions(st, l);
    let mut out = vec![];
    for (h, b) in l.iter().rev() {
        if let Some(r#type) = &prop_of(st, b) {
            split(
                c::TmTree::Var { x: h.clone() },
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
fn definitions(st: &Store, l: &[(String, c::LogicalTy)]) -> Vec<(String, c::TmTree)> {
    let mut out: Vec<(String, c::TmTree)> = vec![];
    for (x, a) in l {
        if let c::LogicalTy::Defined { r#type, value } = a
            && match r#type.shape().map(|s| c::tree::shape_tree(st, s)) {
                Some(c::ShapeTree::Scalar { r#type }) => *r#type == c::tree::bool_ty(),
                Some(c::ShapeTree::Record { .. }) => true,
                _ => false,
            }
        {
            let value = read_through(&out, &c::tree::tree(st, *value));
            out.push((x.clone(), value));
        }
    }
    out
}

/// `t` with the variables `defs` defines replaced by their values.
fn read_through(defs: &[(String, c::TmTree)], t: &c::TmTree) -> c::TmTree {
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
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    use super::holes::shift;
    let Some(("Bool.rec", [1], args)) = spine(goal) else {
        return None;
    };
    let [m, f, t, d, e] = args.as_slice() else {
        return None;
    };
    let refl = apps(
        c::tree::c("Eq.refl", &[1]),
        [c::tree::bool_ty(), (*d).clone()],
    );
    if **e != refl || closed_bool(d) {
        return None;
    }
    let bool_ty = c::tree::bool_ty;
    let rec = |m: c::TmTree, f: c::TmTree, t: c::TmTree, x: c::TmTree, e: c::TmTree| {
        apps(c::tree::c("Bool.rec", &[1]), [m, f, t, x, e])
    };
    // `fun x: Bool => (e: d = x) -> Bool.rec M F T x e`
    let motive = c::TmTree::Lam {
        domain: Box::new(bool_ty()),
        body: Box::new(c::TmTree::Pi {
            domain: Box::new(c::tree::eq(
                bool_ty(),
                shift(d, 1),
                c::TmTree::Bound { i: 0 },
            )),
            body: Box::new(rec(
                shift(m, 2),
                shift(f, 2),
                shift(t, 2),
                c::TmTree::Bound { i: 1 },
                c::TmTree::Bound { i: 0 },
            )),
        }),
    };
    let case = |st: &mut Store, v: bool| -> Option<c::TmTree> {
        let is = c::tree::eq(bool_ty(), (*d).clone(), bool_const(v));
        // `(e: d = v) -> Bool.rec M F T v e`
        let branch = c::TmTree::Pi {
            domain: Box::new(is.clone()),
            body: Box::new(rec(
                shift(m, 1),
                shift(f, 1),
                shift(t, 1),
                bool_const(v),
                c::TmTree::Bound { i: 0 },
            )),
        };
        let no = c::TmTree::Pi {
            domain: Box::new(is.clone()),
            body: Box::new(konst("False")),
        };
        if let Some(p) = solve_t(k, st, l, &no) {
            let c::TmTree::Pi { body, .. } = &branch else {
                unreachable!()
            };
            return Some(c::TmTree::Lam {
                domain: Box::new(is.clone()),
                body: Box::new(apps(
                    c::tree::c("False.elim", &[0]),
                    [
                        (**body).clone(),
                        c::tree::app(shift(&p, 1), c::TmTree::Bound { i: 0 }),
                    ],
                )),
            });
        }
        solve_t(k, st, l, &branch)
    };
    let (no, yes) = (case(st, false)?, case(st, true)?);
    Some(apps(
        c::tree::c("Bool.rec", &[0]),
        [motive, no, yes, (*d).clone(), refl],
    ))
}

/// `Bool.true` or `Bool.false`.
fn closed_bool(t: &c::TmTree) -> bool {
    *t == bool_const(true) || *t == bool_const(false)
}

/// `False` from a decided fact `t = b` on `Bool` whose opposite `t = !b`
/// the search proves without it, by the prelude's `Bool.eq_true.ne` or
/// `Bool.eq_false.ne`: an `if`'s else under a condition the arm's facts
/// decide the other way.
fn contradiction(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    if *goal != konst("False") {
        return None;
    }
    decided_both_ways(k, st, l, false)
}

/// `False` from a `bool` fact `t = v` and a proof of `t = !v`: by
/// reflexivity, or (unless `direct`) by rewriting along a fact.
fn decided_both_ways(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    direct: bool,
) -> Option<c::TmTree> {
    let known = facts(st, l);
    for (h, b) in known.iter().cloned() {
        let (t, value) = match &b {
            c::TmTree::IsBool { t, value } => ((**t).clone(), *value),
            _ => match spine(&b) {
                Some(("Eq", [1], args)) if args.len() == 3 && *args[0] == konst("Bool") => {
                    match args[2] {
                        c::TmTree::Const { name, .. } if name == "Bool.true" => {
                            ((*args[1]).clone(), true)
                        }
                        c::TmTree::Const { name, .. } if name == "Bool.false" => {
                            ((*args[1]).clone(), false)
                        }
                        _ => continue,
                    }
                }
                _ => continue,
            },
        };
        let other = c::tree::eq(konst("Bool"), t.clone(), bool_const(!value));
        // A fact in scope as written, or by rewriting alone, so the search
        // does not chain through facts.
        let stated = known
            .iter()
            .find(|(_, u)| *u == other)
            .map(|(q, _)| q.clone());
        let p = stated.or_else(|| reflexivity(k, st, l, &other));
        let Some(p) = p.or_else(|| (!direct).then(|| rewrite(k, st, l, &other)).flatten()) else {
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
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let ("Eq", levels, args) = spine(goal)? else {
        return None;
    };
    let [_, a, b] = args.as_slice() else {
        return None;
    };
    if levels != [1] {
        return None;
    }
    equations(st, l)
        .into_iter()
        .find(|(_, t, v, _)| same(k, st, l, t, a) && same(k, st, l, v, b))
        .map(|(_, _, _, p)| p)
}

/// Reflexivity: an equation whose sides are the same up to conversion.
fn reflexivity(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let ("Eq", levels, args) = spine(goal)? else {
        return None;
    };
    let [ty, x, _] = args.as_slice() else {
        return None;
    };
    if levels != [1] {
        return None;
    }
    let refl = prop(st, &c::tree::eq((*ty).clone(), (*x).clone(), (*x).clone()));
    let a = prop(st, goal);
    k.conv(st, l, &a, &refl)
        .then(|| apps(c::tree::c("Eq.refl", &[1]), [(*ty).clone(), (*x).clone()]))
}

/// The equation of an opening, `f(xs) = unfold!(f(xs))`: the fn's theorem
/// `f.unfold` at the call's arguments (`logic.unfold`). The right side
/// names the fn's opened form `f.open`, or for a fn with a measure its
/// functional `f.body` (`logic.fn.total`).
fn opening(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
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
        c::tree::c(&super::fuel::unfold_name(f), &[]),
        xs.into_iter().cloned(),
    );
    let a = prop(st, goal);
    has_type(k, st, l, &proof, &a).then_some(proof)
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
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::TmTree> {
    k.sealing(|| solve_sealed(k, st, l, a))
}

fn solve_sealed(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::TmTree> {
    // A field of a record value written out is that value (iota, no
    // unfolding): a tuple result's parts read where the result is known.
    // A goal is read through the definitions of the variables it names.
    let defs = definitions(st, l);
    let goal = prop_of(st, a).map(|g| {
        let g = if defs.is_empty() {
            g
        } else {
            read_through(&defs, &g)
        };
        if has_record_field(&g) {
            record_fields(&g)
        } else {
            g
        }
    });
    let read;
    let a = match &goal {
        Some(g) if prop_of(st, a).as_ref() != Some(g) => {
            read = prop(st, g);
            &read
        }
        _ => a,
    };
    // The library's `pow(2, n)` is the prelude's `pow2(n)`, which Core's
    // shifts state and `linear` computes at numerals: the goal and the
    // facts are read at `pow2`, moved along the theorem elaboration
    // proves from `pow`'s equations (`from_typed::pow2_lemma`).
    let eqs = pow2_equations(k, st, l, a);
    if !eqs.is_empty()
        && let Some(p) = along(k, st, l, a, &eqs, "$pow2")
    {
        return Some(p);
    }
    // The equation `unfold!` states is proved by the fn's own, before the
    // opened form it names is read as the body.
    if let Some(g) = &goal
        && let Some(p) = opening(k, st, l, g)
    {
        return Some(p);
    }
    // Stated openings in scope (`logic.rewrite.compare`): a goal naming a
    // stated application is the goal at its opened form, proved by the
    // other procedures and moved back along the stated equation (the
    // call itself stays sealed: nothing converts it to its body).
    let os = active_rewrites(st, l);
    // a fact naming a stated application is also known at its opened
    // form, moved along the stated equation (let-bound in the proof)
    let mut opened: Vec<(String, c::TmTree, c::TmTree)> = vec![];
    for (x, t) in l {
        if os.is_empty() || x.starts_with("$opened") {
            continue;
        }
        let name = format!("$opened{x}");
        if l.iter().any(|(y, _)| *y == name) {
            continue;
        }
        let Some(f) = prop_of(st, t) else { continue };
        if x.starts_with("$rewrite") {
            continue;
        }
        let mut cur = resolved(k, st, l, &f);
        let mut pf = c::TmTree::Var { x: x.clone() };
        let mut changed = false;
        for (call, open, ty, h, along) in &os {
            if !occurs(call, &cur) {
                continue;
            }
            let Some(body) = abstract_outside_proofs(&cur, call, 1) else {
                continue;
            };
            let Some(at) = abstract_outside_proofs(&cur, call, 0) else {
                continue;
            };
            if at == cur {
                continue;
            }
            pf = if *along {
                forward(ty, call, open, h, body, pf)
            } else {
                transport(ty, open, call, h, body, pf)
            };
            cur = super::holes::instantiate(&at, open);
            changed = true;
        }
        if changed {
            opened.push((name, cur, pf));
        }
    }
    if !opened.is_empty() {
        let mut inner = l.to_vec();
        for (x, f, _) in &opened {
            inner.push((x.clone(), prop(st, f)));
        }
        if let Some(mut p) = solve_sealed(k, st, &inner, a) {
            for (x, f, pf) in opened.into_iter().rev() {
                p = c::TmTree::LetE {
                    ty: Box::new(f),
                    value: Box::new(pf),
                    body: Box::new(abstract_var(&p, &x, 0)?),
                };
            }
            return Some(p);
        }
    }
    if !os.is_empty()
        && let Some(g) = prop_of(st, a)
    {
        let g = resolved(k, st, l, &g);
        let outside = |c: &c::TmTree| abstract_outside_proofs(&g, c, 0).is_some_and(|a| a != g);
        if let Some((call, open, ty, h, along)) = os.iter().find(|(c, ..)| outside(c)) {
            let body = abstract_outside_proofs(&g, call, 1)?;
            let at = super::holes::instantiate(&abstract_outside_proofs(&g, call, 0)?, open);
            let at = prop(st, &at);
            let p = solve_sealed(k, st, l, &at)?;
            let r = if *along {
                transport(ty, call, open, h, body, p)
            } else {
                forward(ty, open, call, h, body, p)
            };
            return Some(r);
        }
    }
    let (revealed_l, revealed_a);
    let (l, a) = if mentions_open_ty(st, a) || l.iter().any(|(_, t)| mentions_open_ty(st, t)) {
        revealed_l = l
            .iter()
            .map(|(x, t)| (x.clone(), reveal_ty(k, st, l, t)))
            .collect::<Vec<_>>();
        revealed_a = reveal_ty(k, st, l, a);
        (&revealed_l[..], &revealed_a)
    } else {
        (l, a)
    };
    let goal = prop_of(st, a);
    // the length of an array's contents is its type's (RFC 0031): a
    // goal naming it is the goal at the length
    // (else the goal as written, which a fact may prove verbatim)
    if let Some(r#type) = &goal
        && let Some(Ok(p)) = super::arrays::at_lengths(k, st, l, r#type, &mut |st, g| {
            solve_t(k, st, l, &g).ok_or(())
        })
    {
        return Some(p);
    }
    derive(k, st, l, a).or_else(|| forward_step(k, st, l, a))
}

/// The closed applications in `t` whose head is a constant.
fn pow_apps<'t>(t: &'t c::TmTree, out: &mut Vec<&'t c::TmTree>) {
    if let c::TmTree::App { f, a } = t {
        let mut h = &**f;
        while let c::TmTree::App { f, .. } = h {
            h = f;
        }
        if matches!(h, c::TmTree::Const { levels, .. } if levels.is_empty())
            && super::holes::unshift(t, u32::MAX).is_some()
            && !out.contains(&t)
        {
            out.push(t);
        }
        pow_apps(f, out);
        pow_apps(a, out);
    } else if let c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } = t {
        pow_apps(domain, out);
        pow_apps(body, out);
    }
}

/// An equation search moves terms along: `call === to`, at type `ty`, by
/// the proof `h`.
struct Equation {
    call: c::TmTree,
    to: c::TmTree,
    ty: c::TmTree,
    h: c::TmTree,
}

/// For each `pow(2, n)` in the goal or the facts, where `pow` has the
/// theorem `pow.pow2 : forall n, pow(2, n) = pow2(n)`, the equation
/// `pow(2, n) === pow2(n)` by that theorem at `n`. The theorem's
/// presence is the kernel's: its instance must check.
fn pow2_equations(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Vec<Equation> {
    fn collect<'t>(t: &'t c::TmTree, out: &mut Vec<&'t c::TmTree>) {
        if let c::TmTree::App { f, a: n } = t
            && let c::TmTree::App { f: head, a: two } = &**f
            && matches!(&**head, c::TmTree::Const { levels, .. } if levels.is_empty())
            && matches!(&**two, c::TmTree::Nat { n } if n == "2")
            && super::holes::unshift(n, u32::MAX).is_some()
            && !out.contains(&t)
        {
            out.push(t);
        }
        match t {
            c::TmTree::App { f, a } => {
                collect(f, out);
                collect(a, out);
            }
            c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
                collect(domain, out);
                collect(body, out);
            }
            _ => {}
        }
    }
    let props: Vec<c::TmTree> = std::iter::once(a)
        .chain(l.iter().map(|(_, t)| t))
        .filter_map(|t| prop_of(st, t))
        .collect();
    let mut calls = vec![];
    for t in &props {
        collect(t, &mut calls);
    }
    let mut out: Vec<Equation> = vec![];
    let mut pows: Vec<String> = vec![];
    let equation = |st: &mut Store, call: &c::TmTree, n: &c::TmTree, pow: &str| {
        let ty = c::tree::c("Nat", &[]);
        let to = c::tree::app(c::tree::c("pow2", &[]), n.clone());
        let h = c::tree::app(c::tree::c(&super::pow2_lemma(pow), &[]), n.clone());
        let claim = c::tree::eq(ty.clone(), call.clone(), to.clone());
        let claim = prop(st, &claim);
        has_type(k, st, l, &h, &claim).then(|| Equation {
            call: call.clone(),
            to,
            ty,
            h,
        })
    };
    for call in calls {
        let c::TmTree::App { f, a: n } = call else {
            continue;
        };
        let c::TmTree::App { f: head, .. } = &**f else {
            continue;
        };
        let c::TmTree::Const { name, .. } = &**head else {
            continue;
        };
        if let Some(e) = equation(st, call, n, name) {
            out.push(e);
            if !pows.contains(name) {
                pows.push(name.clone());
            }
        }
    }
    // Reading the library's fns through their bodies is needed only where
    // the context states something with the prelude's `pow2` (Core's
    // shifts): elsewhere `pow(2, n)` meets nothing stated with `pow2`.
    let mentions = |t: &c::TmTree| occurs(&c::tree::c("pow2", &[]), t);
    let stated = props.iter().any(mentions)
        || l.iter().any(|(_, a)| match a {
            c::LogicalTy::Defined { value, .. } => mentions(&c::tree::tree(st, *value)),
            _ => false,
        });
    if !stated {
        return out;
    }
    if pows.is_empty() {
        // No `pow(2, n)` written: the library's `pow` is found one or two
        // layers into a fn the goal or a fact applies.
        let mut frontier: Vec<c::TmTree> = vec![];
        for t in &props {
            let mut v = vec![];
            pow_apps(t, &mut v);
            frontier.extend(v.into_iter().cloned());
        }
        let mut tried: Vec<String> = vec![];
        for _ in 0..2 {
            let mut next = vec![];
            for t in &frontier {
                let mut h = t;
                while let c::TmTree::App { f, .. } = h {
                    h = f;
                }
                let c::TmTree::Const { name: g, .. } = h else {
                    continue;
                };
                if g == "pow2" || tried.contains(g) {
                    continue;
                }
                tried.push(g.clone());
                let id = c::tree::id(st, t);
                let Some(body) = k.unfold_head(st, l, &id, g) else {
                    continue;
                };
                let body = c::tree::tree(st, body);
                let mut twos = vec![];
                collect(&body, &mut twos);
                for call in twos {
                    let c::TmTree::App { f, a: n } = call else {
                        continue;
                    };
                    let c::TmTree::App { f: head, .. } = &**f else {
                        continue;
                    };
                    let c::TmTree::Const { name, .. } = &**head else {
                        continue;
                    };
                    if !pows.contains(name) && equation(st, call, n, name).is_some() {
                        pows.push(name.clone());
                    }
                }
                let mut v = vec![];
                pow_apps(&body, &mut v);
                next.extend(v.into_iter().cloned());
            }
            if !pows.is_empty() {
                break;
            }
            frontier = next;
        }
        if pows.is_empty() {
            return out;
        }
    }
    // A fn whose body names `pow(2, n)` or such an application, one
    // layer (std's `shl(a, n)` is `a * pow2(n)`, its `pow2(n)` is
    // `pow(2, n)`): its application is read through its body, by
    // conversion, so the theorem reaches the `pow` inside.
    let head_of = |t: &c::TmTree| -> Option<String> {
        let mut h = t;
        while let c::TmTree::App { f, .. } = h {
            h = f;
        }
        match h {
            c::TmTree::Const { name, .. } => Some(name.clone()),
            _ => None,
        }
    };
    let mut cands = vec![];
    for t in &props {
        pow_apps(t, &mut cands);
    }
    let mut cands: Vec<c::TmTree> = cands.into_iter().cloned().collect();
    // heads read as `pow2` (one argument) and heads read through their body
    let mut aliases: Vec<String> = vec![];
    let mut skipped: Vec<String> = vec![];
    let mut i = 0;
    while i < cands.len() {
        let call = cands[i].clone();
        i += 1;
        let Some(g) = head_of(&call) else { continue };
        if g == "pow2"
            || pows.contains(&g)
            || skipped.contains(&g)
            || out.iter().any(|e| e.call == call)
        {
            continue;
        }
        // one argument converting to `pow(2, n)`
        if let c::TmTree::App { f, a: n } = &call
            && matches!(&**f, c::TmTree::Const { .. })
            && (aliases.contains(&g) || !skipped.contains(&g))
            && let Some(e) = pows.iter().find_map(|pow| equation(st, &call, n, pow))
        {
            out.push(e);
            if !aliases.contains(&g) {
                aliases.push(g);
            }
            continue;
        }
        // a body naming `pow` or an alias, one layer
        let id = c::tree::id(st, &call);
        let Some(body) = k.unfold_head(st, l, &id, &g) else {
            skipped.push(g);
            continue;
        };
        let body = c::tree::tree(st, body);
        let mut inner = vec![];
        pow_apps(&body, &mut inner);
        let mut names_pow = inner
            .iter()
            .any(|t| head_of(t).is_some_and(|h| pows.contains(&h) || aliases.contains(&h)));
        for t in &inner {
            if names_pow {
                break;
            }
            if let c::TmTree::App { f, a: n } = t
                && let c::TmTree::Const { name: h, .. } = &**f
                && h != "pow2"
                && !skipped.contains(h)
                && pows.iter().any(|pow| equation(st, t, n, pow).is_some())
            {
                aliases.push(h.clone());
                names_pow = true;
            }
        }
        if !names_pow {
            skipped.push(g);
            continue;
        }
        // the body's own applications are candidates too
        let found_before = out.len();
        let mut more: Vec<c::TmTree> = inner.into_iter().cloned().collect();
        let mut proved = false;
        for ty in ["Nat", "Int"] {
            let ty = c::tree::c(ty, &[]);
            let h = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), call.clone()]);
            let claim = c::tree::eq(ty.clone(), call.clone(), body.clone());
            let claim = prop(st, &claim);
            if has_type(k, st, l, &h, &claim) {
                out.push(Equation {
                    call: call.clone(),
                    to: body.clone(),
                    ty,
                    h,
                });
                proved = true;
                break;
            }
        }
        if !proved {
            out.truncate(found_before);
            skipped.push(g);
            continue;
        }
        cands.append(&mut more);
    }
    out
}

/// The rewrites active in `L` (`logic.rewrite`), in the order written:
/// each `$rewrite{n} : t === u` whose block has not ended
/// (`$rewrite{n}.end`), as `(t, u, type, proof, true)`: the goal and the
/// facts are compared with `t` replaced by `u` (`logic.rewrite.compare`).
fn active_rewrites(
    st: &Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<(c::TmTree, c::TmTree, c::TmTree, c::TmTree, bool)> {
    let mut out = vec![];
    for (x, t) in l {
        if !x.starts_with("$rewrite") || x.ends_with(".end") {
            continue;
        }
        let end = format!("{x}.end");
        if l.iter().any(|(y, _)| *y == end) {
            continue;
        }
        let Some(t) = prop_of(st, t) else { continue };
        let Some(("Eq", _, args)) = spine(&t) else {
            continue;
        };
        let [ty, a, b] = args[..] else { continue };
        let h = c::TmTree::Var { x: x.clone() };
        out.push((a.clone(), b.clone(), ty.clone(), h, true));
    }
    out
}

/// The goal `a`, proved with the goal and the facts read along `eqs`:
/// each fact that names an equation's left side is also known at its
/// right side (let-bound in the proof as `{prefix}{fact}`), and the goal
/// is proved at its right sides and moved back. `None` when that proof
/// is not found.
fn along(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
    eqs: &[Equation],
    prefix: &str,
) -> Option<c::TmTree> {
    // facts, each moved along every equation it names
    let mut moved: Vec<(String, c::TmTree, c::TmTree)> = vec![];
    for (x, t) in l {
        let name = format!("{prefix}{x}");
        if x.starts_with(prefix) || l.iter().any(|(y, _)| *y == name) {
            continue;
        }
        let Some(mut cur) = prop_of(st, t) else {
            continue;
        };
        let mut pf = c::TmTree::Var { x: x.clone() };
        let mut changed = false;
        for e in eqs {
            let Some(at) = abstract_outside_proofs(&cur, &e.call, 0) else {
                continue;
            };
            if at == cur {
                continue;
            }
            let Some(body) = abstract_outside_proofs(&cur, &e.call, 1) else {
                continue;
            };
            pf = forward(&e.ty, &e.call, &e.to, &e.h, body, pf);
            cur = super::holes::instantiate(&at, &e.to);
            changed = true;
        }
        if changed {
            moved.push((name, cur, pf));
        }
    }
    let mut inner = l.to_vec();
    for (x, f, _) in &moved {
        inner.push((x.clone(), prop(st, f)));
    }
    // the goal, moved along every equation it names
    let mut g = prop_of(st, a)?;
    let mut back: Vec<(&Equation, c::TmTree)> = vec![];
    for e in eqs {
        let Some(at) = abstract_outside_proofs(&g, &e.call, 0) else {
            continue;
        };
        if at == g {
            continue;
        }
        let body = abstract_outside_proofs(&g, &e.call, 1)?;
        back.push((e, body));
        g = super::holes::instantiate(&at, &e.to);
    }
    if moved.is_empty() && back.is_empty() {
        return None;
    }
    let goal = prop(st, &g);
    let mut p = solve(k, st, &inner, &goal)?;
    for (e, body) in back.into_iter().rev() {
        p = transport(&e.ty, &e.call, &e.to, &e.h, body, p);
    }
    for (x, f, pf) in moved.into_iter().rev() {
        p = c::TmTree::LetE {
            ty: Box::new(f),
            value: Box::new(pf),
            body: Box::new(abstract_var(&p, &x, 0)?),
        };
    }
    Some(p)
}

/// [`abstract_term`], leaving alone a proof written into the term (a
/// let), whose own type checking needs the term as it is.
fn abstract_outside_proofs(t: &c::TmTree, target: &c::TmTree, depth: u32) -> Option<c::TmTree> {
    if t == target {
        return Some(c::TmTree::Bound { i: depth });
    }
    match t {
        c::TmTree::LetE { .. } => Some(t.clone()),
        c::TmTree::App { f, a } => Some(c::tree::app(
            abstract_outside_proofs(f, target, depth)?,
            abstract_outside_proofs(a, target, depth)?,
        )),
        c::TmTree::Lam { domain, body } => Some(c::TmTree::Lam {
            domain: Box::new(abstract_outside_proofs(domain, target, depth)?),
            body: Box::new(abstract_outside_proofs(body, target, depth + 1)?),
        }),
        c::TmTree::Pi { domain, body } => Some(c::TmTree::Pi {
            domain: Box::new(abstract_outside_proofs(domain, target, depth)?),
            body: Box::new(abstract_outside_proofs(body, target, depth + 1)?),
        }),
        _ => abstract_term(t, target, depth),
    }
}

/// `t` with each trait member reached through a written-out interface
/// record read as the member itself, and each beta redex reduced (no
/// definition unfolded), so
/// that a stated application matches it (`logic.rewrite.compare`:
/// application identity is up to evaluation).
fn resolved(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> c::TmTree {
    resolved_within(k, st, l, t, RESOLVE_STEPS)
}

/// How many head reductions [`resolved`] makes along one path.
const RESOLVE_STEPS: u32 = 16;

fn resolved_within(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    steps: u32,
) -> c::TmTree {
    let mut h = t;
    while let c::TmTree::App { f, .. } = h {
        h = f;
    }
    let redex = matches!(h, c::TmTree::Lam { .. })
        || matches!(h, c::TmTree::Const { name, .. } if name.ends_with(".rec"));
    if redex && !std::ptr::eq(h, t) && steps > 0 {
        let id = c::tree::id(st, t);
        if let Some(w) = k.reduce_head(st, l, &id)
            && w != id
        {
            let w = c::tree::tree(st, w);
            return resolved_within(k, st, l, &w, steps - 1);
        }
    }
    let go = |st: &mut Store, u: &c::TmTree| Box::new(resolved_within(k, st, l, u, steps));
    match t {
        c::TmTree::App { f, a } => c::TmTree::App {
            f: go(st, f),
            a: go(st, a),
        },
        c::TmTree::Field { t, f } => c::TmTree::Field {
            t: go(st, t),
            f: f.clone(),
        },
        c::TmTree::Pi { domain, body } => c::TmTree::Pi {
            domain: go(st, domain),
            body: go(st, body),
        },
        t => t.clone(),
    }
}

/// Whether a type names a logic fn's opened form, `f.open` (`logic.unfold`).
fn mentions_open_ty(st: &Store, t: &c::LogicalTy) -> bool {
    prop_of(st, t).is_some_and(|t| mentions_open(&t))
}

fn mentions_open(t: &c::TmTree) -> bool {
    match t {
        c::TmTree::Const { name, .. } => name.ends_with(".open"),
        c::TmTree::App { f, a } => mentions_open(f) || mentions_open(a),
        c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
            mentions_open(domain) || mentions_open(body)
        }
        c::TmTree::LetE { ty, value, body } => {
            mentions_open(ty) || mentions_open(value) || mentions_open(body)
        }
        c::TmTree::Field { t, .. } => mentions_open(t),
        c::TmTree::Record { values, .. } | c::TmTree::Variant { values, .. } => {
            values.iter().any(mentions_open)
        }
        _ => false,
    }
}

fn reveal_ty(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::LogicalTy,
) -> c::LogicalTy {
    match prop_of(st, t) {
        Some(r) if mentions_open(&r) => {
            let r = reveal(k, st, l, &r, 0);
            prop(st, &r)
        }
        _ => t.clone(),
    }
}

/// `t` with each application of an opened form `f.open` outside any
/// binder read as `f`'s body at the arguments, its head reduced
/// ([`c::kernel::Kernel::unfold_head`]): the search reads an opened form
/// as `unfold!` means it, one layer of the body, so that its arithmetic
/// and constructors are seen where the arguments are known.
fn reveal(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
    depth: u32,
) -> c::TmTree {
    if !mentions_open(t) {
        return t.clone();
    }
    // An opened form applied: its arguments read first, then the body.
    if let Some((head, levels, args)) = spine(t)
        && head.ends_with(".open")
    {
        let head = head.to_string();
        let levels = levels.to_vec();
        let args: Vec<c::TmTree> = args.into_iter().cloned().collect();
        let args: Vec<c::TmTree> = args.iter().map(|a| reveal(k, st, l, a, depth)).collect();
        let t = apps(c::tree::c(&head, &levels), args);
        let id = c::tree::id(st, &t);
        if depth == 0
            && let Some(body) = k.unfold_head(st, l, &id, &head)
        {
            return c::tree::tree(st, body);
        }
        return t;
    }
    let go = |st: &mut Store, u: &c::TmTree, d: u32| Box::new(reveal(k, st, l, u, d));
    match t {
        c::TmTree::App { f, a } => c::TmTree::App {
            f: go(st, f, depth),
            a: go(st, a, depth),
        },
        c::TmTree::Lam { domain, body } => c::TmTree::Lam {
            domain: go(st, domain, depth),
            body: go(st, body, depth + 1),
        },
        c::TmTree::Pi { domain, body } => c::TmTree::Pi {
            domain: go(st, domain, depth),
            body: go(st, body, depth + 1),
        },
        c::TmTree::LetE { ty, value, body } => c::TmTree::LetE {
            ty: go(st, ty, depth),
            value: go(st, value, depth),
            body: go(st, body, depth + 1),
        },
        c::TmTree::Field { t, f } => c::TmTree::Field {
            t: go(st, t, depth),
            f: f.clone(),
        },
        t => t.clone(),
    }
}

fn has_record_field(t: &c::TmTree) -> bool {
    match t {
        c::TmTree::Field { t, .. } => {
            matches!(**t, c::TmTree::Record { .. }) || has_record_field(t)
        }
        c::TmTree::App { f, a } => has_record_field(f) || has_record_field(a),
        c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
            has_record_field(domain) || has_record_field(body)
        }
        c::TmTree::LetE { ty, value, body } => {
            has_record_field(ty) || has_record_field(value) || has_record_field(body)
        }
        c::TmTree::Record { values, .. } | c::TmTree::Variant { values, .. } => {
            values.iter().any(has_record_field)
        }
        _ => false,
    }
}

/// `t` with each field of a record value written out replaced by that
/// field's value.
fn record_fields(t: &c::TmTree) -> c::TmTree {
    let go = |t: &c::TmTree| Box::new(record_fields(t));
    match t {
        c::TmTree::Field { t: r, f } => match record_fields(r) {
            c::TmTree::Record {
                s: c::ShapeTree::Record { fields, .. },
                values,
            } if fields.len() == values.len() => match fields.iter().position(|(g, _)| g == f) {
                Some(i) => values[i].clone(),
                None => c::TmTree::Field {
                    t: go(r),
                    f: f.clone(),
                },
            },
            r => c::TmTree::Field {
                t: Box::new(r),
                f: f.clone(),
            },
        },
        c::TmTree::App { f, a } => apps(record_fields(f), [record_fields(a)]),
        c::TmTree::Lam { domain, body } => c::TmTree::Lam {
            domain: go(domain),
            body: go(body),
        },
        c::TmTree::Pi { domain, body } => c::TmTree::Pi {
            domain: go(domain),
            body: go(body),
        },
        c::TmTree::LetE { ty, value, body } => c::TmTree::LetE {
            ty: go(ty),
            value: go(value),
            body: go(body),
        },
        c::TmTree::Record { s, values } => c::TmTree::Record {
            s: s.clone(),
            values: values.iter().map(record_fields).collect(),
        },
        c::TmTree::Variant { s, v, values } => c::TmTree::Variant {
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
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::TmTree> {
    let known = facts(st, l);
    // each field of an equation between values of one constructor or of
    // one record shape, which may be the premise of a fact below
    let mut fields = injections(k, st, l);
    fields.extend(record_fields_of_equations(k, st, l));
    let mut added: Vec<(c::TmTree, c::TmTree)> = vec![];
    for (p, q) in fields {
        if !known.iter().any(|(_, u)| *u == q) && !added.iter().any(|(_, u)| *u == q) {
            added.push((p, q));
        }
    }
    let fields = added.len();
    for (h, t) in &known {
        let c::TmTree::Pi { domain, body } = t else {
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
        let premise = known
            .iter()
            .chain(&added[..fields])
            .find(|(_, u)| u == &**domain)
            .map(|(p, _)| p.clone());
        let Some(p) = premise else {
            continue;
        };
        added.push((apps(h.clone(), [p]), q));
    }
    if added.is_empty() {
        return None;
    }
    let names: Vec<String> = (0..added.len()).map(|i| format!("{FORWARD}{i}")).collect();
    let mut wider = l.to_vec();
    for (x, (_, q)) in names.iter().zip(&added) {
        let q = prop(st, q);
        wider.push((x.clone(), q));
    }
    let mut t = derive(k, st, &wider, a)?;
    // each added fact bound to its proof, innermost last
    for (x, (proof, q)) in names.iter().zip(&added).rev() {
        let body = abstract_var(&t, x, 0)?;
        t = c::TmTree::App {
            f: Box::new(c::TmTree::Lam {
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
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    a: &c::LogicalTy,
) -> Option<c::TmTree> {
    let Some(goal) = &prop_of(st, a) else {
        return fact(k, st, l, a);
    };
    // A goal under a `let` is its body at the value.
    if let c::TmTree::LetE { value, body, .. } = goal {
        let goal = super::holes::instantiate(body, value);
        return derive_t(k, st, l, &goal);
    }
    // A `match` goal on a known value is its arm: the recursor reduces by
    // iota, unfolding no definition.
    if spine(goal).is_some_and(|(h, _, _)| h.ends_with(".rec"))
        && let Some(arm) = reduce_head(k, st, l, goal)
    {
        return derive_t(k, st, l, &arm);
    }
    if let Some(t) = fact(k, st, l, a)
        .or_else(|| equation(k, st, l, goal))
        .or_else(|| reflect(k, st, l, goal))
        .or_else(|| bool_branch(k, st, l, goal))
        .or_else(|| double_negation(k, st, l, goal))
        .or_else(|| unfolded(k, st, l, goal))
        .or_else(|| modus_ponens(k, st, l, goal))
        .or_else(|| rewrite(k, st, l, goal))
        .or_else(|| nat_difference(k, st, l, goal))
        .or_else(|| congruence(k, st, l, goal))
        .or_else(|| same_constructor(k, st, l, goal))
        .or_else(|| same_record(k, st, l, goal))
        .or_else(|| cases_along(k, st, l, goal))
        .or_else(|| refine(k, st, l, goal))
        .or_else(|| contradiction(k, st, l, goal))
        .or_else(|| absurd(k, st, l, goal))
        .or_else(|| constructors_differ(k, st, l, goal))
        .or_else(|| ex_falso(k, st, l, goal))
        .or_else(|| complete(k, st, l, goal))
        .or_else(|| intro(k, st, l, goal))
        .or_else(|| cases(k, st, l, goal))
        .or_else(|| bool_split(k, st, l, goal))
        .or_else(|| or_cases(k, st, l, goal))
        .or_else(|| if_split(k, st, l, goal))
    {
        return Some(t);
    }
    // A computed proof of a closed goal is checked here: `compute`
    // proposes the decider's proof whatever the decider returns.
    if closed(goal)
        && let Some(t) = compute(goal)
        && has_type(k, st, l, &t, a)
    {
        return Some(t);
    }
    // `!(a = b)` on `Nat`: by `linear` (`logic.hole.linear.goal`).
    if let c::TmTree::Pi { body, .. } = goal
        && **body == konst("False")
    {
        return super::linear::prove(k, st, l, goal).ok();
    }
    let (head, _, args) = spine(goal)?;
    match (head, args.as_slice()) {
        ("Eq", _) => reflexivity(k, st, l, goal)
            .or_else(|| opening(k, st, l, goal))
            .or_else(|| super::linear::prove(k, st, l, goal).ok()),
        ("False", []) => super::linear::prove(k, st, l, goal).ok(),
        ("Int.le", [zero, e]) if is_int_zero(zero) => {
            int_nonneg(k, st, l, e).or_else(|| super::linear::prove(k, st, l, goal).ok())
        }
        ("Int.le" | "Int.lt", [_, _]) => super::linear::prove(k, st, l, goal).ok(),
        ("Nat.le", [x, y]) => {
            order(k, st, l, x, y, ORDER_DEPTH).or_else(|| super::linear::prove(k, st, l, goal).ok())
        }
        ("And", [p, q]) => {
            let hp = derive_t(k, st, l, p)?;
            let hq = derive_t(k, st, l, q)?;
            Some(apps(
                konst("And.intro"),
                [(*p).clone(), (*q).clone(), hp, hq],
            ))
        }
        // A disjunction by either side. `derive` proposes terms the
        // checker checks later, so the left side's proof is checked here
        // before the right side is given up.
        ("Or", [p, q]) => {
            let side = |st: &mut Store, t: &c::TmTree| {
                let a = prop(st, t);
                let h = derive(k, st, l, &a)?;
                has_type(k, st, l, &h, &a).then_some(h)
            };
            let (p, q) = ((*p).clone(), (*q).clone());
            if let Some(h) = side(st, &p) {
                return Some(apps(konst("Or.inl"), [p, q, h]));
            }
            let h = side(st, &q)?;
            Some(apps(konst("Or.inr"), [p, q, h]))
        }
        _ => None,
    }
}

/// The goal `q` from a fact `h : p -> q` and a proof of `p`, found without
/// `h`, so a search never applies one implication through itself: `h(a)`.
fn modus_ponens(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    // a fact in scope, or a part of a conjunction in scope (the halves of
    // a `<==>`), without the fact it is part of while its premise is
    // derived
    facts(st, l).into_iter().rev().find_map(|(h, b)| {
        let c::TmTree::Pi { domain, body } = b else {
            return None;
        };
        let q = super::holes::unshift(&body, 1)?;
        if !same(k, st, l, &q, goal) {
            return None;
        }
        let mut root = &h;
        while let c::TmTree::App { a, .. } = root {
            root = a;
        }
        let c::TmTree::Var { x } = root else {
            return None;
        };
        let rest: Vec<_> = l.iter().filter(|(y, _)| y != x).cloned().collect();
        let a = derive_t(k, st, &rest, &domain)?;
        Some(apps(h, [a]))
    })
}

/// `0` as an `Int`.
fn is_int_zero(t: &c::TmTree) -> bool {
    matches!(spine(t), Some(("Int.ofNat", _, args))
        if matches!(args.as_slice(), [c::TmTree::Nat { n }] if n == "0"))
}

/// `0 <= e` on `Int` (`logic.int`): for `Int.ofNat x` by `0 <= x` on
/// `Nat`; for the normal form `Int.subNatNat p n` of a sum or difference
/// of `Nat` operands by the prelude's `Int.subNatNat_nonneg` from `n <= p`
/// on `Nat`; for `c * x` with a natural `c`, and for `x % y`, from
/// `0 <= x`.
fn int_nonneg(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    e: &c::TmTree,
) -> Option<c::TmTree> {
    let goal = prop(st, &apps(konst("Int.le"), [int_zero(), e.clone()]));
    let proof = match spine(e)? {
        ("Int.ofNat", _, args) => {
            let [x] = args.as_slice() else { return None };
            apps(konst("Nat.zero_le'"), [(*x).clone()])
        }
        ("Int.subNatNat", _, args) => {
            let [p, n] = args.as_slice() else { return None };
            let le = nat_le(st, n, p);
            let h = derive(k, st, l, &le)?;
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
            let h = int_nonneg(k, st, l, x)?;
            apps(
                konst("Int.mul_ofNat_nonneg"),
                [(*c).clone(), (*x).clone(), h],
            )
        }
        ("Int.tmod", _, args) => {
            let [x, y] = args.as_slice() else { return None };
            let h = int_nonneg(k, st, l, x)?;
            apps(konst("Int.tmod_nonneg"), [(*x).clone(), (*y).clone(), h])
        }
        _ => return None,
    };
    has_type(k, st, l, &proof, &goal).then_some(proof)
}

fn int_zero() -> c::TmTree {
    apps(konst("Int.ofNat"), [c::TmTree::Nat { n: "0".into() }])
}

/// How many facts `order` chains through.
const ORDER_DEPTH: u32 = 3;

fn nat_le(st: &mut Store, x: &c::TmTree, y: &c::TmTree) -> c::LogicalTy {
    prop(st, &apps(konst("Nat.le"), [x.clone(), y.clone()]))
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
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    x: &c::TmTree,
    y: &c::TmTree,
    depth: u32,
) -> Option<c::TmTree> {
    let goal = nat_le(st, x, y);
    let fits = |st: &mut Store, t: &c::TmTree, u: &c::TmTree| {
        let t = nat_le(st, t, u);
        k.conv(st, l, &t, &goal)
    };
    if fits(st, x, x) {
        return Some(apps(konst("Nat.le.refl"), [x.clone()]));
    }
    if let Some(("Nat.sub", _, args)) = spine(x)
        && let [a, b] = args.as_slice()
        && fits(st, x, a)
    {
        return Some(apps(konst("Nat.sub_le"), [(*a).clone(), (*b).clone()]));
    }
    if let Some(("Nat.add", _, args)) = spine(y)
        && let [a, b] = args.as_slice()
        && fits(st, a, y)
    {
        return Some(apps(konst("Nat.le_add"), [(*a).clone(), (*b).clone()]));
    }
    // Facts `x <= m` and `x < m`, newest first, as a proof of `x <= m`.
    let mut steps = vec![];
    for (h, r#type) in facts(st, l).into_iter().rev() {
        let Some(("Nat.le", _, args)) = spine(&r#type) else {
            continue;
        };
        let [_, m] = args.as_slice() else {
            continue;
        };
        let t = prop(st, &r#type);
        let le = nat_le(st, x, m);
        let lt = nat_le(st, &apps(konst("Nat.succ"), [x.clone()]), m);
        if k.conv(st, l, &t, &le) {
            steps.push(((*m).clone(), h));
        } else if k.conv(st, l, &t, &lt) {
            // `x < m`, written so or by computation (`len(Cons(_, r))`
            // is `len(r) + 1`)
            steps.push((
                (*m).clone(),
                apps(konst("Nat.lt_le"), [x.clone(), (*m).clone(), h]),
            ));
        }
    }
    for (m, h) in &steps {
        if fits(st, x, m) {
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
        && let Some(h) = order(k, st, l, &swapped, y, depth - 1)
    {
        return Some(apps(
            konst("Nat.le_add_comm"),
            [(*a).clone(), (*b).clone(), y.clone(), h],
        ));
    }
    for (m, h) in steps {
        if let Some(rest) = order(k, st, l, &m, y, depth - 1) {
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
fn reflect(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let (negated, comparison) = match goal {
        c::TmTree::Pi { domain, body } if **body == konst("False") => (true, &**domain),
        _ => (false, goal),
    };
    let (d, x, y) = decider(comparison)?;
    let decided = apps(konst(d), [x.clone(), y.clone()]);
    let is = |t: c::TmTree, b: bool| c::tree::eq(c::tree::bool_ty(), t, bool_const(b));
    // The decider's value, directly or through `Bool.not`.
    let h = match fact_t(k, st, l, &is(decided.clone(), !negated)) {
        Some(h) => h,
        None => {
            let not = apps(konst("Bool.not"), [decided.clone()]);
            let h = fact_t(k, st, l, &is(not, negated))?;
            let lemma = if negated {
                "Bool.not.true"
            } else {
                "Bool.not.false"
            };
            apps(konst(lemma), [decided.clone(), h])
        }
    };
    let lemma = format!("{d}.{}", if negated { "refute" } else { "sound" });
    Some(apps(konst(&lemma), [x.clone(), y.clone(), h]))
}

/// `D x y = true` from a proof of the comparison `D` decides, by the
/// decider's `complete` lemma.
fn complete(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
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
        let side_true = |st: &mut Store, side: &c::TmTree| {
            derive_t(
                k,
                st,
                l,
                &c::tree::eq(c::tree::bool_ty(), side.clone(), bool_const(true)),
            )
        };
        let along =
            |side: &c::TmTree, h: c::TmTree, goal: &c::TmTree, p: c::TmTree| -> Option<c::TmTree> {
                let body = abstract_term(goal, side, 1)?;
                Some(transport(
                    &c::tree::bool_ty(),
                    side,
                    &bool_const(true),
                    &h,
                    body,
                    p,
                ))
            };
        let refl = apps(
            c::tree::c("Eq.refl", &[1]),
            [c::tree::bool_ty(), bool_const(true)],
        );
        if d == "Bool.or" {
            if let Some(h) = side_true(st, x)
                && let Some(p) = along(x, h, goal, refl.clone())
            {
                return Some(p);
            }
            // `a || true` computes only at a known `a`: by cases on it.
            let h = side_true(st, y)?;
            let or_true = |a: c::TmTree| {
                c::tree::eq(
                    c::tree::bool_ty(),
                    apps(konst("Bool.or"), [a, bool_const(true)]),
                    bool_const(true),
                )
            };
            let motive = c::TmTree::Lam {
                domain: Box::new(c::tree::bool_ty()),
                body: Box::new(or_true(c::TmTree::Bound { i: 0 })),
            };
            let at_y = apps(
                c::tree::c("Bool.rec", &[0]),
                [motive, refl.clone(), refl, (*x).clone()],
            );
            return along(y, h, goal, at_y);
        }
        // `a && b`: `b` rewritten first, inside the goal at `a` true.
        let (ha, hb) = (side_true(st, x)?, side_true(st, y)?);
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
        "Nat.beq" => c::tree::eq(konst("Nat"), x.clone(), y.clone()),
        "Int.beq" => c::tree::eq(konst("Int"), x.clone(), y.clone()),
        _ => return None,
    };
    let p = derive_t(k, st, l, &comparison)?;
    Some(apps(konst(&format!("{d}.complete")), [x, y, p]))
}

/// An implication `P -> Q` whose `Q` does not mention its premise: `Q`
/// with a proof of `P` in scope, abstracted over it.
fn intro(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let c::TmTree::Pi { domain, body } = goal else {
        return None;
    };
    // A closed negation is the deciders' (`complete`).
    if **body == konst("False") && closed(goal) {
        return None;
    }
    let h = format!("$intro{}", fresh(l, &["$intro"]));
    let mut inner = l.to_vec();
    inner.push((h.clone(), prop(st, domain)));
    // The body may use the hypothesis (`a && b` with `b` needing `a`).
    let body = super::holes::instantiate(body, &c::TmTree::Var { x: h.clone() });
    // a new fact, so the forward step is taken again
    let proof = solve_t(k, st, &inner, &body)?;
    Some(c::TmTree::Lam {
        domain: domain.clone(),
        body: Box::new(abstract_var(&proof, &h, 0)?),
    })
}

/// `!(b === v)` on a `bool` from the fact `b === !v`, which a branch on a
/// `bool` place knows, by the prelude's `Bool.eq_true.ne` or
/// `Bool.eq_false.ne`.
fn bool_branch(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let inner = negation(goal)?;
    let (head, levels, args) = spine(inner)?;
    let ("Eq", [ty, b, v]) = (head, args.as_slice()) else {
        return None;
    };
    if levels != [1] || **ty != c::tree::bool_ty() {
        return None;
    }
    let other = if **v == bool_const(true) {
        false
    } else if **v == bool_const(false) {
        true
    } else {
        return None;
    };
    let h = fact_t(
        k,
        st,
        l,
        &c::tree::eq(c::tree::bool_ty(), (*b).clone(), bool_const(other)),
    )?;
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
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let p = negation(negation(goal)?)?;
    let proof = derive_t(k, st, l, &p.clone())?;
    if loose_bound(&proof, 0) {
        return None;
    }
    Some(c::TmTree::Lam {
        domain: Box::new(goal_domain(goal)?.clone()),
        body: Box::new(c::tree::app(c::TmTree::Bound { i: 0 }, proof)),
    })
}

/// A goal about a variable whose value a fact gives (`x === c`, `c` with no
/// variable): the goal at `c`, proved by the other procedures, moved back
/// along the fact (`Eq.rec`), as a branch on a `bool` place needs for
/// `!b`.
fn rewrite(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let facts = facts(st, l);
    // the terms some equation in scope rewrites
    let rewritten: Vec<&c::TmTree> = facts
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
            derive_t(k, st, l, &at)
        } else {
            reflexivity(k, st, l, &at)
                .or_else(|| trivial(k, st, l, &at))
                .or_else(|| fact_t(k, st, l, &at.clone()))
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
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    for (h, b) in facts(st, l) {
        let Some(("Eq", levels, args)) = spine(&b) else {
            continue;
        };
        let [ty, p, q] = args.as_slice() else {
            continue;
        };
        if levels != [1] || !matches!(ty, c::TmTree::Sort { u: 0 }) || !same(k, st, l, p, goal) {
            continue;
        }
        let q = beta_head((*q).clone());
        // The equation is used once: its right side is derived without it.
        let c::TmTree::Var { x } = &h else {
            continue;
        };
        let rest: Vec<_> = l.iter().filter(|(y, _)| y != x).cloned().collect();
        let Some(proof) = derive_t(k, st, &rest, &q.clone()) else {
            continue;
        };
        // The motive's body is the proposition itself.
        let body = c::TmTree::Bound { i: 1 };
        return Some(transport(ty, p, &q, &h, body, proof));
    }
    None
}

/// `(fun x => b) a ..` with its head redexes reduced.
pub(super) fn beta_head(t: c::TmTree) -> c::TmTree {
    let mut t = t;
    loop {
        let c::TmTree::App { f, a } = &t else {
            return t;
        };
        let f = beta_head((**f).clone());
        match f {
            c::TmTree::Lam { body, .. } => t = super::holes::instantiate(&body, a),
            f => {
                return c::TmTree::App {
                    f: Box::new(f),
                    a: a.clone(),
                };
            }
        }
    }
}

/// `t` occurs in `u`.
pub(super) fn occurs(t: &c::TmTree, u: &c::TmTree) -> bool {
    abstract_term(u, t, 0).is_some_and(|a| a != *u)
}

/// A proof of `body` at `t` from `p`, a proof of it at `v`, and `h`, a
/// proof of `t = v` at `ty`: `Eq.rec` along `v = t`, which is `h` turned
/// around by `Eq.rec`. `body` is the motive's body, under the binders of
/// the value (index 1) and of its equation.
pub(super) fn transport(
    ty: &c::TmTree,
    t: &c::TmTree,
    v: &c::TmTree,
    h: &c::TmTree,
    body: c::TmTree,
    p: c::TmTree,
) -> c::TmTree {
    let eq = |a: c::TmTree, b: c::TmTree| c::tree::eq(ty.clone(), a, b);
    let rec = |motive_eq: c::TmTree,
               motive_body: c::TmTree,
               minor: c::TmTree,
               from: c::TmTree,
               to: c::TmTree,
               h: c::TmTree| {
        let motive = c::TmTree::Lam {
            domain: Box::new(ty.clone()),
            body: Box::new(c::TmTree::Lam {
                domain: Box::new(motive_eq),
                body: Box::new(motive_body),
            }),
        };
        apps(
            c::tree::c("Eq.rec", &[0, 1]),
            [ty.clone(), from, motive, minor, to, h],
        )
    };
    // `v = t`, from `h : t = v`.
    let back = rec(
        eq(t.clone(), c::TmTree::Bound { i: 0 }),
        eq(c::TmTree::Bound { i: 1 }, t.clone()),
        apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), t.clone()]),
        t.clone(),
        v.clone(),
        h.clone(),
    );
    rec(
        eq(v.clone(), c::TmTree::Bound { i: 0 }),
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
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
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
        let Ok(h) = super::linear::prove(k, st, l, &le) else {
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
        let Some(p) = derive_t(k, st, l, &at) else {
            continue;
        };
        return Some(transport(&konst("Int"), &t, &v, &eq, body, p));
    }
    None
}

/// The `Int.subNatNat a b` terms of `t` that name no binder of `t`.
fn differences(t: &c::TmTree, out: &mut Vec<c::TmTree>) {
    if let Some(("Int.subNatNat", _, args)) = spine(t)
        && args.len() == 2
        && !loose_bound(t, 0)
        && !out.contains(t)
    {
        out.push(t.clone());
    }
    match t {
        c::TmTree::App { f, a } => {
            differences(f, out);
            differences(a, out);
        }
        c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
            differences(domain, out);
            differences(body, out);
        }
        _ => {}
    }
}

/// `logic.match.refine`: a fact that names a variable `x` with a known
/// `x = v`, `v` a constructor applied to terms, is also known at `v`: the
/// goal is that fact at `v`, or the fact at `v` is `False`.
fn refine(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let props: Vec<(&String, Option<c::TmTree>)> =
        l.iter().map(|(x, b)| (x, prop_of(st, b))).collect();
    // every fact at each value an equation in scope fixes, with its proof;
    // compared with the goal, and with `False`, in one pass each
    let mut refined: Vec<(c::TmTree, c::TmTree)> = vec![];
    for (h, b) in props.iter().rev() {
        let Some(r#type) = b else {
            continue;
        };
        let Some(("Eq", levels, args)) = spine(r#type) else {
            continue;
        };
        let [ty, c::TmTree::Var { x }, v] = args.as_slice() else {
            continue;
        };
        if levels != [1] || v.any_var(&|y| y == x) || !constructor_headed(v) {
            continue;
        }
        for (g, f) in props.iter().rev() {
            let Some(f) = f else {
                continue;
            };
            if g == h || !f.any_var(&|y| y == x) {
                continue;
            }
            let Some(body) = abstract_var(f, x, 1) else {
                continue;
            };
            let at = f.subst(&[(x.clone(), (*v).clone())]);
            let var = c::TmTree::Var { x: x.clone() };
            let p = forward(
                ty,
                &var,
                v,
                &c::TmTree::Var { x: (*h).clone() },
                body,
                c::TmTree::Var { x: (*g).clone() },
            );
            refined.push((at, p));
        }
    }
    if refined.is_empty() {
        return None;
    }
    let ats: Vec<&c::TmTree> = refined.iter().map(|(at, _)| at).collect();
    if let Some(i) = first_same(k, st, l, goal, &ats) {
        return Some(refined.swap_remove(i).1);
    }
    let i = first_same(k, st, l, &konst("False"), &ats)?;
    Some(apps(
        c::tree::c("False.elim", &[0]),
        [goal.clone(), refined.swap_remove(i).1],
    ))
}

/// A struct or variant value, or a constant applied to terms.
fn constructor_headed(v: &c::TmTree) -> bool {
    let mut head = v;
    while let c::TmTree::App { f, .. } = head {
        head = f;
    }
    matches!(
        head,
        c::TmTree::Const { .. } | c::TmTree::Record { .. } | c::TmTree::Variant { .. }
    )
}

/// A proof of `body` at `v` from `p`, a proof of it at `t`, and `h`, a
/// proof of `t = v` at `ty`: `Eq.rec` along `h`.
pub(super) fn forward(
    ty: &c::TmTree,
    t: &c::TmTree,
    v: &c::TmTree,
    h: &c::TmTree,
    body: c::TmTree,
    p: c::TmTree,
) -> c::TmTree {
    let motive = c::TmTree::Lam {
        domain: Box::new(ty.clone()),
        body: Box::new(c::TmTree::Lam {
            domain: Box::new(c::tree::eq(
                ty.clone(),
                t.clone(),
                c::TmTree::Bound { i: 0 },
            )),
            body: Box::new(body),
        }),
    };
    apps(
        c::tree::c("Eq.rec", &[0, 1]),
        [ty.clone(), t.clone(), motive, p, v.clone(), h.clone()],
    )
}

/// A goal that converts to `True`.
fn trivial(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let a = prop(st, goal);
    let t = prop(st, &konst("True"));
    k.conv(st, l, &a, &t).then(|| konst("True.intro"))
}

/// The facts `t = v` with `v` closed, each with its type and proof: an
/// equation, or a `bool` place's test.
fn equations(
    st: &Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<(c::TmTree, c::TmTree, c::TmTree, c::TmTree)> {
    let mut out = vec![];
    for (h, b) in l.iter().rev() {
        let h = c::TmTree::Var { x: h.clone() };
        match prop_of(st, b) {
            Some(c::TmTree::IsBool { t, value }) => {
                // A comparison's decider at `true` is also the equation it
                // decides, by the decider's `sound` lemma.
                if value
                    && let Some((d, _, a)) = spine(&t)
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
                out.push((konst("Bool"), (*t).clone(), bool_const(value), h))
            }
            Some(r#type) => {
                if let Some(("Eq", levels, args)) = spine(&r#type)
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
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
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
    while let c::TmTree::App { f, a } = head {
        parts.push((**a).clone());
        head = f;
    }
    if !matches!(head, c::TmTree::Const { .. }) || parts.is_empty() {
        return None;
    }
    parts.reverse();
    let facts = equations(st, l);
    let mut state = parts.clone();
    let mut proof = apps(c::tree::c("Eq.refl", &[1]), [(*ty).clone(), (*rhs).clone()]);
    let mut any = false;
    for i in 0..parts.len() {
        let Some((fty, t, v, h)) = facts
            .iter()
            .find(|f| f.1 != parts[i] && same(k, st, l, &f.2, &parts[i]))
        else {
            continue;
        };
        let mut with = state.clone();
        with[i] = c::TmTree::Bound { i: 1 };
        let body = c::tree::eq((*ty).clone(), apps(head.clone(), with), (*rhs).clone());
        proof = transport(fty, t, v, h, body, proof);
        state[i] = t.clone();
        any = true;
    }
    if !any {
        return None;
    }
    let unfolded = prop(
        st,
        &c::tree::eq((*ty).clone(), apps(head.clone(), state), (*rhs).clone()),
    );
    let a = prop(st, goal);
    k.conv(st, l, &a, &unfolded).then_some(proof)
}

/// `t` with the variable `x` replaced by the binder index `depth` (counted
/// from where `t` stands), shifting under `t`'s own binders; `None` where
/// `t` has a form this walk does not look into.
pub(super) fn abstract_var(t: &c::TmTree, x: &str, depth: u32) -> Option<c::TmTree> {
    abstract_term(t, &c::TmTree::Var { x: x.to_string() }, depth)
}

/// `t` with each occurrence of `target`, a term with no loose binder,
/// replaced by the binder `depth`.
pub(super) fn abstract_term(t: &c::TmTree, target: &c::TmTree, depth: u32) -> Option<c::TmTree> {
    if t == target {
        return Some(c::TmTree::Bound { i: depth });
    }
    Some(match t {
        c::TmTree::Var { .. }
        | c::TmTree::Const { .. }
        | c::TmTree::Nat { .. }
        | c::TmTree::Sort { .. } => t.clone(),
        c::TmTree::Bound { .. } => t.clone(),
        c::TmTree::App { f, a } => c::tree::app(
            abstract_term(f, target, depth)?,
            abstract_term(a, target, depth)?,
        ),
        c::TmTree::Lam { domain, body } => c::TmTree::Lam {
            domain: Box::new(abstract_term(domain, target, depth)?),
            body: Box::new(abstract_term(body, target, depth + 1)?),
        },
        c::TmTree::Pi { domain, body } => c::TmTree::Pi {
            domain: Box::new(abstract_term(domain, target, depth)?),
            body: Box::new(abstract_term(body, target, depth + 1)?),
        },
        c::TmTree::Model { t, r } => c::TmTree::Model {
            t: Box::new(abstract_term(t, target, depth)?),
            r: Box::new(abstract_term(r, target, depth)?),
        },
        c::TmTree::LetE { ty, value, body } => c::TmTree::LetE {
            ty: Box::new(abstract_term(ty, target, depth)?),
            value: Box::new(abstract_term(value, target, depth)?),
            body: Box::new(abstract_term(body, target, depth + 1)?),
        },
        c::TmTree::Field { t, f } => c::TmTree::Field {
            t: Box::new(abstract_term(t, target, depth)?),
            f: f.clone(),
        },
        c::TmTree::SetField { t, f, v } => c::TmTree::SetField {
            t: Box::new(abstract_term(t, target, depth)?),
            f: f.clone(),
            v: Box::new(abstract_term(v, target, depth)?),
        },
        c::TmTree::Record { s, values } => c::TmTree::Record {
            s: s.clone(),
            values: abstract_all(values, target, depth)?,
        },
        c::TmTree::Variant { s, v, values } => c::TmTree::Variant {
            s: s.clone(),
            v: v.clone(),
            values: abstract_all(values, target, depth)?,
        },
        c::TmTree::IsBool { t, value } => c::TmTree::IsBool {
            t: Box::new(abstract_term(t, target, depth)?),
            value: *value,
        },
        c::TmTree::Cases { s, t, r, arms } => c::TmTree::Cases {
            s: s.clone(),
            t: Box::new(abstract_term(t, target, depth)?),
            r: Box::new(abstract_term(r, target, depth)?),
            arms: abstract_all(arms, target, depth)?,
        },
        // A hole names no variable: its goal, beside it, is abstracted.
        c::TmTree::ShapeTy { .. } | c::TmTree::Unrepresented { .. } | c::TmTree::Hole { .. } => {
            t.clone()
        }
        _ => return None,
    })
}

fn abstract_all(ts: &[c::TmTree], target: &c::TmTree, depth: u32) -> Option<Vec<c::TmTree>> {
    ts.iter().map(|t| abstract_term(t, target, depth)).collect()
}

/// `P` of `P -> False`.
fn negation(t: &c::TmTree) -> Option<&c::TmTree> {
    match t {
        c::TmTree::Pi { domain, body } if **body == konst("False") => Some(domain),
        _ => None,
    }
}

fn goal_domain(t: &c::TmTree) -> Option<&c::TmTree> {
    match t {
        c::TmTree::Pi { domain, .. } => Some(domain),
        _ => None,
    }
}

/// `t` mentions a binder index `depth` or more, or has a form this walk
/// does not look into.
fn loose_bound(t: &c::TmTree, depth: u32) -> bool {
    match t {
        c::TmTree::Bound { i } => *i >= depth,
        c::TmTree::Var { .. }
        | c::TmTree::Const { .. }
        | c::TmTree::Nat { .. }
        | c::TmTree::Sort { .. } => false,
        c::TmTree::App { f, a } => loose_bound(f, depth) || loose_bound(a, depth),
        c::TmTree::Lam { domain, body } | c::TmTree::Pi { domain, body } => {
            loose_bound(domain, depth) || loose_bound(body, depth + 1)
        }
        _ => true,
    }
}

fn bool_const(b: bool) -> c::TmTree {
    konst(if b { "Bool.true" } else { "Bool.false" })
}

/// No local and no hole: the goal's truth does not depend on the run.
fn closed(t: &c::TmTree) -> bool {
    !t.any_var(&|_| true) && t.holes().is_empty()
}

fn konst(name: &str) -> c::TmTree {
    c::tree::c(name, &[])
}

/// The head constant of `t` and its arguments.
fn spine(t: &c::TmTree) -> Option<(&str, &[u32], Vec<&c::TmTree>)> {
    let mut args = Vec::new();
    let mut f = t;
    while let c::TmTree::App { f: g, a } = f {
        args.push(&**a);
        f = g;
    }
    args.reverse();
    match f {
        c::TmTree::Const { name, levels } => Some((name, levels, args)),
        _ => None,
    }
}

/// `Eq.refl.{1} Bool b`, the certificate that a decider returned `b`.
fn decided_as(b: bool) -> c::TmTree {
    apps(
        c::tree::c("Eq.refl", &[1]),
        [c::tree::bool_ty(), bool_const(b)],
    )
}

/// The decider of a comparison `goal` and its two operands: `Nat.le`,
/// `Int.le`, `Int.lt`, and `=` on `Nat` and `Int`.
fn decider(goal: &c::TmTree) -> Option<(&'static str, &c::TmTree, &c::TmTree)> {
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
fn compute(goal: &c::TmTree) -> Option<c::TmTree> {
    let by = |lemma: String, x: &c::TmTree, y: &c::TmTree, b: bool| {
        Some(apps(konst(&lemma), [x.clone(), y.clone(), decided_as(b)]))
    };
    if let c::TmTree::Pi { domain, body } = goal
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
fn cases(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    use super::holes::shift;
    let props: Vec<(&String, Option<c::TmTree>)> =
        l.iter().map(|(x, b)| (x, prop_of(st, b))).collect();
    for (h, b) in props.iter().rev() {
        let Some(r#type) = b else {
            continue;
        };
        let Some(("Bool.rec", [1], args)) = spine(r#type) else {
            continue;
        };
        let [m, f, t, d, e] = args.as_slice() else {
            continue;
        };
        let rest: Vec<_> = l.iter().filter(|(y, _)| y != *h).cloned().collect();
        // The case of `d` at `b`, from its branch `fun e: d = b => P`.
        let branch = |st: &mut Store, minor: &c::TmTree| -> Option<c::TmTree> {
            let c::TmTree::Lam { domain, body } = minor else {
                return None;
            };
            let n = fresh(l, &["$case", "$fact"]);
            let (x, y) = (format!("$case{n}"), format!("$fact{n}"));
            let fact = super::holes::instantiate(body, &c::TmTree::Var { x: x.clone() });
            let mut inner = rest.clone();
            inner.push((x.clone(), prop(st, domain)));
            inner.push((y.clone(), prop(st, &fact)));
            let p = derive_t(k, st, &inner, goal)?;
            let under = c::TmTree::Lam {
                domain: Box::new(fact),
                body: Box::new(abstract_var(&p, &y, 0)?),
            };
            Some(c::TmTree::Lam {
                domain: domain.clone(),
                body: Box::new(abstract_var(&under, &x, 0)?),
            })
        };
        let (Some(no), Some(yes)) = (branch(st, f), branch(st, t)) else {
            continue;
        };
        // `fun x: Bool => (e: d = x) -> Bool.rec M F T x e -> goal`
        let motive = c::TmTree::Lam {
            domain: Box::new(c::tree::bool_ty()),
            body: Box::new(c::TmTree::Pi {
                domain: Box::new(c::tree::eq(
                    c::tree::bool_ty(),
                    shift(d, 1),
                    c::TmTree::Bound { i: 0 },
                )),
                body: Box::new(c::TmTree::Pi {
                    domain: Box::new(apps(
                        c::tree::c("Bool.rec", &[1]),
                        [
                            shift(m, 2),
                            shift(f, 2),
                            shift(t, 2),
                            c::TmTree::Bound { i: 1 },
                            c::TmTree::Bound { i: 0 },
                        ],
                    )),
                    body: Box::new(shift(goal, 3)),
                }),
            }),
        };
        let proof = apps(
            c::tree::c("Bool.rec", &[0]),
            [
                motive,
                no,
                yes,
                (*d).clone(),
                (*e).clone(),
                c::TmTree::Var { x: (*h).clone() },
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
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    for (name, a) in l {
        let Some(u) = &prop_of(st, a) else {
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
        let case = |st: &mut Store, side: &c::TmTree| -> Option<c::TmTree> {
            let h = format!("{name}.case");
            let mut inner = rest.clone();
            inner.push((h.clone(), prop(st, side)));
            let proof = solve_t(k, st, &inner, goal)?;
            Some(c::TmTree::Lam {
                domain: Box::new(side.clone()),
                body: Box::new(abstract_var(&proof, &h, 0)?),
            })
        };
        let (Some(left), Some(right)) = (case(st, p), case(st, q)) else {
            continue;
        };
        return Some(apps(
            konst("Or.elim"),
            [
                (*p).clone(),
                (*q).clone(),
                goal.clone(),
                c::TmTree::Var { x: name.clone() },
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
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    fn atoms<'t>(t: &'t c::TmTree, out: &mut Vec<&'t c::TmTree>) {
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
    let facts = facts(st, l);
    // A `bool` equation splits on its own atoms; a disjunction on the
    // atoms of a `bool` fact, whose cases each decide one side.
    let mut found = vec![];
    let disjunction = matches!(spine(goal), Some(("Or", _, _)));
    match spine(goal) {
        Some(("Eq", [1], args)) if args.len() == 3 && *args[0] == c::tree::bool_ty() => {
            atoms(args[1], &mut found);
        }
        Some(("Or", _, args)) if args.len() == 2 => {
            for (_, u) in &facts {
                if let Some(("Eq", [1], args)) = spine(u)
                    && let [ty, x, v] = args.as_slice()
                    && **ty == c::tree::bool_ty()
                    && matches!(spine(v), Some(("Bool.true" | "Bool.false", _, _)))
                {
                    atoms(x, &mut found);
                }
            }
        }
        _ => return None,
    }
    let is = |b: &c::TmTree, v: bool| c::tree::eq(c::tree::bool_ty(), b.clone(), bool_const(v));
    let b = found.into_iter().find(|b| {
        let (yes, no) = (is(b, true), is(b, false));
        !facts.iter().any(|(_, u)| *u == yes || *u == no)
            && (disjunction || facts.iter().any(|(_, u)| occurs(&yes, u)))
    })?;
    // For a disjunction, the facts that mention `b` are taken into the
    // cases at its value, so a case of `a || c` reads `c` alone.
    let carried: Vec<(c::TmTree, c::TmTree)> = if disjunction {
        facts
            .iter()
            .filter(|(_, u)| occurs(b, u))
            .map(|(h, u)| (h.clone(), u.clone()))
            .collect()
    } else {
        vec![]
    };
    let at = |u: &c::TmTree, v: &c::TmTree| -> Option<c::TmTree> {
        Some(super::holes::instantiate(&abstract_term(u, b, 0)?, v))
    };
    // `b = v -> F1[v] -> .. -> goal`, its hypotheses named `names`.
    let premises = |v: &c::TmTree| -> Option<Vec<c::TmTree>> {
        let mut ps = vec![c::tree::eq(c::tree::bool_ty(), b.clone(), v.clone())];
        for (_, u) in &carried {
            ps.push(at(u, v)?);
        }
        Some(ps)
    };
    let close = |ps: &[c::TmTree],
                 names: &[String],
                 mut body: c::TmTree,
                 binder: bool|
     -> Option<c::TmTree> {
        for (p, x) in ps.iter().zip(names).rev() {
            let inner = abstract_var(&body, x, 0)?;
            body = if binder {
                c::TmTree::Lam {
                    domain: Box::new(p.clone()),
                    body: Box::new(inner),
                }
            } else {
                c::TmTree::Pi {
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
    let branch = |st: &mut Store, v: bool| -> Option<c::TmTree> {
        let ps = premises(&bool_const(v))?;
        let mut inner = l.to_vec();
        for (x, p) in names.iter().zip(&ps) {
            inner.push((x.clone(), prop(st, p)));
        }
        // a case adds a fact, so the forward step is taken again
        let p = solve_t(k, st, &inner, goal)?;
        close(&ps, &names, p, true)
    };
    let (no, yes) = (branch(st, false)?, branch(st, true)?);
    // `fun x: Bool => b = x -> F1[x] -> .. -> goal`
    let x = format!("$split{n}.x");
    let motive_body = close(
        &premises(&c::TmTree::Var { x: x.clone() })?,
        &names,
        goal.clone(),
        false,
    )?;
    let motive = c::TmTree::Lam {
        domain: Box::new(c::tree::bool_ty()),
        body: Box::new(abstract_var(&motive_body, &x, 0)?),
    };
    let refl = apps(c::tree::c("Eq.refl", &[1]), [c::tree::bool_ty(), b.clone()]);
    Some(apps(
        c::tree::c("Bool.rec", &[0]),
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
    params: Vec<c::TmTree>,
    fields: Vec<c::TmTree>,
}

impl<'p> CtorValue<'p> {
    fn of(
        k: &c::kernel::Kernel<'p>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        t: &c::TmTree,
    ) -> Option<Self> {
        let t = reduce_head(k, st, l, t).unwrap_or_else(|| t.clone());
        let (name, _, args) = spine(&t)?;
        let (ind, ctor, n) = k.program.inductives.iter().find_map(|ind| {
            let ctor = ind.ctors.iter().position(|c| c.name == name)?;
            let n = ind.params as usize;
            (args.len() >= n).then_some((ind, ctor, n))
        })?;
        let params = args[..n].iter().map(|a| (*a).clone()).collect();
        let fields = args[n..].iter().map(|a| reduced(k, st, l, a)).collect();
        Some(CtorValue {
            ind,
            ctor,
            params,
            fields,
        })
    }

    /// The constructor `j`'s field types at the parameters, each under the
    /// fields before it, and how many fields are recursive; `None` for a
    /// recursive field under arguments.
    fn telescope(&self, j: usize) -> Option<(Vec<c::TmTree>, usize)> {
        let mut t = c::tree::embed(&self.ind.ctors[j].r#type);
        for a in &self.params {
            let c::TmTree::Pi { body, .. } = t else {
                return None;
            };
            t = super::holes::instantiate(&body, a);
        }
        let (mut fields, mut recursive) = (vec![], 0);
        let me = konst(&self.ind.name);
        while let c::TmTree::Pi { domain, body } = t {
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
    fn by_cases(
        &self,
        at: impl Fn(usize, usize) -> c::TmTree,
        only: Option<usize>,
    ) -> Option<c::TmTree> {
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
                m = c::TmTree::Lam {
                    domain: Box::new(c::TmTree::Sort { u: 0 }),
                    body: Box::new(m),
                };
            }
            for f in fields.into_iter().rev() {
                m = c::TmTree::Lam {
                    domain: Box::new(f),
                    body: Box::new(m),
                };
            }
            minors.push(m);
        }
        let self_ty = apps(konst(&self.ind.name), self.params.iter().cloned());
        let motive = c::TmTree::Lam {
            domain: Box::new(self_ty),
            body: Box::new(c::TmTree::Sort { u: 0 }),
        };
        Some(apps(
            c::tree::c(&format!("{}.rec", self.ind.name), &[1]),
            self.params
                .iter()
                .cloned()
                .chain([motive])
                .chain(minors)
                .chain([c::TmTree::Bound { i: 1 }]),
        ))
    }
}

/// `t` with its head reduced (no unfolding) and its arguments in turn:
/// a field of a value read back from its encoding (`PSigma.fst (..)`).
fn reduced(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> c::TmTree {
    let t = reduce_head(k, st, l, t).unwrap_or_else(|| t.clone());
    match t {
        c::TmTree::App { f, a } => c::tree::app(reduced(k, st, l, &f), reduced(k, st, l, &a)),
        t => t,
    }
}

/// Whether `t` names a variable bound outside it.
fn has_loose(t: &c::TmTree) -> bool {
    super::holes::unshift(t, u32::MAX).is_none()
}

/// The equations of type `Eq ty x y` in scope whose sides are
/// constructor values of one inductive type.
fn constructor_equations<'p>(
    k: &c::kernel::Kernel<'p>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<(
    c::TmTree,
    c::TmTree,
    c::TmTree,
    c::TmTree,
    CtorValue<'p>,
    CtorValue<'p>,
)> {
    let mut out = vec![];
    for (h, b) in facts(st, l) {
        let Some(("Eq", [1], args)) = spine(&b) else {
            continue;
        };
        let [ty, x, y] = args.as_slice() else {
            continue;
        };
        let cx = CtorValue::of(k, st, l, x);
        let cy = CtorValue::of(k, st, l, y);
        if let (Some(cx), Some(cy)) = (cx, cy)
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
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    if *goal != konst("False") {
        return None;
    }
    for (h, ty, x, y, cx, cy) in constructor_equations(k, st, l) {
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

/// [`cases_along`] where a fact `x = v` gives the scrutinee's value (`s`
/// is `x` or its model): the fact `f` and the goal at `v`, where each is
/// its case, `f -> goal` there by the whole search, and the goal at `x`
/// along `v = x`.
fn known_case(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    (goal, goal_args): (&c::TmTree, &[c::TmTree]),
    scrutinee: &c::TmTree,
    (h, f, fact_args): (&c::TmTree, &c::TmTree, &[c::TmTree]),
) -> Option<c::TmTree> {
    let x = match scrutinee {
        c::TmTree::Var { x } => x,
        c::TmTree::Model { t, .. } => match &**t {
            c::TmTree::Var { x } => x,
            _ => return None,
        },
        _ => return None,
    };
    let var = c::TmTree::Var { x: x.clone() };
    for (e, b) in facts(st, l) {
        let Some(("Eq", [1], args)) = spine(&b) else {
            continue;
        };
        let [ty, c::TmTree::Var { x: y }, v] = args.as_slice() else {
            continue;
        };
        // a variant without fields: its case is the argument at its
        // position, as the recursor reduces
        let c::TmTree::Variant {
            s: c::ShapeTree::Enum { variants, .. },
            v: name,
            values,
        } = v
        else {
            continue;
        };
        if y != x || !values.is_empty() || variants.len() + 2 != goal_args.len() {
            continue;
        }
        let Some(i) = variants.iter().position(|(n, _)| n == name) else {
            continue;
        };
        let (ty, v) = ((*ty).clone(), (*v).clone());
        let implication = c::TmTree::Pi {
            domain: Box::new(fact_args[1 + i].clone()),
            body: Box::new(goal_args[1 + i].clone()),
        };
        let q = solve_t(k, st, l, &implication)?;
        let fact_at = forward(&ty, &var, &v, &e, abstract_var(f, x, 1)?, h.clone());
        let goal_at = apps(q, [fact_at]);
        // `v = x` from `x = v`
        let refl = apps(c::tree::c("Eq.refl", &[1]), [ty.clone(), var.clone()]);
        let symm = c::tree::eq(ty.clone(), c::TmTree::Bound { i: 1 }, var.clone());
        let back = forward(&ty, &var, &v, &e, symm, refl);
        return Some(forward(
            &ty,
            &v,
            &var,
            &back,
            abstract_var(goal, x, 1)?,
            goal_at,
        ));
    }
    None
}

/// A goal that matches on a value `s` by cases, `X.rec M g.. s`, from a
/// fact that matches on the same `s`, `X.rec M f.. s`: case by case,
/// `f -> g` by the whole search, and the cases joined by `X.rec` with the
/// motive `fun x => X.rec M f.. x -> X.rec M g.. x`, applied to the fact.
/// Only for propositions by cases (`M` is `fun _ => Prop`) and cases that bind no fields (an
/// `Ordering`, say): `match r { Equal => .., _ => .. }` gives.
fn cases_along(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let (name, levels, args) = spine(goal)?;
    if !name.ends_with(".rec") || args.len() < 3 {
        return None;
    }
    let plain = |args: &[&c::TmTree]| {
        let c::TmTree::Lam { body, .. } = args[0] else {
            return false;
        };
        **body == c::TmTree::Sort { u: 0 }
            && args[1..]
                .iter()
                .all(|a| !matches!(a, c::TmTree::Lam { .. }) && !has_loose_at(a))
    };
    if !plain(&args) {
        return None;
    }
    let (name, levels) = (name.to_string(), levels.to_vec());
    let goal_args: Vec<c::TmTree> = args.iter().map(|a| (*a).clone()).collect();
    let n = goal_args.len();
    let scrutinee = goal_args[n - 1].clone();
    let c::TmTree::Lam { domain, .. } = &goal_args[0] else {
        return None;
    };
    let domain = (**domain).clone();
    for (h, f) in facts(st, l) {
        let Some((fname, flevels, fargs)) = spine(&f) else {
            continue;
        };
        if fname != name || fargs.len() != n || *fargs[n - 1] != scrutinee || !plain(&fargs) {
            continue;
        }
        let (fname, flevels) = (fname.to_string(), flevels.to_vec());
        let fact_args: Vec<c::TmTree> = fargs.iter().map(|a| (*a).clone()).collect();
        // the scrutinee's value known by a fact: only its case
        if let Some(p) = known_case(
            k,
            st,
            l,
            (goal, &goal_args),
            &scrutinee,
            (&h, &f, &fact_args),
        ) {
            return Some(p);
        }
        let mut cases = vec![];
        for i in 1..n - 1 {
            let implication = c::TmTree::Pi {
                domain: Box::new(fact_args[i].clone()),
                body: Box::new(goal_args[i].clone()),
            };
            match solve_t(k, st, l, &implication) {
                Some(p) => cases.push(p),
                None => break,
            }
        }
        if cases.len() != n - 2 {
            continue;
        }
        let at = |f: &str, lv: &[u32], args: &[c::TmTree], x: c::TmTree| {
            let mut t = c::tree::c(f, lv);
            for a in &args[..n - 1] {
                t = apps(t, [a.clone()]);
            }
            apps(t, [x])
        };
        let motive = c::TmTree::Lam {
            domain: Box::new(domain.clone()),
            body: Box::new(c::TmTree::Pi {
                domain: Box::new(at(&fname, &flevels, &fact_args, c::TmTree::Bound { i: 0 })),
                body: Box::new(at(&name, &levels, &goal_args, c::TmTree::Bound { i: 1 })),
            }),
        };
        // the goal's `X.rec` computes a proposition (its motive is
        // constant at `Prop`, level 1); this one proves one (level 0)
        let mut proof = apps(c::tree::c(&name, &[0]), [motive]);
        for p in cases {
            proof = apps(proof, [p]);
        }
        let proof = apps(proof, [scrutinee, h]);
        return Some(proof);
    }
    None
}

/// The field equations of the equations in scope between values of one
/// constructor, each with its proof: field `i` of `C xs = C ys` is
/// `xs_i = ys_i`, along the equation from `Eq.refl xs_i` at the motive
/// that is `xs_i = z_i` at `C`'s fields `z` (and `True` elsewhere).
fn injections(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<(c::TmTree, c::TmTree)> {
    let mut out = vec![];
    for (h, ty, x, y, cx, cy) in constructor_equations(k, st, l) {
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
                    c::tree::eq(
                        fty.clone(),
                        xi.clone(),
                        c::TmTree::Bound {
                            i: (k - 1 - i) as u32,
                        },
                    )
                },
                Some(cx.ctor),
            ) else {
                continue;
            };
            let refl = apps(c::tree::c("Eq.refl", &[1]), [fty.clone(), xi.clone()]);
            out.push((
                forward(&ty, &x, &y, &h, motive, refl),
                c::tree::eq(fty, xi.clone(), yi.clone()),
            ));
        }
    }
    out
}

/// `C xs = C ys` (after head reduction) from each field's equation,
/// derived: `Eq.rec` along each field's proof in turn from `Eq.refl`.
fn same_constructor(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let Some(("Eq", [1], args)) = spine(goal) else {
        return None;
    };
    let [ty, x, y] = args.as_slice() else {
        return None;
    };
    let cx = CtorValue::of(k, st, l, x)?;
    let cy = CtorValue::of(k, st, l, y)?;
    if !std::ptr::eq(cx.ind, cy.ind) || cx.ctor != cy.ctor {
        return None;
    }
    let (tys, _) = cx.telescope(cx.ctor)?;
    if tys.iter().any(has_loose) || !cx.fields.iter().zip(&cy.fields).any(|(a, b)| a != b) {
        return None;
    }
    let ctor = konst(&cx.ind.ctors[cx.ctor].name);
    let made = |fields: Vec<c::TmTree>| apps(ctor.clone(), cx.params.iter().cloned().chain(fields));
    // `x = C ys_<i xs_>=i`, from `Eq.refl x` (x converts to `C xs`)
    let mut proof = apps(c::tree::c("Eq.refl", &[1]), [(*ty).clone(), (*x).clone()]);
    for i in 0..tys.len() {
        let (xi, yi) = (&cx.fields[i], &cy.fields[i]);
        if xi == yi {
            continue;
        }
        let p = derive_t(
            k,
            st,
            l,
            &c::tree::eq(tys[i].clone(), xi.clone(), yi.clone()),
        )?;
        let fields: Vec<c::TmTree> = (0..tys.len())
            .map(|j| match j.cmp(&i) {
                std::cmp::Ordering::Less => cy.fields[j].clone(),
                std::cmp::Ordering::Equal => c::TmTree::Bound { i: 1 },
                std::cmp::Ordering::Greater => cx.fields[j].clone(),
            })
            .collect();
        let body = c::tree::eq((*ty).clone(), (*x).clone(), made(fields));
        proof = forward(&tys[i], xi, yi, &p, body, proof);
    }
    Some(proof)
}

/// A record value written out (after head reduction): its shape and
/// field values.
fn record_value(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    t: &c::TmTree,
) -> Option<(c::ShapeTree, Vec<c::TmTree>)> {
    // a tuple's model is the tuple of its components' models
    // (`core.model.tuple`, as the kernel reads it)
    if let c::TmTree::Model { t: inner, r } = t
        && let c::TmTree::ShapeTy { s } = &**r
        && let c::ShapeTree::Record { name, fields } = s
        && name == "()"
    {
        let values = fields
            .iter()
            .map(|(f, fs)| {
                let field = c::TmTree::Field {
                    t: inner.clone(),
                    f: f.clone(),
                };
                let m = c::TmTree::Model {
                    t: Box::new(field.clone()),
                    r: Box::new(field_type(fs)),
                };
                // as the facts state it: the model the kernel reads (a
                // type parameter's model function applied, say), with the
                // component written as a field again
                let (mid, fid) = (c::tree::id(st, &m), c::tree::id(st, &field));
                match (k.as_read(st, l, &mid), k.as_read(st, l, &fid)) {
                    (Some(r), Some(fr)) => {
                        let (r, fr) = (c::tree::tree(st, r), c::tree::tree(st, fr));
                        match abstract_term(&r, &fr, 0) {
                            Some(a) if !has_loose_at(&r) => super::holes::instantiate(&a, &field),
                            _ => m,
                        }
                    }
                    _ => m,
                }
            })
            .collect();
        return Some((s.clone(), values));
    }
    match reduce_head(k, st, l, t).unwrap_or_else(|| t.clone()) {
        c::TmTree::Record { s, values } => Some((s, values)),
        _ => None,
    }
}

/// Whether `t` has a loose bound variable.
fn has_loose_at(t: &c::TmTree) -> bool {
    super::holes::unshift(t, u32::MAX).is_none()
}

/// The type of a record field of shape `s`.
fn field_type(s: &c::ShapeTree) -> c::TmTree {
    match s {
        c::ShapeTree::Scalar { r#type } => (**r#type).clone(),
        s => c::TmTree::ShapeTy { s: s.clone() },
    }
}

/// The fields of a record shape, by name and type.
fn record_fields_of(s: &c::ShapeTree, n: usize) -> Option<Vec<(String, c::TmTree)>> {
    match s {
        c::ShapeTree::Record { fields, .. } if fields.len() == n => Some(
            fields
                .iter()
                .map(|(f, s)| (f.clone(), field_type(s)))
                .collect(),
        ),
        _ => None,
    }
}

/// `x = y` between two values of one record shape (a tuple's model, say)
/// from each field's equation: `Eq.rec` along each field's proof in turn
/// from `Eq.refl x`, as [`same_constructor`] does for a constructor.
fn same_record(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let Some(("Eq", [1], args)) = spine(goal) else {
        return None;
    };
    let [ty, x, y] = args.as_slice() else {
        return None;
    };
    let (sx, xs) = record_value(k, st, l, x)?;
    let (sy, ys) = record_value(k, st, l, y)?;
    if sx != sy || xs.len() != ys.len() || xs == ys {
        return None;
    }
    let fields = record_fields_of(&sx, xs.len())?;
    let mut proof = apps(c::tree::c("Eq.refl", &[1]), [(*ty).clone(), (*x).clone()]);
    for i in 0..xs.len() {
        if xs[i] == ys[i] {
            continue;
        }
        let fty = &fields[i].1;
        // each field by the whole search: its facts are often halves of
        // the components' `<==>` gives
        let p = solve_t(
            k,
            st,
            l,
            &c::tree::eq(fty.clone(), xs[i].clone(), ys[i].clone()),
        )?;
        let values: Vec<c::TmTree> = (0..xs.len())
            .map(|j| match j.cmp(&i) {
                std::cmp::Ordering::Less => ys[j].clone(),
                std::cmp::Ordering::Equal => c::TmTree::Bound { i: 1 },
                std::cmp::Ordering::Greater => xs[j].clone(),
            })
            .collect();
        let made = c::TmTree::Record {
            s: sx.clone(),
            values,
        };
        let body = c::tree::eq((*ty).clone(), (*x).clone(), made);
        proof = forward(fty, &xs[i], &ys[i], &p, body, proof);
    }
    Some(proof)
}

/// The field equations of the equations in scope between values of one
/// record shape: field `f` of `x = y` is `x.f = y.f`, along the equation
/// from `Eq.refl x.f`.
fn record_fields_of_equations(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> Vec<(c::TmTree, c::TmTree)> {
    let mut out = vec![];
    for (h, b) in facts(st, l) {
        let Some(("Eq", [1], args)) = spine(&b) else {
            continue;
        };
        let [ty, x, y] = args.as_slice() else {
            continue;
        };
        let Some((sx, xs)) = record_value(k, st, l, x) else {
            continue;
        };
        let Some((sy, ys)) = record_value(k, st, l, y) else {
            continue;
        };
        if sx != sy || xs.len() != ys.len() {
            continue;
        }
        let Some(fields) = record_fields_of(&sx, xs.len()) else {
            continue;
        };
        for (i, (f, fty)) in fields.into_iter().enumerate() {
            if xs[i] == ys[i] {
                continue;
            }
            let body = c::tree::eq(
                fty.clone(),
                xs[i].clone(),
                c::TmTree::Field {
                    t: Box::new(c::TmTree::Bound { i: 1 }),
                    f,
                },
            );
            let refl = apps(c::tree::c("Eq.refl", &[1]), [fty.clone(), xs[i].clone()]);
            out.push((
                forward(ty, x, y, &h, body, refl),
                c::tree::eq(fty, xs[i].clone(), ys[i].clone()),
            ));
        }
    }
    out
}

/// `False` from a fact that is a closed comparison its decider refutes,
/// or an implication from a fact in scope to one (the half of a `<==>`
/// whose other side the facts decide): the decider's `refute` lemma at
/// `Eq.refl false`, which the kernel checks by computing
/// (`logic.hole.compute`).
fn refuted(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
) -> Option<c::TmTree> {
    let falsity = prop(st, &konst("False"));
    for (h, u) in facts(st, l) {
        let (h, p) = match &u {
            c::TmTree::Pi { domain, body } => {
                let Some(q) = super::holes::unshift(body, 1) else {
                    continue;
                };
                if !closed(&q) || decider(&q).is_none() {
                    continue;
                }
                let Some(a) = fact_t(k, st, l, domain) else {
                    continue;
                };
                (apps(h, [a]), q)
            }
            u if closed(u) && decider(u).is_some() => (h, u.clone()),
            _ => continue,
        };
        let not = c::TmTree::Pi {
            domain: Box::new(p),
            body: Box::new(konst("False")),
        };
        let Some(r) = compute(&not) else {
            continue;
        };
        let proof = apps(r, [h]);
        if has_type(k, st, l, &proof, &falsity) {
            return Some(proof);
        }
    }
    None
}

/// Any other goal from `False` by contradictory facts in scope
/// ([`contradiction`], [`constructors_differ`]): `False.elim`.
fn ex_falso(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    let falsity = konst("False");
    if *goal == falsity {
        return None;
    }
    // directly, so that this step, tried at every goal, never searches
    let p = decided_both_ways(k, st, l, true)
        .or_else(|| constructors_differ(k, st, l, &falsity))
        .or_else(|| refuted(k, st, l))?;
    Some(apps(c::tree::c("False.elim", &[0]), [goal.clone(), p]))
}

fn absurd(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    goal: &c::TmTree,
) -> Option<c::TmTree> {
    for (n, b) in facts(st, l) {
        let Some(p) = negation(&b) else {
            continue;
        };
        let Some(proof) = fact_t(k, st, l, &p.clone()) else {
            continue;
        };
        let falsity = c::tree::app(n, proof);
        if *goal == konst("False") {
            return Some(falsity);
        }
        return Some(apps(
            c::tree::c("False.elim", &[0]),
            [goal.clone(), falsity],
        ));
    }
    None
}
