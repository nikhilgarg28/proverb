use super::*;

/// Re-read a represented pure condition at its actual exit. Complementary
/// orders come from the primitive comparison contract; no new arithmetic axiom
/// or implicit opening is introduced. Every candidate still needs a checked
/// proof in the current source context.
fn goal(cx: &mut Context<'_>, mut syntax: Node<'_>, positive: bool) -> Option<Term> {
    while syntax.kind() == K::ParenExpr {
        syntax = one(syntax).ok()?;
    }
    let op = syntax
        .children()
        .filter(|n| n.is_token())
        .map(|n| n.text(cx.text))
        .collect::<String>();
    if syntax.kind() == K::PrefixExpr && op == "!" {
        return goal(cx, one(syntax).ok()?, !positive);
    }
    if syntax.kind() == K::BinExpr {
        let operands = children(syntax);
        if operands.len() != 2 {
            return None;
        }
        if matches!(op.as_str(), "&&" | "||") {
            let left = goal(cx, operands[0], positive)?;
            let right = goal(cx, operands[1], positive)?;
            let conjunction = (op == "&&") == positive;
            return Some(apps(
                c(if conjunction { "And" } else { "Or" }),
                [left, right],
            ));
        }
        let a = cx.expr(operands[0]).ok()?;
        let b = cx.expr(operands[1]).ok()?;
        let ty = cx.infer(a.clone(), operands[0]).ok()?;
        if ty != cx.infer(b.clone(), operands[1]).ok()? {
            return None;
        }
        if matches!(op.as_str(), "<" | ">" | "<=" | ">=") && ty == c("Nat") {
            let (left, right, strict) = match (op.as_str(), positive) {
                ("<", true) | (">=", false) => (a, b, true),
                (">", true) | ("<=", false) => (b, a, true),
                ("<=", true) | (">", false) => (a, b, false),
                _ => (b, a, false),
            };
            return Some(apps(
                c("Nat.le"),
                [
                    if strict {
                        app(c("Nat.succ"), left)
                    } else {
                        left
                    },
                    right,
                ],
            ));
        }
        if matches!(op.as_str(), "==" | "!=") && (ty == c("Nat") || ty == c("Bool")) {
            let equality = equality(ty, a, b);
            return Some(if positive == (op == "==") {
                equality
            } else {
                pi(equality, c("False"))
            });
        }
    }
    let term = cx.expr(syntax).ok()?;
    let ty = cx.infer(term.clone(), syntax).ok()?;
    if ty == c("Bool") {
        Some(equality(
            c("Bool"),
            term,
            c(if positive { "Bool.true" } else { "Bool.false" }),
        ))
    } else if ty == (Term::Sort { level: 0 }) {
        Some(if positive { term } else { pi(term, c("False")) })
    } else {
        None
    }
}
pub(super) fn failed(cx: &mut Context<'_>, index: u32) -> Option<(Term, Term)> {
    let syntax = cx.resolved.world.file(cx.file).parsed.tree.node(index);
    let goal = goal(cx, syntax, false)?;
    cx.proof(&goal).map(|proof| (goal, proof))
}

/// A short-circuit expression may compute a primitive comparison on only one
/// path. Its conditional fact need not survive the intermediate source join.
/// Prove the implicit exit predicate under each actual path, then admit only
/// their common current-value proposition through the checked join helper.
/// This does not reopen source proof holes or make arbitrary branch facts visible.
pub(super) fn from_paths(
    replay: &Replay<'_, '_>,
    cx: &mut Context<'_>,
    current: &mut join::FlowState,
    index: u32,
) -> Option<(Term, Term)> {
    // An effectful call has no logical term to re-evaluate here. Avoid cloning
    // its contexts merely to rediscover that missing representation per path.
    let syntax = cx.resolved.world.file(cx.file).parsed.tree.node(index);
    goal(cx, syntax, false)?;
    let saved = Saved::new(cx);
    let names = cx
        .parameters
        .iter()
        .take(replay.initial)
        .map(|(id, _)| *id)
        .collect::<Vec<_>>();
    let mut facts = Vec::with_capacity(current.predecessors.len());
    for point in &current.predecessors {
        cx.parameters = point
            .state
            .domains
            .iter()
            .enumerate()
            .map(|(i, ty)| (names.get(i).copied().unwrap_or(u32::MAX), ty.clone()))
            .collect();
        cx.local_values.clear();
        cx.rewrites.clear();
        cx.join_rewrites.clear();
        cx.join_conditions = None;
        replay.runtime(cx, &point.state);
        replay.visible(cx, &point.source);
        facts.push(failed(cx, index));
    }
    saved.restore(cx);
    if facts.is_empty() || facts.iter().any(Option::is_none) {
        return None;
    }
    let extended = kernel::condition::retain(&mut cx.environment, current.clone(), &facts).ok()?;
    let fact = extended.joined.point.source.facts.last()?;
    let result = (fact.ty.clone(), fact.proof.clone());
    *current = extended;
    // The new proposition binder shifts every shared source capture once.
    cx.parameters = current
        .joined
        .point
        .state
        .domains
        .iter()
        .enumerate()
        .map(|(i, ty)| (names.get(i).copied().unwrap_or(u32::MAX), ty.clone()))
        .collect();
    replay.runtime(cx, &current.joined.point.state);
    replay.visible(cx, &current.joined.point.source);
    Some(result)
}
