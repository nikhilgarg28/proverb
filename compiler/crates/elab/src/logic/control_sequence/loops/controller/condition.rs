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
