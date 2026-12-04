//! A proof-valued block runs its prefix, exports only its value, then cleans up.
use super::*;

fn unparen(mut value: Node<'_>) -> Node<'_> {
    while value.kind() == K::ParenExpr {
        let Some(inner) = first_expr(value) else {
            break;
        };
        value = inner;
    }
    value
}

pub(super) fn initializer<'a>(
    resolved: &Resolved,
    checked: &Checked,
    body: &Body,
    file: FileId,
    statement: Node<'a>,
) -> Option<Node<'a>> {
    let value = if statement.kind() == K::LetStmt {
        statement
            .children()
            .skip_while(|n| n.kind() != K::Eq)
            .skip(1)
            .find(|n| !n.is_token())?
    } else {
        crate::logic::proof_assignment_value(resolved, file, statement)
            .or_else(|| first_expr(statement))?
    };
    let value = unparen(value);
    (value.kind() == K::Block && runtime_effect(checked, body, value)).then_some(value)
}

/// Pure logical blocks retain their checked logical evaluator. This predicate
/// only selects a lowering route: neither route admits an unchecked expression.
fn runtime_effect(checked: &Checked, body: &Body, node: Node<'_>) -> bool {
    match node.kind() {
        K::ProveExpr | K::UnfoldExpr | K::ProofType | K::RewriteStmt | K::FnItem => return false,
        K::CallExpr | K::MethodCall => {
            if !body
                .calls
                .get(&node.index())
                .is_some_and(|call| checked.sigs.fns[call.function.0 as usize].logic)
            {
                return true;
            }
        }
        K::AssignExpr
        | K::IfExpr
        | K::MatchExpr
        | K::ReturnExpr
        | K::BreakExpr
        | K::ContinueExpr
        | K::LoopExpr
        | K::WhileExpr
        | K::ForExpr => return true,
        K::PrefixExpr if node.child(K::Amp).is_some() => return true,
        _ => {}
    }
    node.children()
        .filter(|n| !n.is_token())
        .any(|n| runtime_effect(checked, body, n))
}

fn parts(block: Node<'_>) -> (Vec<Node<'_>>, Option<Node<'_>>) {
    let mut statements: Vec<_> = block.children().filter(|n| !n.is_token()).collect();
    let tail = statements
        .last()
        .copied()
        .filter(|n| n.kind() == K::ExprStmt && n.child(K::Semi).is_none());
    if tail.is_some() {
        statements.pop();
    }
    (statements, tail.and_then(first_expr).map(unparen))
}

/// The final expression has its own export marker, not a second statement marker.
pub(super) fn prefixes(block: Node<'_>) -> Vec<Node<'_>> {
    let (mut statements, tail) = parts(block);
    if let Some(tail) = tail.filter(|n| n.kind() == K::Block) {
        statements.extend(prefixes(tail));
    }
    statements
}

impl<'a> Lw<'a> {
    pub(super) fn proof_block(
        &mut self,
        statement: Node<'a>,
        block: Node<'a>,
        target: u32,
    ) -> R<bool> {
        let (prefix, tail) = parts(block);
        let tail = tail.ok_or_else(|| {
            ny(
                block.span(),
                "this block",
                "a proof block without a final proof value",
            )
        })?;
        self.open();
        let entered = self.proof_enter(block)?;
        let mut continuing = true;
        for (i, item) in prefix.iter().enumerate() {
            if !self.statement(*item)? {
                let mut rest = prefix[i + 1..].to_vec();
                rest.push(tail);
                reject_unvisited_proofs(self.resolved, self.checked, self.body, self.file, &rest)?;
                continuing = false;
                break;
            }
        }
        if continuing {
            if tail.kind() == K::Block {
                continuing = self.proof_block(statement, tail, target)?;
            } else {
                self.proof_event(
                    ProofEvent::Export {
                        statement: statement.index(),
                        value: tail.index(),
                        target,
                    },
                    tail.span(),
                )?;
            }
        }
        if continuing {
            let depth = self.scopes.len();
            self.release(depth, block_end(block), true)?;
            self.aliases.retain(|a| a.depth < depth);
        }
        self.proof_leave(block, entered, !continuing)?;
        let code = self.close(!continuing);
        self.emit(code);
        Ok(continuing)
    }
}
