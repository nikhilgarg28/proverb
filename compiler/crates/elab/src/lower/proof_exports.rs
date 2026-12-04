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
    (matches!(value.kind(), K::Block | K::IfExpr) && runtime_effect(checked, body, value))
        .then_some(value)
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

/// Branch tails have their own export markers. Prefix statements and condition
/// subexpressions are collected separately so hidden proofs are still checked.
pub(super) fn prefixes(value: Node<'_>) -> Vec<Node<'_>> {
    let value = unparen(value);
    match value.kind() {
        K::Block => {
            let (mut statements, tail) = parts(value);
            if let Some(tail) = tail {
                statements.extend(prefixes(tail));
            }
            statements
        }
        K::IfExpr => {
            let mut nodes = vec![];
            for child in value.children().filter(|n| !n.is_token()) {
                if matches!(child.kind(), K::Block | K::IfExpr) {
                    nodes.extend(prefixes(child));
                } else {
                    nodes.push(child);
                }
            }
            nodes
        }
        _ => vec![],
    }
}

impl<'a> Lw<'a> {
    /// Enumerate the explicit value leaves before lowering. Coverage is a
    /// bijection between these AST leaves and markers, not merely one marker
    /// somewhere in a declaration with several branches.
    pub(super) fn proof_export_values(&self, value: Node<'a>) -> R<Vec<u32>> {
        let value = unparen(value);
        match value.kind() {
            K::Block => match parts(value).1 {
                Some(tail) => self.proof_export_values(tail),
                None => Ok(vec![]),
            },
            K::IfExpr => {
                let mut leaves = vec![];
                for branch in value
                    .children()
                    .filter(|n| matches!(n.kind(), K::Block | K::IfExpr))
                {
                    leaves.extend(self.proof_export_values(branch)?);
                }
                Ok(leaves)
            }
            _ if self
                .body
                .exprs
                .get(&value.index())
                .is_some_and(|ty| matches!(self.tys.kind(*ty), Kind::Never)) =>
            {
                Ok(vec![])
            }
            _ => Ok(vec![value.index()]),
        }
    }

    pub(super) fn proof_value(
        &mut self,
        statement: Node<'a>,
        value: Node<'a>,
        target: u32,
    ) -> R<bool> {
        let value = unparen(value);
        match value.kind() {
            K::Block => self.proof_block(statement, value, target),
            K::IfExpr => self.proof_conditional(statement, value, target),
            _ if self
                .body
                .exprs
                .get(&value.index())
                .is_some_and(|ty| matches!(self.tys.kind(*ty), Kind::Never)) =>
            {
                self.effect(value)?;
                Ok(false)
            }
            _ => {
                self.proof_event(
                    ProofEvent::Export {
                        statement: statement.index(),
                        value: value.index(),
                        target,
                    },
                    value.span(),
                )?;
                Ok(true)
            }
        }
    }

    fn proof_arm(&mut self, statement: Node<'a>, value: Node<'a>, target: u32) -> R<(Stmt, bool)> {
        self.open();
        let continues = self.proof_value(statement, value, target)?;
        Ok((self.end_branch(!continues), !continues))
    }

    fn proof_conditional(&mut self, statement: Node<'a>, value: Node<'a>, target: u32) -> R<bool> {
        let cond = exprs(value)
            .into_iter()
            .find(|n| n.kind() != K::Block)
            .ok_or_else(|| ny(value.span(), "here", "this proof-valued `if`"))?;
        let condition = self.operand(cond)?;
        let yes = value
            .child(K::Block)
            .ok_or_else(|| ny(value.span(), "here", "this proof-valued `if`"))?;
        let no = value
            .children()
            .skip_while(|n| n.kind() != K::Else)
            .find(|n| matches!(n.kind(), K::Block | K::IfExpr))
            .ok_or_else(|| ny(value.span(), "here", "a proof-valued `if` without `else`"))?;
        let before = self.deferred.clone();
        self.settle();
        let opened = self.opened.clone();
        let (yes, yes_ended) = self.proof_arm(statement, yes, target)?;
        let after_yes = std::mem::replace(&mut self.deferred, before.clone());
        let open_yes = std::mem::replace(&mut self.opened, opened.clone());
        let (no, no_ended) = self.proof_arm(statement, no, target)?;
        let after_no = std::mem::replace(&mut self.deferred, before.clone());
        let open_no = std::mem::replace(&mut self.opened, opened.clone());
        self.deferred = meet(
            [(after_yes, yes_ended), (after_no, no_ended)]
                .into_iter()
                .filter(|(_, ended)| !ended)
                .map(|(state, _)| state)
                .collect(),
        )
        .unwrap_or(before);
        let reaching = [(open_yes, yes_ended), (open_no, no_ended)]
            .into_iter()
            .filter(|(_, ended)| !ended)
            .map(|(state, _)| state)
            .collect();
        self.opened = self.agree(last_token(value), reaching)?.unwrap_or(opened);
        let continues = !yes_ended || !no_ended;
        self.emit_conditional(condition, yes, no, continues, value.span())?;
        Ok(continues)
    }

    pub(super) fn proof_block(
        &mut self,
        statement: Node<'a>,
        block: Node<'a>,
        target: u32,
    ) -> R<bool> {
        let (prefix, tail) = parts(block);
        self.open();
        let entered = self.proof_enter(block)?;
        let mut continuing = true;
        for (i, item) in prefix.iter().enumerate() {
            if !self.statement(*item)? {
                let mut rest = prefix[i + 1..].to_vec();
                rest.extend(tail);
                reject_unvisited_proofs(self.resolved, self.checked, self.body, self.file, &rest)?;
                continuing = false;
                break;
            }
        }
        if continuing {
            let tail = tail.ok_or_else(|| {
                ny(
                    block.span(),
                    "this block",
                    "a proof block without a final proof value",
                )
            })?;
            continuing = self.proof_value(statement, tail, target)?;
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
