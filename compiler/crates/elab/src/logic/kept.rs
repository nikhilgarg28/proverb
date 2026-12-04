//! Explicit proof templates are re-read at the current place versions on each
//! assignment. Stored proof values themselves retain their original captures.
use super::*;

/// Locate the immediate declaration containing a simple binding token. This
/// walks its enclosing syntax, not every statement in the file or function.
pub(super) fn template<'a>(resolved: &'a Resolved, file: FileId, token: u32) -> Option<Node<'a>> {
    let tree = &resolved.world.file(file).parsed.tree;
    let name = tree.node(token);
    let declaration = (0..token).rev().map(|i| tree.node(i)).find(|node| {
        !node.is_token()
            && node.kind() != K::IdentPat
            && node.span().start <= name.span().start
            && node.span().end >= name.span().end
    })?;
    if declaration.kind() != K::LetStmt {
        return None;
    }
    let pattern = declaration.child(K::IdentPat)?;
    if pattern.child(K::Ident)?.index() != token || pattern.child(K::Mut).is_none() {
        return None;
    }
    declaration.child(K::ProofType)
}

pub(super) fn assignment<'a>(
    resolved: &'a Resolved,
    file: FileId,
    statement: Node<'a>,
) -> Option<(u32, Node<'a>, Node<'a>)> {
    if statement.kind() != K::ExprStmt {
        return None;
    }
    let mut expression = children(statement).into_iter().next()?;
    while expression.kind() == K::ParenExpr {
        expression = children(expression).into_iter().next()?;
    }
    if expression.kind() != K::AssignExpr || expression.child(K::Eq).is_none() {
        return None;
    }
    let parts = children(expression);
    let [left, right] = parts.as_slice() else {
        return None;
    };
    let mut left = *left;
    while left.kind() == K::ParenExpr {
        left = children(left).into_iter().next()?;
    }
    if left.kind() != K::PathExpr {
        return None;
    }
    let segments = children(left);
    let [segment] = segments.as_slice() else {
        return None;
    };
    let token = segment.child(K::Ident)?;
    let Some(Def::Local(local)) = resolved_at(resolved, file, token.index()) else {
        return None;
    };
    if local.kind != proverb_resolve::LocalKind::Let {
        return None;
    }
    Some((local.decl, template(resolved, file, local.decl)?, *right))
}

impl Context<'_> {
    pub(super) fn assign_kept(&mut self, statement: Node<'_>) -> Result<Option<(Term, Term)>> {
        let Some((token, annotation, expression)) = assignment(self.resolved, self.file, statement)
        else {
            return Ok(None);
        };
        let Some(position) = self
            .local_values
            .iter()
            .rposition(|(name, _, _)| *name == token)
        else {
            return Err(unsupported(
                statement,
                "a kept proof without its initialized declaration",
            ));
        };
        let proposition = self.ty(annotation)?;
        let proof = self.logical_value(expression, &proposition, annotation)?;
        // Replacing the existing binding, rather than appending an inner-scope
        // value, is what explicitly exports an update to an outer proof binding.
        self.local_values[position] = (token, proof.clone(), self.parameters.len());
        Ok(Some((proposition, proof)))
    }
}
