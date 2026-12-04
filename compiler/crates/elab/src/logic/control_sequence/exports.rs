//! Explicit proof values belong to their declaration's enclosing lexical scope.
use super::*;

pub(super) fn retain_binding(
    cx: &mut Context<'_>,
    scopes: &mut SourceScopes,
    target: u32,
    statement: Node<'_>,
) -> Result<()> {
    if statement.kind() != K::LetStmt {
        return Ok(()); // Existing bindings retain their original owner and slot.
    }
    let token = statement
        .child(K::IdentPat)
        .and_then(|n| n.child(K::Ident))
        .ok_or_else(|| unsupported(statement, "this logical binding pattern"))?
        .index();
    let first_inner = if target == 0 {
        0
    } else {
        scopes
            .iter()
            .position(|(scope, _, _)| *scope == target)
            .ok_or_else(|| {
                unsupported(
                    statement,
                    "an exported proof without its outer lexical scope",
                )
            })?
            + 1
    };
    let position = scopes
        .get(first_inner)
        .ok_or_else(|| unsupported(statement, "a proof export outside its initializer block"))?
        .1;
    let binding = cx
        .local_values
        .pop()
        .filter(|(name, _, _)| *name == token)
        .ok_or_else(|| unsupported(statement, "an exported proof without its checked value"))?;
    cx.local_values.insert(position, binding);
    for (_, start, _) in &mut scopes[first_inner..] {
        *start += 1;
    }
    Ok(())
}

pub(super) fn event(statement: Node<'_>, target: u32, ty: Term, proof: Term) -> Result<EventKind> {
    let id = statement
        .child(K::IdentPat)
        .and_then(|n| n.child(K::Ident))
        .ok_or_else(|| unsupported(statement, "this logical binding pattern"))?
        .index();
    Ok(EventKind::ExportProof {
        target,
        id,
        ty,
        proof,
    })
}
