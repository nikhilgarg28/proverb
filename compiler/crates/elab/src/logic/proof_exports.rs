//! Check only the explicit value after a mixed block's runtime prefix has run.
use super::*;

impl Context<'_> {
    pub(super) fn exported_proof(
        &mut self,
        statement: Node<'_>,
        value: Node<'_>,
    ) -> Result<(Term, Term)> {
        if let Some((token, annotation, _)) = kept::assignment(self.resolved, self.file, statement)
        {
            let position = self
                .local_values
                .iter()
                .rposition(|(name, _, _)| *name == token)
                .ok_or_else(|| {
                    unsupported(
                        statement,
                        "a kept proof without its initialized declaration",
                    )
                })?;
            let ty = self.ty(annotation)?;
            let proof = self.logical_value(value, &ty, annotation)?;
            self.local_values[position] = (token, proof.clone(), self.parameters.len());
            return Ok((ty, proof));
        }
        if statement.kind() == K::ExprStmt {
            let proof = self.expr(value)?;
            let ty = self.infer(proof.clone(), value)?;
            if !self.check(ty.clone(), Term::Sort { level: 0 }) {
                return Err(unsupported(
                    value,
                    "a non-proof value in runtime proof code",
                ));
            }
            return Ok((ty, proof));
        }
        let name = statement
            .child(K::IdentPat)
            .and_then(|n| n.child(K::Ident))
            .ok_or_else(|| unsupported(statement, "this logical binding pattern"))?;
        let annotation = statement
            .children()
            .skip_while(|n| n.kind() != K::Colon)
            .skip(1)
            .find(|n| !n.is_token());
        let (ty, proof) = if let Some(annotation) = annotation {
            let ty = self.ty(annotation)?;
            let proof = self.logical_value(value, &ty, annotation)?;
            (ty, proof)
        } else {
            let proof = self.expr(value)?;
            let ty = self.infer(proof.clone(), value)?;
            (ty, proof)
        };
        if !self.check(ty.clone(), Term::Sort { level: 0 }) {
            return Err(unsupported(
                value,
                "a non-proof value exported from runtime proof code",
            ));
        }
        self.local_values
            .push((name.index(), proof.clone(), self.parameters.len()));
        Ok((ty, proof))
    }
}
