//! Universal propositions use ordinary dependent function types. Source proof
//! applications remain explicit; no quantified fact is instantiated by search.
use super::*;

impl Context<'_> {
    pub(super) fn logical_forall(&mut self, expression: Node<'_>) -> Result<Term> {
        if expression.child(K::Forall).is_none() {
            return Err(unsupported(expression, "this existential proposition"));
        }
        let old = self.parameters.len();
        let locals = self.local_values.clone();
        let result = (|| {
            let params = expression
                .child(K::Params)
                .map(children)
                .unwrap_or_default();
            for param in params {
                let name = param
                    .child(K::IdentPat)
                    .and_then(|p| p.child(K::Ident))
                    .ok_or_else(|| unsupported(param, "this quantified binding pattern"))?;
                let annotation = param
                    .children()
                    .skip_while(|n| n.kind() != K::Colon)
                    .skip(1)
                    .find(|n| !n.is_token())
                    .ok_or_else(|| {
                        unsupported(param, "a quantified variable without its logical type")
                    })?;
                let ty = self.ty(annotation)?;
                if self.check(ty.clone(), Term::Sort { level: 0 }) {
                    // These share a kernel representation with implication.
                    // Preserve the no-implicit-instantiation boundary until
                    // source quantifier provenance follows proof-domain facts.
                    return Err(unsupported(annotation, "quantification over proof values"));
                }
                if !matches!(self.infer(ty.clone(), annotation)?, Term::Sort { .. }) {
                    return Err(self.mismatch(annotation));
                }
                self.remember_model(name.index(), Some(annotation), None);
                self.parameters.push((name.index(), ty));
            }
            let body = *children(expression)
                .last()
                .ok_or_else(|| unsupported(expression, "this universal proposition"))?;
            let proposition = self.expr(body)?;
            if !self.check(proposition.clone(), Term::Sort { level: 0 }) {
                return Err(self.mismatch(body));
            }
            if self.local_values != locals {
                return Err(unsupported(
                    body,
                    "a quantified proposition updating an outer proof binding",
                ));
            }
            Ok(self.close_from(old, proposition, false))
        })();
        self.parameters.truncate(old);
        self.local_values = locals;
        result
    }
}
