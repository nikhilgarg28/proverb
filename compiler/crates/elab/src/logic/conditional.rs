//! Logical Boolean elimination. Each arm discharges its own condition equation;
//! neither its anonymous facts nor its rewrite directives escape the expression.
use super::*;

/// Remove an unused local binder from a term or inferred result type. An
/// occurrence of the binder makes removal fail; all nested scopes are retained.
pub(super) fn outer_type(term: &Term, depth: u32) -> Option<Term> {
    Some(match term {
        Term::Bound { index } if *index == depth => return None,
        Term::Bound { index } if *index > depth => Term::Bound { index: index - 1 },
        Term::App { r#fn, arg } => app(outer_type(r#fn, depth)?, outer_type(arg, depth)?),
        Term::Lam { domain, body } => lam(outer_type(domain, depth)?, outer_type(body, depth + 1)?),
        Term::Pi { domain, body } => pi(outer_type(domain, depth)?, outer_type(body, depth + 1)?),
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(outer_type(r#type, depth)?),
            value: Box::new(outer_type(value, depth)?),
            body: Box::new(outer_type(body, depth + 1)?),
        },
        _ => term.clone(),
    })
}

impl Context<'_> {
    pub(super) fn logical_conditional(
        &mut self,
        node: Node<'_>,
        expected: Option<&Term>,
    ) -> Result<Term> {
        let nodes = children(node);
        let [condition_node, yes, no] = nodes.as_slice() else {
            return Err(unsupported(
                node,
                "a logical conditional without two result arms",
            ));
        };
        let condition = self.expr(*condition_node)?;
        if !self.check(condition.clone(), c("Bool")) {
            if self.check(condition.clone(), Term::Sort { level: 0 }) {
                return Err(unsupported(
                    *condition_node,
                    "a proposition-valued logical condition",
                ));
            }
            return Err(self.mismatch(*condition_node));
        }
        let depth = self.parameters.len();
        let local_values = self.local_values.clone();
        let rewrites = self.rewrites.len();
        let equations = self.join_rewrites.len();
        let result = (|| {
            let mut result_type = expected.cloned();
            let mut arms = Vec::new();
            // Infer from the first source arm; Bool.rec receives false first.
            for (tag, branch) in [(true, *yes), (false, *no)] {
                let selected = c(if tag { "Bool.true" } else { "Bool.false" });
                let guard = apps(
                    cu("Eq", vec![1]),
                    [c("Bool"), condition.clone(), selected.clone()],
                );
                self.parameters.push((u32::MAX, guard.clone()));
                self.join_rewrites.push(opening::Rewrite {
                    left: traits::shifted(&condition, 1, 0),
                    right: selected,
                    ty: c("Bool"),
                    equation: Term::Bound { index: 0 },
                    level: 1,
                    parameters: self.parameters.len(),
                });
                let value = if let Some(ty) = &result_type {
                    self.logical_value(branch, &traits::shifted(ty, 1, 0), branch)?
                } else {
                    let value = self.expr(branch)?;
                    let ty = self.infer(value.clone(), branch)?;
                    let outside = outer_type(&ty, 0).ok_or_else(|| {
                        unsupported(
                            branch,
                            "a logical conditional result type depending on its branch proof",
                        )
                    })?;
                    result_type = Some(outside);
                    value
                };
                if self.local_values != local_values {
                    return Err(unsupported(
                        branch,
                        "a logical conditional updating an outer proof binding",
                    ));
                }
                arms.push(lam(guard, value));
                self.parameters.truncate(depth);
                self.rewrites.truncate(rewrites);
                self.join_rewrites.truncate(equations);
            }
            let ty = result_type.unwrap();
            let Term::Sort { level } = self.infer(ty.clone(), node)? else {
                return Err(self.mismatch(node));
            };
            let motive = lam(
                c("Bool"),
                pi(
                    apps(
                        cu("Eq", vec![1]),
                        [
                            c("Bool"),
                            traits::shifted(&condition, 1, 0),
                            Term::Bound { index: 0 },
                        ],
                    ),
                    traits::shifted(&ty, 2, 0),
                ),
            );
            let chosen = apps(
                cu("Bool.rec", vec![level]),
                [
                    motive,
                    arms.remove(1),
                    arms.remove(0),
                    condition.clone(),
                    apps(cu("Eq.refl", vec![1]), [c("Bool"), condition]),
                ],
            );
            self.convert(chosen, &ty).ok_or_else(|| self.mismatch(node))
        })();
        self.parameters.truncate(depth);
        self.local_values = local_values;
        self.rewrites.truncate(rewrites);
        self.join_rewrites.truncate(equations);
        result
    }
}
