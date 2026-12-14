//! Checked applications of the standard equality lemmas. These are ordinary
//! Eq.rec proof terms, not kernel declarations or assumptions. Source lookup
//! must identify the actual standard name before this elaboration is used.
use super::*;
use traits::shifted;

pub(super) fn helper_name(def: Option<Def>) -> Option<&'static str> {
    let Some(Def::Planned(id)) = def else {
        return None;
    };
    let (name, module, _) = proverb_resolve::names::PLANNED[id as usize];
    (module == "logical" && matches!(name, "sym" | "trans" | "congr" | "subst")).then_some(name)
}

fn eq(level: u32, ty: Term, left: Term, right: Term) -> Term {
    apps(cu("Eq", vec![level]), [ty, left, right])
}
fn refl(level: u32, ty: Term, value: Term) -> Term {
    apps(cu("Eq.refl", vec![level]), [ty, value])
}
struct Equation {
    level: u32,
    ty: Term,
    left: Term,
    right: Term,
    proof: Term,
}
impl Equation {
    /// Substitute along the equation in an ordinary proposition-valued motive.
    fn substitute(&self, predicate: Term, proof: Term) -> Term {
        let motive = lam(
            self.ty.clone(),
            lam(
                eq(
                    self.level,
                    shifted(&self.ty, 1, 0),
                    shifted(&self.left, 1, 0),
                    Term::Bound { index: 0 },
                ),
                app(shifted(&predicate, 2, 0), Term::Bound { index: 1 }),
            ),
        );
        apps(
            cu("Eq.rec", vec![0, self.level]),
            [
                self.ty.clone(),
                self.left.clone(),
                motive,
                proof,
                self.right.clone(),
                self.proof.clone(),
            ],
        )
    }
}
impl Context<'_> {
    fn equation(&mut self, expression: Node<'_>) -> Result<Equation> {
        let proof = self.expr(expression)?;
        let ty = runtime::substitute_binders(&self.infer(proof.clone(), expression)?);
        let mut head = &ty;
        let mut arguments = vec![];
        while let Term::App { r#fn, arg } = head {
            arguments.push((**arg).clone());
            head = r#fn;
        }
        arguments.reverse();
        let (Term::Constant { name, levels }, [ty, left, right]) = (head, arguments.as_slice())
        else {
            return Err(self.mismatch(expression));
        };
        if name != "Eq" || levels.len() != 1 {
            return Err(self.mismatch(expression));
        }
        Ok(Equation {
            level: levels[0],
            ty: ty.clone(),
            left: left.clone(),
            right: right.clone(),
            proof,
        })
    }
    pub(super) fn equality_helper(
        &mut self,
        call: Node<'_>,
        target: Node<'_>,
    ) -> Result<Option<Term>> {
        if target.kind() != K::PathExpr {
            return Ok(None);
        }
        let segments: Vec<_> = target
            .children()
            .filter(|n| n.kind() == K::PathSeg)
            .collect();
        let Some(token) = segments.last().and_then(|s| s.child(K::Ident)) else {
            return Ok(None);
        };
        let Some(name) = helper_name(resolved_at(self.resolved, self.file, token.index())) else {
            return Ok(None);
        };
        if target.child(K::ValueArgs).is_some()
            || segments
                .iter()
                .any(|s| s.child(K::GenericArgs).is_some() || s.child(K::ValueArgs).is_some())
        {
            return Err(unsupported(
                target,
                "explicit arguments on this equality lemma",
            ));
        }
        let args = call.child(K::Args).map(children).unwrap_or_default();
        let arity = match name {
            "sym" => 1,
            "subst" => 3,
            _ => 2,
        };
        if args.len() != arity {
            return Err(self.mismatch(call));
        }
        let e = self.equation(args[0])?;
        let value = match name {
            "sym" => {
                let p = lam(
                    e.ty.clone(),
                    eq(
                        e.level,
                        shifted(&e.ty, 1, 0),
                        Term::Bound { index: 0 },
                        shifted(&e.left, 1, 0),
                    ),
                );
                e.substitute(p, refl(e.level, e.ty.clone(), e.left.clone()))
            }
            "trans" => {
                let f = self.equation(args[1])?;
                let expected = eq(e.level, e.ty.clone(), e.right.clone(), f.right.clone());
                if !self.check(f.proof.clone(), expected) {
                    return Err(self.mismatch(args[1]));
                }
                let p = lam(
                    e.ty.clone(),
                    eq(
                        e.level,
                        shifted(&e.ty, 1, 0),
                        shifted(&e.left, 1, 0),
                        Term::Bound { index: 0 },
                    ),
                );
                f.substitute(p, e.proof)
            }
            "congr" => {
                let f = self.expr(args[1])?;
                let left = app(f.clone(), e.left.clone());
                let result_ty = self.infer(left.clone(), args[1])?;
                let Term::Sort { level } = self.infer(result_ty.clone(), args[1])? else {
                    return Err(self.mismatch(args[1]));
                };
                if !self.check(f.clone(), pi(e.ty.clone(), shifted(&result_ty, 1, 0))) {
                    return Err(self.mismatch(args[1]));
                }
                let p = lam(
                    e.ty.clone(),
                    eq(
                        level,
                        shifted(&result_ty, 1, 0),
                        shifted(&left, 1, 0),
                        app(shifted(&f, 1, 0), Term::Bound { index: 0 }),
                    ),
                );
                e.substitute(p, refl(level, result_ty, left))
            }
            "subst" => {
                let predicate = self.expr(args[1])?;
                if !self.check(predicate.clone(), pi(e.ty.clone(), Term::Sort { level: 0 })) {
                    return Err(self.mismatch(args[1]));
                }
                let proof =
                    self.logical_value(args[2], &app(predicate.clone(), e.left.clone()), args[1])?;
                e.substitute(predicate, proof)
            }
            _ => unreachable!(),
        };
        self.infer(value.clone(), call)?;
        Ok(Some(value))
    }
    pub(super) fn logical_closure(
        &mut self,
        expression: Node<'_>,
        expected: Option<&Term>,
    ) -> Result<Term> {
        let old = self.parameters.len();
        let locals = self.local_values.clone();
        let result = (|| {
            let mut remaining = expected.cloned();
            let params = expression
                .child(K::Params)
                .map(children)
                .unwrap_or_default();
            for param in params {
                let name = param
                    .child(K::IdentPat)
                    .and_then(|p| p.child(K::Ident))
                    .ok_or_else(|| unsupported(param, "this logical closure parameter"))?;
                let annotation = param
                    .children()
                    .skip_while(|n| n.kind() != K::Colon)
                    .skip(1)
                    .find(|n| !n.is_token());
                let domain = match &remaining {
                    Some(Term::Pi { domain, .. }) => Some((**domain).clone()),
                    _ => None,
                };
                let ty = if let Some(annotation) = annotation {
                    self.ty(annotation)?
                } else {
                    domain.ok_or_else(|| {
                        unsupported(
                            param,
                            "a logical closure parameter without an annotation or expected domain",
                        )
                    })?
                };
                self.remember_model(name.index(), annotation, None);
                self.parameters.push((name.index(), ty));
                remaining = match remaining {
                    Some(Term::Pi { body, .. }) => Some(*body),
                    _ => None,
                };
            }
            let nodes = children(expression);
            let body = *nodes
                .last()
                .ok_or_else(|| unsupported(expression, "this logical closure"))?;
            let value = if expression.child(K::Arrow).is_some() {
                let annotation = nodes
                    .get(1)
                    .ok_or_else(|| unsupported(expression, "this closure result"))?;
                let ty = self.ty(*annotation)?;
                self.logical_value(body, &ty, *annotation)?
            } else if let Some(ty) = remaining {
                self.logical_value(body, &ty, body)?
            } else {
                self.expr(body)?
            };
            if self.local_values != locals {
                return Err(unsupported(
                    body,
                    "a logical closure updating an outer proof binding",
                ));
            }
            Ok(self.close_from(old, value, true))
        })();
        self.parameters.truncate(old);
        self.local_values = locals;
        result
    }
    pub(super) fn prove_expression(&mut self, expression: Node<'_>) -> Result<Term> {
        let args = children(expression);
        let Some(proposition) = args.first() else {
            return Err(unsupported(expression, "this proof"));
        };
        // `prove!(E === unfold!(E))` (`logic.unfold.application`): the
        // checked definition equation of the opened call.
        if args.len() == 1
            && let Some(eq) = self.unfolding_equation(*proposition)?
        {
            return Ok(eq);
        }
        let ty = self.proposition(*proposition)?;
        if args.get(1).is_some_and(|w| w.kind() == K::ComputeProof) {
            let source = one(*proposition)?;
            return self.compute_proof(&ty).ok_or_else(|| {
                Box::new(Diagnostic::new(
                    codes::PROOF_NOT_FOUND,
                    format!("cannot prove {} by compute", source.text(self.text)),
                    source.span(),
                    "computation does not establish this proposition",
                ))
            });
        }
        if args.len() == 2 {
            return self.logical_value(args[1], &ty, *proposition);
        }
        self.proof(&ty).ok_or_else(|| {
            Box::new(codes::logical_proof(
                expression.span(),
                proposition.text(self.text),
                proposition.span(),
            ))
        })
    }
    /// The definition equation of `E === unfold!(E)`, when `proposition`
    /// is written so with the same call on both sides.
    fn unfolding_equation(&mut self, proposition: Node<'_>) -> Result<Option<Term>> {
        let mut p = proposition;
        while matches!(p.kind(), K::ParenExpr | K::Block | K::ExprStmt) && children(p).len() == 1 {
            p = children(p)[0];
        }
        let parts = children(p);
        let [lhs, rhs] = parts.as_slice() else {
            return Ok(None);
        };
        let op: String = p
            .children()
            .filter(|t| t.is_token())
            .map(|t| t.text(self.text))
            .collect();
        if p.kind() != K::BinExpr || op != "===" || rhs.kind() != K::UnfoldExpr {
            return Ok(None);
        }
        let call = one(*rhs)?;
        if lhs.text(self.text).split_whitespace().collect::<String>()
            != call.text(self.text).split_whitespace().collect::<String>()
        {
            return Ok(None);
        }
        Ok(Some(self.unfold(call)?))
    }
    pub(super) fn inferred_block(&mut self, block: Node<'_>) -> Result<Term> {
        let rewrites = self.rewrites.len();
        let locals = self.local_values.len();
        let result = (|| {
            let nodes = children(block);
            let Some((tail, prefix)) = nodes.split_last() else {
                return Err(unsupported(block, "an empty logical expression"));
            };
            let mut checks = Vec::new();
            for statement in prefix {
                checks.push(self.logical_statement(*statement)?);
            }
            if tail.kind() != K::ExprStmt || tail.child(K::Semi).is_some() {
                return Err(unsupported(*tail, "a logical block without a final value"));
            }
            let value = self.expr(one(*tail)?)?;
            Ok(sequence::checked_lets(checks, value))
        })();
        self.rewrites.truncate(rewrites);
        self.local_values.truncate(locals);
        result
    }
}
