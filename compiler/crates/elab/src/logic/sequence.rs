//! Replay erased proof statements under the exact straight-line core context.
//! Runtime captures are current reads; logical proof values/rewrite equations
//! keep the immutable terms captured when their statements were checked.
use super::*;
use proverb_core::typed_postcondition::plan::{Plan, Step};
use proverb_syntax::Span;

pub(super) enum RuntimeValue {
    Available(Term, usize),
    Moved(Span),
    Uninitialized,
}

enum Frame {
    Intro(Term),
    Check(Term, Term),
}

pub(super) fn checked_let(ty: Term, value: Term, body: Term) -> Term {
    // No reference to the fresh binder is needed: source logical bindings are
    // substituted hygienically. Retain the checked value even when unused so
    // ordinary core admission rechecks every erased source proof expression.
    Term::LetE {
        r#type: Box::new(ty),
        value: Box::new(value),
        body: Box::new(traits::shifted(&body, 1, 0)),
    }
}

fn statement(cx: &mut Context<'_>, node: Node<'_>) -> Result<(Term, Term)> {
    let (ty, value) = cx.logical_statement(node)?;
    if !cx.check(ty.clone(), Term::Sort { level: 0 }) {
        return Err(unsupported(
            node,
            "a non-proof binding in erased runtime proof code",
        ));
    }
    Ok((ty, value))
}

pub(super) fn prefix(
    cx: &mut Context<'_>,
    sites: Option<&crate::lower::ProofSites>,
) -> Result<Vec<(Term, Term)>> {
    let file = cx.resolved.world.file(cx.file);
    sites
        .into_iter()
        .flat_map(|s| &s.statements)
        .map(|(_, node)| statement(cx, file.parsed.tree.node(*node)))
        .collect()
}

pub(super) fn prove(
    cx: &mut Context<'_>,
    plan: &Plan,
    sites: &crate::lower::ProofSites,
    gives: Node<'_>,
    block: Node<'_>,
) -> Result<Term> {
    if plan.entry_domains
        != cx
            .parameters
            .iter()
            .map(|(_, domain)| domain.clone())
            .collect::<Vec<_>>()
    {
        return Err(unsupported(
            block,
            "this runtime proof's declaration context",
        ));
    }
    let depth = cx.parameters.len();
    let old_values = cx.local_values.len();
    let old_rewrites = cx.rewrites.len();
    let file = cx.resolved.world.file(cx.file);
    let mut frames = vec![];
    let mut consumed = 0;
    let result = (|| {
        let mut proof = None;
        for step in &plan.steps {
            match step {
                Step::Intro(domain) => {
                    cx.parameters.push((u32::MAX, domain.clone()));
                    frames.push(Frame::Intro(domain.clone()));
                }
                Step::Point {
                    boundary, locals, ..
                } => {
                    cx.runtime_values.clear();
                    for (token, name) in &sites.locals {
                        let capture = locals.get(name);
                        let value = match capture {
                            Some(c) if c.readable => {
                                c.value.as_ref().map_or(RuntimeValue::Uninitialized, |v| {
                                    RuntimeValue::Available(v.clone(), cx.parameters.len())
                                })
                            }
                            Some(c) if c.value.is_some() => {
                                let origin = c.unavailable_at.and_then(|at| {
                                    sites
                                        .origins
                                        .iter()
                                        .find(|(range, _)| range.contains(&at))
                                        .map(|(_, span)| *span)
                                });
                                RuntimeValue::Moved(
                                    origin.unwrap_or(file.parsed.tree.node(*token).span()),
                                )
                            }
                            _ => RuntimeValue::Uninitialized,
                        };
                        cx.runtime_values.insert(*token, value);
                    }
                    for (_, node) in sites.statements.iter().filter(|(at, _)| at == boundary) {
                        let (ty, value) = statement(cx, file.parsed.tree.node(*node))?;
                        frames.push(Frame::Check(ty, value));
                        consumed += 1;
                    }
                }
                Step::Goal(goal) => {
                    proof = Some(cx.proof(goal).ok_or_else(|| {
                        Box::new(codes::postcondition_proof(
                            gives.span(),
                            gives.text(cx.text),
                            block.span(),
                        ))
                    })?);
                }
            }
        }
        if consumed != sites.statements.len() {
            return Err(unsupported(
                block,
                "a source proof site missing from its runtime context",
            ));
        }
        let mut proof = proof.ok_or_else(|| {
            unsupported(block, "a runtime proof plan without its final obligation")
        })?;
        for frame in frames.into_iter().rev() {
            proof = match frame {
                Frame::Intro(domain) => lam(domain, proof),
                Frame::Check(ty, value) => checked_let(ty, value, proof),
            };
        }
        Ok(proof)
    })();
    cx.parameters.truncate(depth);
    cx.local_values.truncate(old_values);
    cx.rewrites.truncate(old_rewrites);
    cx.runtime_values.clear();
    result
}
