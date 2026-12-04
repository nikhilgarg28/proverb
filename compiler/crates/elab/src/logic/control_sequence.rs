//! Source proof search follows lexical control scopes, while its resulting
//! certificate retains every runtime binder and every erased checked term.
use super::*;
use crate::lower::{ProofEvent, ProofSites};
use proverb_core::typed_postcondition::control::{
    Boundary, EventKind, Fact, FactOrigin, Plan, PointState, SourceContext, SourcePoint, Step,
};
use proverb_core::typed_postcondition::join;
use std::collections::BTreeMap;

#[derive(Clone)]
struct Saved {
    parameters: Vec<(u32, Term)>,
    values: Vec<(u32, Term, usize)>,
    rewrites: Vec<opening::Rewrite>,
    runtime: BTreeMap<u32, sequence::RuntimeValue>,
    visible: Option<(usize, Vec<Term>)>,
}
impl Saved {
    fn new(cx: &Context<'_>) -> Self {
        Self {
            parameters: cx.parameters.clone(),
            values: cx.local_values.clone(),
            rewrites: cx.rewrites.clone(),
            runtime: cx.runtime_values.clone(),
            visible: cx.visible_facts.clone(),
        }
    }
    fn restore(&self, cx: &mut Context<'_>) {
        cx.parameters = self.parameters.clone();
        cx.local_values = self.values.clone();
        cx.rewrites = self.rewrites.clone();
        cx.runtime_values = self.runtime.clone();
        cx.visible_facts = self.visible.clone();
    }
}
enum Recipe {
    Value(Term),
    Hole(usize),
    Intro(Term, Box<Recipe>),
    Check(Term, Term, Box<Recipe>),
    Pair(Term, Term, Box<Recipe>, Box<Recipe>),
}
impl Recipe {
    fn finish(self, holes: &[Option<Term>]) -> Term {
        match self {
            Self::Value(t) => t,
            Self::Hole(i) => holes[i]
                .clone()
                .expect("every shared source return was proved"),
            Self::Intro(d, p) => lam(d, p.finish(holes)),
            Self::Check(t, v, p) => sequence::checked_let(t, v, p.finish(holes)),
            Self::Pair(a, b, l, r) => {
                apps(c("And.intro"), [a, b, l.finish(holes), r.finish(holes)])
            }
        }
    }
}
struct Certificate {
    goal: Term,
    proof: Recipe,
}
struct ReturnSite {
    point: SourcePoint,
    saved: Saved,
    goal: Term,
    hole: usize,
}
struct Replay<'a, 's> {
    sites: &'a ProofSites,
    events: BTreeMap<Boundary, Vec<&'a ProofEvent>>,
    gives: Node<'s>,
    block: Node<'s>,
    initial: usize,
    consumed: usize,
    counts: BTreeMap<Boundary, usize>,
    returns: Vec<ReturnSite>,
}
fn spine(term: &Term) -> (&Term, Vec<Term>) {
    let mut head = term;
    let mut args = vec![];
    while let Term::App { r#fn, arg } = head {
        args.push((**arg).clone());
        head = r#fn;
    }
    args.reverse();
    (head, args)
}
fn equality(model: Term, left: Term, right: Term) -> Term {
    apps(cu("Eq", vec![1]), [model, left, right])
}
/// Boolean elimination uses only the shared source context and its checked
/// conditional equations. Neither arm receives runtime-private guarantees.
fn proof_by_join_cases(cx: &mut Context<'_>, goal: &Term, conditions: &[Term]) -> Option<Term> {
    if let Some(proof) = cx.proof(goal) {
        return Some(proof);
    }
    let (condition, rest) = conditions.split_first()?;
    let saved = Saved::new(cx);
    let mut arms = vec![];
    for tag in [false, true] {
        saved.restore(cx);
        let value = c(if tag { "Bool.true" } else { "Bool.false" });
        let guard = equality(c("Bool"), condition.clone(), value.clone());
        cx.parameters.push((u32::MAX, guard.clone()));
        cx.rewrites.push(opening::Rewrite {
            left: traits::shifted(condition, 1, 0),
            right: value,
            ty: c("Bool"),
            equation: Term::Bound { index: 0 },
            level: 1,
            parameters: cx.parameters.len(),
        });
        let remaining = rest
            .iter()
            .map(|t| traits::shifted(t, 1, 0))
            .collect::<Vec<_>>();
        let proof = proof_by_join_cases(cx, &traits::shifted(goal, 1, 0), &remaining);
        saved.restore(cx);
        arms.push(lam(guard, proof?));
    }
    let motive = lam(
        c("Bool"),
        pi(
            equality(
                c("Bool"),
                traits::shifted(condition, 1, 0),
                Term::Bound { index: 0 },
            ),
            traits::shifted(goal, 2, 0),
        ),
    );
    let proof = app(
        apps(
            cu("Bool.rec", vec![0]),
            [motive, arms.remove(0), arms.remove(0), condition.clone()],
        ),
        apps(cu("Eq.refl", vec![1]), [c("Bool"), condition.clone()]),
    );
    cx.check(proof.clone(), goal.clone()).then_some(proof)
}
impl Replay<'_, '_> {
    fn visible(&self, cx: &mut Context<'_>, view: &SourceContext) {
        let depth = cx.parameters.len();
        // Prefer the most recent visible guarantee, as the ordinary telescope
        // search does. Oldest-first search repeatedly rechecks unrelated deep
        // contexts in long call/proof sequences.
        let facts = view
            .facts
            .iter()
            .rev()
            .map(|f| f.proof.clone())
            .chain((0..self.initial).rev().map(|i| Term::Bound {
                index: (depth - 1 - i) as u32,
            }))
            .collect();
        cx.visible_facts = Some((depth, facts));
    }
    fn runtime(&self, cx: &mut Context<'_>, state: &PointState) {
        cx.runtime_values.clear();
        for (token, name) in &self.sites.locals {
            let value = match state.locals.get(name) {
                Some(c) if c.readable => c
                    .value
                    .as_ref()
                    .map_or(sequence::RuntimeValue::Uninitialized, |v| {
                        sequence::RuntimeValue::Available(v.clone(), cx.parameters.len())
                    }),
                Some(c) if c.value.is_some() => {
                    let at = c.unavailable_at.and_then(|at| {
                        self.sites
                            .origins
                            .iter()
                            .find(|(range, _)| range.contains(&at))
                            .map(|(_, span)| *span)
                    });
                    sequence::RuntimeValue::Moved(
                        at.unwrap_or(
                            cx.resolved
                                .world
                                .file(cx.file)
                                .parsed
                                .tree
                                .node(*token)
                                .span(),
                        ),
                    )
                }
                _ => sequence::RuntimeValue::Uninitialized,
            };
            cx.runtime_values.insert(*token, value);
        }
    }
    fn steps(
        &mut self,
        cx: &mut Context<'_>,
        steps: &[Step],
        mut view: SourceContext,
        mut scopes: Vec<(u32, usize, usize)>,
    ) -> Result<Certificate> {
        enum Frame {
            Intro(Term),
            Check(Term, Term),
        }
        let mut frames = vec![];
        let mut result = None;
        let mut shared_return = None;
        for step in steps {
            match step {
                Step::Intro(binder) => {
                    cx.parameters.push((u32::MAX, binder.domain.clone()));
                    view.intro(binder)
                        .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?;
                    frames.push(Frame::Intro(binder.domain.clone()));
                }
                Step::Point(at, state) => {
                    self.runtime(cx, state);
                    for event in self.events.get(at).into_iter().flatten().copied() {
                        self.consumed += 1;
                        match event {
                            ProofEvent::Enter { parent, scope } => {
                                view.event(
                                    &mut cx.environment,
                                    state,
                                    &EventKind::Enter {
                                        parent: *parent,
                                        scope: *scope,
                                    },
                                )
                                .map_err(|e| {
                                    Box::new(codes::core_rejected(self.block.span(), &e))
                                })?;
                                scopes.push((*scope, cx.local_values.len(), cx.rewrites.len()));
                            }
                            ProofEvent::Leave(scope) => {
                                view.event(&mut cx.environment, state, &EventKind::Leave(*scope))
                                    .map_err(|e| {
                                        Box::new(codes::core_rejected(self.block.span(), &e))
                                    })?;
                                let (expected, values, rewrites) =
                                    scopes.pop().ok_or_else(|| {
                                        unsupported(
                                            self.block,
                                            "a proof scope without its lexical entry",
                                        )
                                    })?;
                                if expected != *scope {
                                    return Err(unsupported(
                                        self.block,
                                        "a mismatched proof scope",
                                    ));
                                }
                                cx.local_values.truncate(values);
                                cx.rewrites.truncate(rewrites);
                            }
                            ProofEvent::Statement(node) => {
                                self.visible(cx, &view);
                                let statement =
                                    cx.resolved.world.file(cx.file).parsed.tree.node(*node);
                                let (ty, value) = cx.logical_statement(statement)?;
                                if !cx.check(ty.clone(), Term::Sort { level: 0 }) {
                                    return Err(unsupported(
                                        statement,
                                        "a non-proof binding in erased runtime proof code",
                                    ));
                                }
                                frames.push(Frame::Check(ty, value));
                            }
                            ProofEvent::Locate(_) | ProofEvent::EndLocation(_) => {
                                return Err(unsupported(
                                    self.block,
                                    "arithmetic proof code in a typed proof plan",
                                ));
                            }
                            ProofEvent::Return => {
                                if self.counts.get(at).is_some_and(|count| *count > 1) {
                                    shared_return = Some(SourcePoint {
                                        id: 0,
                                        boundary: at.clone(),
                                        state: state.clone(),
                                        source: view.clone(),
                                    });
                                }
                            }
                        }
                    }
                }
                Step::Split(yes, no) => {
                    let saved = Saved::new(cx);
                    let left = self.steps(cx, yes, view.clone(), scopes.clone())?;
                    saved.restore(cx);
                    let right = self.steps(cx, no, view.clone(), scopes.clone())?;
                    saved.restore(cx);
                    result = Some(Certificate {
                        goal: apps(c("And"), [left.goal.clone(), right.goal.clone()]),
                        proof: Recipe::Pair(
                            left.goal,
                            right.goal,
                            Box::new(left.proof),
                            Box::new(right.proof),
                        ),
                    });
                }
                Step::Goal(goal) => {
                    self.visible(cx, &view);
                    let proof = if let Some(point) = shared_return.take() {
                        let hole = self.returns.len();
                        self.returns.push(ReturnSite {
                            point,
                            saved: Saved::new(cx),
                            goal: goal.clone(),
                            hole,
                        });
                        Recipe::Hole(hole)
                    } else {
                        Recipe::Value(cx.proof(goal).ok_or_else(|| {
                            Box::new(codes::postcondition_proof(
                                self.gives.span(),
                                self.gives.text(cx.text),
                                self.block.span(),
                            ))
                        })?)
                    };
                    result = Some(Certificate {
                        goal: goal.clone(),
                        proof,
                    });
                }
            }
        }
        let mut certificate = result
            .ok_or_else(|| unsupported(self.block, "a source proof path without a return"))?;
        for frame in frames.into_iter().rev() {
            match frame {
                Frame::Intro(domain) => {
                    certificate.goal = pi(domain.clone(), certificate.goal);
                    certificate.proof = Recipe::Intro(domain, Box::new(certificate.proof));
                }
                Frame::Check(ty, value) => {
                    certificate.proof = Recipe::Check(ty, value, Box::new(certificate.proof))
                }
            }
        }
        Ok(certificate)
    }
    fn shared_returns(&self, cx: &mut Context<'_>) -> Result<Vec<Option<Term>>> {
        let mut holes = vec![None; self.returns.len()];
        let mut groups = BTreeMap::<Boundary, Vec<&ReturnSite>>::new();
        for site in &self.returns {
            groups
                .entry(site.point.boundary.clone())
                .or_default()
                .push(site);
        }
        for sites in groups.values() {
            let mut points = vec![];
            for site in sites {
                site.saved.restore(cx);
                let mut point = site.point.clone();
                for (index, (token, value, depth)) in site.saved.values.iter().enumerate() {
                    let proof =
                        traits::shifted(value, (site.saved.parameters.len() - depth) as u32, 0);
                    let ty = cx.infer(proof.clone(), self.block)?;
                    let origin = if *token == u32::MAX {
                        FactOrigin::Anonymous(index as u32)
                    } else {
                        FactOrigin::Named(*token)
                    };
                    point.source.facts.push(Fact {
                        origin,
                        owner: *point.source.scopes.last().unwrap(),
                        ty,
                        proof,
                    });
                }
                points.push(point);
            }
            let common = points.iter().fold(points[0].state.binders.len(), |n, p| {
                points[0].state.binders[..n]
                    .iter()
                    .zip(&p.state.binders)
                    .take_while(|(a, b)| a == b)
                    .count()
            });
            let joined = join::merge_conditional(&mut cx.environment, &points).map_err(|_| {
                unsupported(
                    self.block,
                    "proof code at a join with differing captured values",
                )
            })?;
            let depth = joined.point.state.domains.len();
            let extra = depth - common;
            let convert = |term: &Term, old_depth: usize| {
                join::lower(term, old_depth - common).map(|t| traits::shifted(&t, extra as u32, 0))
            };
            let goal = join::abstract_images(
                &joined.edges,
                &sites.iter().map(|s| s.goal.clone()).collect::<Vec<_>>(),
            )
            .map_err(|_| unsupported(self.block, "a shared return with an unrepresented result"))?;
            let mut rewrites = None;
            for site in sites {
                let converted = site
                    .saved
                    .rewrites
                    .iter()
                    .map(|r| {
                        let convert_old = |t: &Term| {
                            convert(
                                &traits::shifted(
                                    t,
                                    (site.saved.parameters.len() - r.parameters) as u32,
                                    0,
                                ),
                                site.saved.parameters.len(),
                            )
                        };
                        Ok(opening::Rewrite {
                            left: convert_old(&r.left)?,
                            right: convert_old(&r.right)?,
                            ty: convert_old(&r.ty)?,
                            equation: convert_old(&r.equation)?,
                            level: r.level,
                            parameters: depth,
                        })
                    })
                    .collect::<std::result::Result<Vec<_>, String>>()
                    .map_err(|_| {
                        unsupported(self.block, "a shared rewrite with branch-private captures")
                    })?;
                if rewrites.is_none() {
                    rewrites = Some(converted);
                } else if rewrites.as_ref() != Some(&converted) {
                    return Err(unsupported(
                        self.block,
                        "different rewrite scopes at a shared return",
                    ));
                }
            }
            sites[0].saved.restore(cx);
            cx.parameters = joined
                .point
                .state
                .domains
                .iter()
                .enumerate()
                .map(|(i, t)| {
                    (
                        if i < self.initial {
                            sites[0].saved.parameters[i].0
                        } else {
                            u32::MAX
                        },
                        t.clone(),
                    )
                })
                .collect();
            cx.local_values = joined
                .point
                .source
                .facts
                .iter()
                .filter_map(|f| match f.origin {
                    FactOrigin::Named(token) => Some((token, f.proof.clone(), depth)),
                    _ => None,
                })
                .collect();
            cx.rewrites = rewrites.unwrap_or_default();
            self.runtime(cx, &joined.point.state);
            self.visible(cx, &joined.point.source);
            let mut conditions = vec![];
            for fact in &joined.point.source.facts {
                if !matches!(fact.origin, FactOrigin::JoinValue(..)) {
                    continue;
                }
                let (head, args) = spine(&fact.ty);
                if head != &cu("Eq", vec![1]) {
                    return Err(unsupported(
                        self.block,
                        "a malformed conditional value equation",
                    ));
                }
                let [model, left, right] = args.as_slice() else {
                    return Err(unsupported(
                        self.block,
                        "a malformed conditional value equation",
                    ));
                };
                let (_, selection) = spine(right);
                let [_, condition, _, _] = selection.as_slice() else {
                    return Err(unsupported(
                        self.block,
                        "a malformed conditional value selection",
                    ));
                };
                if !conditions.contains(condition) {
                    conditions.push(condition.clone());
                }
                cx.rewrites.push(opening::Rewrite {
                    left: left.clone(),
                    right: right.clone(),
                    ty: model.clone(),
                    equation: fact.proof.clone(),
                    level: 1,
                    parameters: depth,
                });
            }
            let proof = proof_by_join_cases(cx, &goal, &conditions).ok_or_else(|| {
                Box::new(codes::postcondition_proof(
                    self.gives.span(),
                    self.gives.text(cx.text),
                    self.block.span(),
                ))
            })?;
            let lemma = join::SourceLemma {
                domains: joined.point.state.domains,
                goal,
                proof,
            };
            let predecessors = joined
                .edges
                .into_iter()
                .zip(sites)
                .map(|(edge, site)| join::Predecessor {
                    domains: edge.domains,
                    arguments: edge.arguments,
                    goal: site.goal.clone(),
                })
                .collect::<Vec<_>>();
            let instances = join::instantiate(&mut cx.environment, &lemma, &predecessors)
                .map_err(|e| Box::new(codes::core_rejected(self.block.span(), &e)))?;
            for (site, instance) in sites.iter().zip(instances) {
                holes[site.hole] = Some(instance.proof);
            }
        }
        Ok(holes)
    }
}
pub(super) fn prove(
    cx: &mut Context<'_>,
    plan: &Plan,
    sites: &ProofSites,
    gives: Node<'_>,
    block: Node<'_>,
) -> Result<Term> {
    // A source site reached twice cannot be proved independently using private
    // facts from each predecessor. A checked source join supplies that later.
    fn count(steps: &[Step], counts: &mut BTreeMap<Boundary, usize>) {
        for step in steps {
            match step {
                Step::Point(at, _) => *counts.entry(at.clone()).or_default() += 1,
                Step::Split(a, b) => {
                    count(a, counts);
                    count(b, counts);
                }
                _ => {}
            }
        }
    }
    let mut counts = BTreeMap::new();
    count(&plan.steps, &mut counts);
    if sites.events.iter().any(|(at, event)| {
        counts
            .get(at)
            .is_none_or(|n| *n != 1 && !matches!(event, ProofEvent::Return))
    }) {
        return Err(unsupported(
            block,
            "proof code at a continuing control-flow join",
        ));
    }
    if plan.entry_domains
        != cx
            .parameters
            .iter()
            .map(|(_, d)| d.clone())
            .collect::<Vec<_>>()
    {
        return Err(unsupported(
            block,
            "this runtime proof's declaration context",
        ));
    }
    let saved = Saved::new(cx);
    let mut events: BTreeMap<Boundary, Vec<&ProofEvent>> = BTreeMap::new();
    for (at, event) in &sites.events {
        events.entry(at.clone()).or_default().push(event);
    }
    let mut replay = Replay {
        sites,
        events,
        gives,
        block,
        initial: cx.parameters.len(),
        consumed: 0,
        counts: counts.clone(),
        returns: vec![],
    };
    let answer = replay
        .steps(cx, &plan.steps, SourceContext::default(), vec![])
        .and_then(|certificate| {
            let holes = replay.shared_returns(cx)?;
            Ok(certificate.proof.finish(&holes))
        });
    saved.restore(cx);
    if answer.is_ok()
        && replay.consumed
            != sites
                .events
                .iter()
                .map(|(at, _)| counts.get(at).copied().unwrap_or(0))
                .sum::<usize>()
    {
        return Err(unsupported(
            block,
            "a source proof site missing from its runtime context",
        ));
    }
    answer
}
