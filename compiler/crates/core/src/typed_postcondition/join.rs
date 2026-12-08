//! Source join telescopes and checked transport into actual predecessor VCs.
//! No predecessor-private premise is offered to shared source proof search.
use super::control::{self, Binder, Origin, PointState, SourcePoint};
use super::*;
use std::collections::BTreeMap;
mod captured;
mod enum_join;

fn shifted(term: &Term, count: usize) -> Result<Term> {
    (0..count).try_fold(term.clone(), |term, _| shift(&term, 0))
}
/// Oldest source binder first; every image is scoped over the complete target
/// telescope. Local lambda/Pi/let binders retain their de Bruijn identity.
pub fn substitute(images: &[Term], term: &Term) -> Result<Term> {
    fn go(images: &[Term], t: &Term, depth: u32) -> Result<Term> {
        Ok(match t {
            Term::Bound { index } if *index >= depth => {
                let free = (*index - depth) as usize;
                let image = images
                    .len()
                    .checked_sub(free + 1)
                    .and_then(|i| images.get(i))
                    .ok_or("proof join: source binder has no predecessor image")?;
                shifted(image, depth as usize)?
            }
            Term::App { r#fn, arg } => app(go(images, r#fn, depth)?, go(images, arg, depth)?),
            Term::Lam { domain, body } => Term::Lam {
                domain: Box::new(go(images, domain, depth)?),
                body: Box::new(go(images, body, depth + 1)?),
            },
            Term::Pi { domain, body } => {
                pi(go(images, domain, depth)?, go(images, body, depth + 1)?)
            }
            Term::LetE {
                r#type,
                value,
                body,
            } => Term::LetE {
                r#type: Box::new(go(images, r#type, depth)?),
                value: Box::new(go(images, value, depth)?),
                body: Box::new(go(images, body, depth + 1)?),
            },
            _ => t.clone(),
        })
    }
    go(images, term, 0)
}
pub fn lower(term: &Term, removed: usize) -> Result<Term> {
    fn go(t: &Term, removed: usize, depth: u32) -> Result<Term> {
        Ok(match t {
            Term::Bound { index } if *index >= depth => {
                if ((*index - depth) as usize) < removed {
                    return Err("proof join: a private predecessor capture remains".into());
                }
                Term::Bound {
                    index: index - removed as u32,
                }
            }
            Term::App { r#fn, arg } => app(go(r#fn, removed, depth)?, go(arg, removed, depth)?),
            Term::Lam { domain, body } => Term::Lam {
                domain: Box::new(go(domain, removed, depth)?),
                body: Box::new(go(body, removed, depth + 1)?),
            },
            Term::Pi { domain, body } => {
                pi(go(domain, removed, depth)?, go(body, removed, depth + 1)?)
            }
            Term::LetE {
                r#type,
                value,
                body,
            } => Term::LetE {
                r#type: Box::new(go(r#type, removed, depth)?),
                value: Box::new(go(value, removed, depth)?),
                body: Box::new(go(body, removed, depth + 1)?),
            },
            _ => t.clone(),
        })
    }
    go(term, removed, 0)
}
fn check_at(env: &mut CheckedLogicEnv, domains: &[Term], proof: Term, ty: Term) -> Result<()> {
    env.check_in_context(domains, &proof, &ty)
}
#[derive(Clone, Debug)]
pub struct SourceLemma {
    pub domains: Vec<Term>,
    pub goal: Term,
    pub proof: Term,
}
#[derive(Clone, Debug)]
pub struct Predecessor {
    pub domains: Vec<Term>,
    pub arguments: Vec<Term>,
    pub goal: Term,
}
#[derive(Clone, Debug)]
pub struct Instance {
    pub goal: Term,
    pub proof: Term,
}
/// The source lemma checks once; every dependent image and transported proof
/// checks against the independently derived obligation at its actual edge.
pub fn instantiate(
    env: &mut CheckedLogicEnv,
    source: &SourceLemma,
    edges: &[Predecessor],
) -> Result<Vec<Instance>> {
    instantiate_at(env, source, edges, 0)
}

pub fn instantiate_value(
    env: &mut CheckedLogicEnv,
    source: &SourceLemma,
    edges: &[Predecessor],
) -> Result<Vec<Instance>> {
    instantiate_at(env, source, edges, 1)
}

fn instantiate_at(
    env: &mut CheckedLogicEnv,
    source: &SourceLemma,
    edges: &[Predecessor],
    level: u32,
) -> Result<Vec<Instance>> {
    if edges.is_empty() {
        return Err("proof join: a source proof site has no continuing predecessor".into());
    }
    check_at(
        env,
        &source.domains,
        source.goal.clone(),
        Term::Sort { level },
    )?;
    check_at(
        env,
        &source.domains,
        source.proof.clone(),
        source.goal.clone(),
    )?;
    edges
        .iter()
        .map(|edge| {
            if edge.arguments.len() != source.domains.len() {
                return Err("proof join: predecessor substitution has the wrong arity".into());
            }
            for (i, domain) in source.domains.iter().enumerate() {
                check_at(
                    env,
                    &edge.domains,
                    edge.arguments[i].clone(),
                    substitute(&edge.arguments[..i], domain)?,
                )?;
            }
            let proof = substitute(&edge.arguments, &source.proof)?;
            let goal = substitute(&edge.arguments, &source.goal)?;
            check_at(env, &edge.domains, goal, Term::Sort { level })?;
            check_at(env, &edge.domains, proof.clone(), edge.goal.clone())?;
            Ok(Instance {
                goal: edge.goal.clone(),
                proof,
            })
        })
        .collect()
}
#[derive(Clone, Debug)]
pub struct Edge {
    pub domains: Vec<Term>,
    pub arguments: Vec<Term>,
}
#[derive(Clone, Debug)]
pub struct JoinedPoint {
    pub point: SourcePoint,
    pub edges: Vec<Edge>,
}
fn shift_state(state: &mut PointState, binder: Binder) -> Result<()> {
    state.domains.push(binder.domain.clone());
    state.binders.push(binder);
    for value in state.models.values_mut() {
        *value = shift(value, 0)?;
    }
    for value in state
        .evidence
        .iter_mut()
        .map(|(_, v)| v)
        .chain(state.entry_inputs.iter_mut().map(|(_, v)| v))
    {
        *value = shift(value, 0)?;
    }
    for local in state.locals.values_mut() {
        if let Some(value) = &mut local.value {
            *value = shift(value, 0)?;
        }
    }
    Ok(())
}
fn lower_rewrite(r: &control::Rewrite, loss: usize) -> Result<control::Rewrite> {
    Ok(control::Rewrite {
        id: r.id,
        owner: r.owner,
        model: lower(&r.model, loss)?,
        left: lower(&r.left, loss)?,
        right: lower(&r.right, loss)?,
        proof: lower(&r.proof, loss)?,
    })
}
/// Initial goal-independent merge for unchanged mathematical captures. Changed
/// captures require the separate conditional-value telescope, not per-edge
/// source searches. Fact matching uses original types, never active rewrites.
pub fn merge_common(env: &mut CheckedLogicEnv, points: &[SourcePoint]) -> Result<JoinedPoint> {
    let first = points
        .first()
        .ok_or("proof join: missing source predecessor")?;
    if points.iter().any(|p| {
        p.id != first.id || p.boundary != first.boundary || p.source.scopes != first.source.scopes
    }) {
        return Err(
            "proof join: predecessors disagree about the source site or lexical scopes".into(),
        );
    }
    if points.len() == 1 {
        return Ok(JoinedPoint {
            point: first.clone(),
            edges: vec![Edge {
                domains: first.state.domains.clone(),
                arguments: (0..first.state.domains.len())
                    .map(|i| Term::Bound {
                        index: (first.state.domains.len() - 1 - i) as u32,
                    })
                    .collect(),
            }],
        });
    }
    let shared = points.iter().fold(first.state.binders.len(), |n, p| {
        first.state.binders[..n]
            .iter()
            .zip(&p.state.binders)
            .take_while(|(a, b)| a == b)
            .count()
    });
    let losses = points
        .iter()
        .map(|p| p.state.domains.len() - shared)
        .collect::<Vec<_>>();
    let lower_pairs = |pairs: &[(String, Term)], loss| {
        pairs
            .iter()
            .map(|(n, t)| Ok((n.clone(), lower(t, loss)?)))
            .collect::<Result<Vec<_>>>()
    };
    let lower_models = |models: &BTreeMap<String, Term>, loss| {
        models
            .iter()
            .map(|(n, t)| Ok((n.clone(), lower(t, loss)?)))
            .collect::<Result<BTreeMap<_, _>>>()
    };
    let models = lower_models(&first.state.models, losses[0])?;
    let inputs = lower_pairs(&first.state.entry_inputs, losses[0])?;
    let evidence = first
        .state
        .evidence
        .iter()
        .map(|(a, t)| Ok((a.clone(), lower(t, losses[0])?)))
        .collect::<Result<Vec<_>>>()?;
    for (p, loss) in points.iter().zip(&losses) {
        if lower_models(&p.state.models, *loss)? != models
            || lower_pairs(&p.state.entry_inputs, *loss)? != inputs
        {
            return Err("proof join: generic models or entry captures disagree".into());
        }
        let supplied = p
            .state
            .evidence
            .iter()
            .map(|(a, t)| Ok((a.clone(), lower(t, *loss)?)))
            .collect::<Result<Vec<_>>>()?;
        if supplied != evidence {
            return Err("proof join: logical evidence identity differs".into());
        }
    }
    let mut locals = BTreeMap::new();
    for (name, binding) in &first.state.locals {
        let bindings = points
            .iter()
            .filter_map(|p| p.state.locals.get(name))
            .collect::<Vec<_>>();
        if bindings.len() != points.len() {
            continue;
        }
        if bindings.iter().any(|b| b.ty != binding.ty) {
            return Err("proof join: source place types disagree".into());
        }
        let mut joined = binding.clone();
        if bindings.iter().any(|b| !b.readable || b.value.is_none()) {
            joined.value = None;
            joined.readable = false;
        } else {
            let values = bindings
                .iter()
                .zip(&losses)
                .map(|(b, loss)| lower(b.value.as_ref().unwrap(), *loss))
                .collect::<Result<Vec<_>>>()?;
            if values.iter().any(|v| v != &values[0]) {
                return Err(
                    "proof join: differing source capture values are not represented".into(),
                );
            }
            joined.value = Some(values[0].clone());
            joined.readable = true;
        }
        locals.insert(name.clone(), joined);
    }
    let mut state = PointState {
        binders: first.state.binders[..shared].to_vec(),
        domains: first.state.domains[..shared].to_vec(),
        models,
        evidence,
        entry_inputs: inputs,
        local_order: first
            .state
            .local_order
            .iter()
            .filter(|n| locals.contains_key(*n))
            .cloned()
            .collect(),
        locals,
    };
    let mut source = control::SourceContext {
        scopes: first.source.scopes.clone(),
        ..Default::default()
    };
    let mut edges = points
        .iter()
        .map(|p| Edge {
            domains: p.state.domains.clone(),
            arguments: (0..shared)
                .map(|i| Term::Bound {
                    index: (p.state.domains.len() - 1 - i) as u32,
                })
                .collect(),
        })
        .collect::<Vec<_>>();
    for r in &first.source.rewrites {
        let candidate = lower_rewrite(r, losses[0])?;
        let mut agrees = true;
        for (p, loss) in points.iter().zip(&losses) {
            let matching = p
                .source
                .rewrites
                .iter()
                .filter(|other| other.id == r.id)
                .collect::<Vec<_>>();
            if let [other] = matching.as_slice() {
                if lower_rewrite(other, *loss)? != candidate {
                    agrees = false;
                }
            } else {
                agrees = false;
            }
        }
        if agrees {
            source.rewrites.push(candidate);
        }
    }
    for candidate in &first.source.facts {
        let Ok(base_type) = lower(&candidate.ty, losses[0]) else {
            continue;
        };
        let witnesses = points
            .iter()
            .zip(&losses)
            .filter_map(|(p, loss)| {
                p.source
                    .facts
                    .iter()
                    .find(|f| {
                        f.origin == candidate.origin
                            && f.owner == candidate.owner
                            && lower(&f.ty, *loss).as_ref() == Ok(&base_type)
                    })
                    .map(|f| f.proof.clone())
            })
            .collect::<Vec<_>>();
        if witnesses.len() != points.len() {
            continue;
        }
        let count = state.domains.len() - shared;
        let domain = shifted(&base_type, count)?;
        let proofs = witnesses
            .iter()
            .zip(&losses)
            .map(|(proof, loss)| lower(proof, *loss).ok())
            .collect::<Vec<_>>();
        if let Some(proof) = &proofs[0]
            && proofs.iter().all(|p| p == &proofs[0])
        {
            source.facts.push(control::Fact {
                ty: domain,
                proof: shifted(proof, count)?,
                ..candidate.clone()
            });
            continue;
        }
        for (edge, witness) in edges.iter().zip(&witnesses) {
            check_at(
                env,
                &edge.domains,
                witness.clone(),
                substitute(&edge.arguments, &domain)?,
            )?;
        }
        shift_state(
            &mut state,
            Binder {
                path: vec![],
                origin: Origin::JoinFact {
                    site: first.id,
                    ordinal: count,
                },
                domain: domain.clone(),
            },
        )?;
        for f in &mut source.facts {
            f.ty = shift(&f.ty, 0)?;
            f.proof = shift(&f.proof, 0)?;
        }
        for r in &mut source.rewrites {
            r.model = shift(&r.model, 0)?;
            r.left = shift(&r.left, 0)?;
            r.right = shift(&r.right, 0)?;
            r.proof = shift(&r.proof, 0)?;
        }
        source.facts.push(control::Fact {
            ty: shift(&domain, 0)?,
            proof: Term::Bound { index: 0 },
            ..candidate.clone()
        });
        for (edge, witness) in edges.iter_mut().zip(witnesses) {
            edge.arguments.push(witness);
        }
    }
    Ok(JoinedPoint {
        point: SourcePoint {
            id: first.id,
            boundary: first.boundary.clone(),
            state,
            source,
        },
        edges,
    })
}
pub struct JoinedPlan {
    pub kernel: control::Plan,
    pub points: Vec<JoinedPoint>,
}
pub fn with_common_events(
    mut environment: CheckedLogicEnv,
    plan: control::Plan,
    events: &[control::Event],
) -> Result<JoinedPlan> {
    let raw = control::with_events_mode(&mut environment, plan, events, true)?;
    let mut groups = BTreeMap::<u32, Vec<SourcePoint>>::new();
    for point in raw.points {
        groups.entry(point.id).or_default().push(point);
    }
    let points = groups
        .values()
        .map(|p| merge_common(&mut environment, p))
        .collect::<Result<_>>()?;
    Ok(JoinedPlan {
        kernel: raw.kernel,
        points,
    })
}

fn b(index: u32) -> Term {
    Term::Bound { index }
}
fn cu(name: &str, level: u32) -> Term {
    Term::Constant {
        name: name.into(),
        levels: vec![level],
    }
}
fn lam(domain: Term, body: Term) -> Term {
    Term::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
fn apply(f: Term, args: impl IntoIterator<Item = Term>) -> Term {
    args.into_iter().fold(f, app)
}
fn boolean(value: bool) -> Term {
    c(if value { "Bool.true" } else { "Bool.false" })
}
fn equal(model: Term, a: Term, z: Term) -> Term {
    apply(cu("Eq", 1), [model, a, z])
}
fn bool_eq(a: Term, z: Term) -> Term {
    equal(c("Bool"), a, z)
}
/// A value is required only under its actual branch guard, so even an empty
/// generic model needs no invented inhabitant for the unexecuted branch.
fn guarded_select() -> Term {
    let motive = lam(c("Bool"), pi(bool_eq(b(3), b(0)), b(5)));
    let selected = apply(cu("Bool.rec", 1), [motive, b(0), b(1), b(2)]);
    let reflexive = apply(cu("Eq.refl", 1), [c("Bool"), b(2)]);
    lam(
        Term::Sort { level: 1 },
        lam(
            c("Bool"),
            lam(
                pi(bool_eq(b(0), boolean(true)), b(2)),
                lam(
                    pi(bool_eq(b(1), boolean(false)), b(3)),
                    app(selected, reflexive),
                ),
            ),
        ),
    )
}
/// Recognize the checked Boolean selection form; other generated join equations
/// can describe a direct common capture and need no Boolean case split.
pub fn conditional_value_test(term: &Term) -> Option<&Term> {
    let mut head = term;
    let mut args = Vec::new();
    while let Term::App { r#fn, arg } = head {
        args.push(&**arg);
        head = r#fn;
    }
    (args.len() == 4 && head == &guarded_select()).then(|| args[2])
}
fn selected_value(model: Term, condition: Term, yes: Term, no: Term) -> Term {
    apply(guarded_select(), [model, condition, yes, no])
}
fn disjoint(left: bool, proof: Term) -> Term {
    let family = lam(
        c("Bool"),
        apply(
            cu("Bool.rec", 1),
            [
                lam(c("Bool"), Term::Sort { level: 0 }),
                c(if left { "False" } else { "True" }),
                c(if left { "True" } else { "False" }),
                b(0),
            ],
        ),
    );
    let motive = lam(
        c("Bool"),
        lam(bool_eq(boolean(left), b(0)), app(family, b(1))),
    );
    apply(
        Term::Constant {
            name: "Eq.rec".into(),
            levels: vec![0, 1],
        },
        [
            c("Bool"),
            boolean(left),
            motive,
            c("True.intro"),
            boolean(!left),
            proof,
        ],
    )
}
fn impossible_branch(model: &Term, condition: &Term, guard: &Term, actual: bool) -> Result<Term> {
    let condition1 = shift(condition, 0)?;
    let motive = lam(
        c("Bool"),
        lam(
            bool_eq(shift(&condition1, 0)?, b(0)),
            bool_eq(b(1), boolean(!actual)),
        ),
    );
    let contrary = apply(
        Term::Constant {
            name: "Eq.rec".into(),
            levels: vec![0, 1],
        },
        [
            c("Bool"),
            condition1,
            motive,
            b(0),
            boolean(actual),
            shift(guard, 0)?,
        ],
    );
    Ok(lam(
        bool_eq(condition.clone(), boolean(!actual)),
        apply(
            cu("False.elim", 1),
            [shift(model, 0)?, disjoint(actual, contrary)],
        ),
    ))
}
fn selection_goal(
    model: Term,
    condition: Term,
    yes: Term,
    no: Term,
    guard: Term,
    actual: bool,
) -> Term {
    equal(
        model.clone(),
        app(if actual { yes.clone() } else { no.clone() }, guard),
        selected_value(model, condition, yes, no),
    )
}
fn selection_equation(actual: bool) -> Term {
    let motive = lam(
        c("Bool"),
        pi(
            pi(bool_eq(b(0), boolean(true)), b(3)),
            pi(
                pi(bool_eq(b(1), boolean(false)), b(4)),
                pi(
                    bool_eq(b(2), boolean(actual)),
                    selection_goal(b(5), b(3), b(2), b(1), b(0), actual),
                ),
            ),
        ),
    );
    let branch = |tag| {
        let goal = selection_goal(b(4), boolean(tag), b(2), b(1), b(0), actual);
        let selected = app(if actual { b(2) } else { b(1) }, b(0));
        let proof = if tag == actual {
            apply(cu("Eq.refl", 1), [b(4), selected])
        } else {
            apply(cu("False.elim", 0), [goal, disjoint(tag, b(0))])
        };
        lam(
            pi(bool_eq(boolean(tag), boolean(true)), b(2)),
            lam(
                pi(bool_eq(boolean(tag), boolean(false)), b(3)),
                lam(bool_eq(boolean(tag), boolean(actual)), proof),
            ),
        )
    };
    lam(
        Term::Sort { level: 1 },
        lam(
            c("Bool"),
            apply(
                cu("Bool.rec", 0),
                [motive, branch(false), branch(true), b(0)],
            ),
        ),
    )
}
impl JoinedPoint {
    pub fn extend(
        &mut self,
        env: &mut CheckedLogicEnv,
        binder: Binder,
        arguments: Vec<Term>,
    ) -> Result<()> {
        if self.edges.is_empty() || self.edges.len() != arguments.len() {
            return Err("proof join: context extension has the wrong predecessor arity".into());
        }
        check_at(
            env,
            &self.point.state.domains,
            pi(binder.domain.clone(), c("True")),
            Term::Sort { level: 0 },
        )?;
        for (edge, argument) in self.edges.iter().zip(&arguments) {
            check_at(
                env,
                &edge.domains,
                argument.clone(),
                substitute(&edge.arguments, &binder.domain)?,
            )?;
        }
        shift_state(&mut self.point.state, binder)?;
        for f in &mut self.point.source.facts {
            f.ty = shift(&f.ty, 0)?;
            f.proof = shift(&f.proof, 0)?;
        }
        for r in &mut self.point.source.rewrites {
            r.model = shift(&r.model, 0)?;
            r.left = shift(&r.left, 0)?;
            r.right = shift(&r.right, 0)?;
            r.proof = shift(&r.proof, 0)?;
        }
        for (edge, arg) in self.edges.iter_mut().zip(arguments) {
            edge.arguments.push(arg);
        }
        Ok(())
    }
}
fn runtime_model(
    env: &mut CheckedLogicEnv,
    state: &PointState,
    ty: &Ty,
    value: Option<&Term>,
) -> Result<Term> {
    crate::runtime_model::captured(
        env,
        &state.domains,
        &state.models.clone().into_iter().collect(),
        ty,
        value,
    )
}
fn guard_condition(tag: bool, term: &Term) -> Result<Term> {
    let mut head = term;
    let mut args = vec![];
    while let Term::App { r#fn, arg } = head {
        args.push(&**arg);
        head = r#fn;
    }
    if head == &cu("Eq", 1) && args.len() == 3 && args[2] == &c("Bool") && args[0] == &boolean(tag)
    {
        return Ok(args[1].clone());
    }
    Err("proof join: divergent predecessor is not a Boolean guard".into())
}
struct Choice<'a> {
    points: &'a [SourcePoint],
    shared: usize,
    condition: &'a Term,
    tags: [bool; 2],
    name: &'a str,
    ty: &'a Ty,
}
impl Choice<'_> {
    fn add(&self, env: &mut CheckedLogicEnv, joined: &mut JoinedPoint, tag: bool) -> Result<Term> {
        let index = self
            .tags
            .iter()
            .position(|t| *t == tag)
            .ok_or("proof join: missing conditional predecessor")?;
        let p = &self.points[index];
        let value = p.state.locals[self.name]
            .value
            .as_ref()
            .ok_or("proof join: missing branch value")?;
        let extra = joined.point.state.domains.len() - self.shared;
        let test = shifted(self.condition, extra)?;
        let original = runtime_model(env, &p.state, self.ty, Some(value))?;
        let model = shifted(
            &lower(&original, p.state.domains.len() - self.shared)?,
            extra,
        )?;
        if let Ok(common) = lower(value, p.state.domains.len() - self.shared) {
            return Ok(lam(
                bool_eq(test, boolean(tag)),
                shifted(&common, extra + 1)?,
            ));
        }
        let domain = pi(bool_eq(test.clone(), boolean(tag)), shift(&model, 0)?);
        let arguments = joined
            .edges
            .iter()
            .zip(self.points)
            .zip(self.tags)
            .map(|((edge, p), actual)| {
                let actual_test = substitute(&edge.arguments, &test)?;
                let actual_model = substitute(&edge.arguments, &model)?;
                let guard = b((p.state.domains.len() - 1 - self.shared) as u32);
                if tag == actual {
                    Ok(lam(
                        bool_eq(actual_test, boolean(tag)),
                        shift(
                            p.state.locals[self.name]
                                .value
                                .as_ref()
                                .ok_or("proof join: missing branch value")?,
                            0,
                        )?,
                    ))
                } else {
                    impossible_branch(&actual_model, &actual_test, &guard, actual)
                }
            })
            .collect::<Result<Vec<_>>>()?;
        joined.extend(
            env,
            Binder {
                path: vec![],
                origin: Origin::JoinChoice {
                    site: joined.point.id,
                    name: self.name.into(),
                    arm: tag,
                },
                domain,
            },
            arguments,
        )?;
        Ok(b(0))
    }
}
/// One initial binary join. Later continuations must extend this telescope,
/// preserving old captures; recomputing it after writes is not source flow.
pub fn merge_conditional(env: &mut CheckedLogicEnv, points: &[SourcePoint]) -> Result<JoinedPoint> {
    if let Ok(common) = merge_common(env, points) {
        return Ok(common);
    }
    let first = points
        .first()
        .ok_or("proof join: missing source predecessor")?;
    let shared_all = points.iter().fold(first.state.binders.len(), |shared, p| {
        first.state.binders[..shared]
            .iter()
            .zip(&p.state.binders)
            .take_while(|(a, b)| a == b)
            .count()
    });
    if first
        .state
        .binders
        .get(shared_all)
        .is_some_and(|b| matches!(b.origin, Origin::EnumPayload { .. } | Origin::EnumGuard(_)))
    {
        return enum_join::merge(env, points, shared_all);
    }
    let [left, right] = points else {
        return Err("proof join: nested conditional source captures are not represented".into());
    };
    let shared = left
        .state
        .binders
        .iter()
        .zip(&right.state.binders)
        .take_while(|(a, b)| a == b)
        .count();
    let lb = left
        .state
        .binders
        .get(shared)
        .ok_or("proof join: missing first branch guard")?;
    let rb = right
        .state
        .binders
        .get(shared)
        .ok_or("proof join: missing second branch guard")?;
    let (Origin::BranchGuard(lt), Origin::BranchGuard(rt)) = (&lb.origin, &rb.origin) else {
        return Err("proof join: first divergence is not a control guard".into());
    };
    if lb.path != rb.path || lt == rt {
        return Err("proof join: predecessors are not opposite arms of the same branch".into());
    }
    let condition = guard_condition(*lt, &lb.domain)?;
    if guard_condition(*rt, &rb.domain)? != condition {
        return Err("proof join: predecessor guards name different captures".into());
    }
    let tags = [*lt, *rt];
    let mut changed = vec![];
    for name in &left.state.local_order {
        let a = &left.state.locals[name];
        let Some(z) = right.state.locals.get(name) else {
            continue;
        };
        if a.ty != z.ty {
            return Err("proof join: source place types disagree".into());
        }
        if !a.readable || !z.readable {
            continue;
        }
        let (Some(a_value), Some(z_value)) = (&a.value, &z.value) else {
            continue;
        };
        let x = lower(a_value, left.state.domains.len() - shared).ok();
        let y = lower(z_value, right.state.domains.len() - shared).ok();
        if x.is_none() || x != y {
            changed.push((name.clone(), a.ty.clone()));
        }
    }
    let mut skeleton = points.to_vec();
    for p in &mut skeleton {
        for (name, _) in &changed {
            if let Some(l) = p.state.locals.get_mut(name) {
                l.value = None;
                l.readable = false;
            }
        }
    }
    let mut joined = merge_common(env, &skeleton)?;
    for (name, ty) in changed {
        let choices = Choice {
            points,
            shared,
            condition: &condition,
            tags,
            name: &name,
            ty: &ty,
        };
        let yes = choices.add(env, &mut joined, true)?;
        let before = joined.point.state.domains.len();
        let no = choices.add(env, &mut joined, false)?;
        let yes = shifted(&yes, joined.point.state.domains.len() - before)?;
        let original = runtime_model(
            env,
            &points[0].state,
            &ty,
            points[0].state.locals[&name].value.as_ref(),
        )?;
        let model = shifted(
            &lower(&original, points[0].state.domains.len() - shared)?,
            joined.point.state.domains.len() - shared,
        )?;
        let values = points
            .iter()
            .map(|p| {
                p.state.locals[&name]
                    .value
                    .clone()
                    .ok_or("proof join: missing source value".into())
            })
            .collect::<Result<Vec<_>>>()?;
        joined.extend(
            env,
            Binder {
                path: vec![],
                origin: Origin::JoinValue {
                    site: joined.point.id,
                    name: name.clone(),
                },
                domain: model.clone(),
            },
            values,
        )?;
        let model = shift(&model, 0)?;
        let test = shifted(&condition, joined.point.state.domains.len() - shared)?;
        let yes = shift(&yes, 0)?;
        let no = shift(&no, 0)?;
        let equation = equal(
            model.clone(),
            b(0),
            selected_value(model.clone(), test.clone(), yes.clone(), no.clone()),
        );
        let witnesses = joined
            .edges
            .iter()
            .zip(points)
            .zip(tags)
            .map(|((edge, p), actual)| {
                Ok(apply(
                    selection_equation(actual),
                    [
                        substitute(&edge.arguments, &model)?,
                        substitute(&edge.arguments, &test)?,
                        substitute(&edge.arguments, &yes)?,
                        substitute(&edge.arguments, &no)?,
                        b((p.state.domains.len() - 1 - shared) as u32),
                    ],
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        let ordinal = joined.point.state.domains.len() - shared;
        joined.extend(
            env,
            Binder {
                path: vec![],
                origin: Origin::JoinFact {
                    site: joined.point.id,
                    ordinal,
                },
                domain: equation.clone(),
            },
            witnesses,
        )?;
        let local = joined
            .point
            .state
            .locals
            .get_mut(&name)
            .ok_or("proof join: source local disappeared")?;
        local.value = Some(b(1));
        local.readable = true;
        joined.point.source.facts.push(control::Fact {
            origin: control::FactOrigin::JoinValue(joined.point.id, name),
            owner: *joined.point.source.scopes.last().unwrap(),
            ty: shift(&equation, 0)?,
            proof: b(0),
        });
    }
    Ok(joined)
}
/// Inverse substitution requires agreement across every real predecessor.
pub fn abstract_images(edges: &[Edge], terms: &[Term]) -> Result<Term> {
    if edges.is_empty() || edges.len() != terms.len() {
        return Err("proof join: capture abstraction has the wrong predecessor arity".into());
    }
    let arity = edges[0].arguments.len();
    if edges.iter().any(|e| e.arguments.len() != arity) {
        return Err("proof join: capture substitutions disagree in arity".into());
    }
    fn go(edges: &[Edge], values: &[&Term], depth: u32) -> Result<Term> {
        let arity = edges[0].arguments.len();
        for i in (0..arity).rev() {
            if edges.iter().zip(values).all(|(edge, value)| {
                if depth == 0 {
                    &edge.arguments[i] == *value
                } else {
                    shifted(&edge.arguments[i], depth as usize).as_ref() == Ok(*value)
                }
            }) {
                return Ok(b(depth + (arity - 1 - i) as u32));
            }
        }
        let first = values[0];
        Ok(match first {
            Term::Bound { index } if *index < depth && values.iter().all(|v| *v == first) => {
                first.clone()
            }
            Term::Bound { .. } => {
                return Err("proof join: current capture has no shared source image".into());
            }
            Term::App { .. } => {
                let pairs = values
                    .iter()
                    .map(|t| match t {
                        Term::App { r#fn, arg } => Ok((&**r#fn, &**arg)),
                        _ => Err("proof join: current capture shapes differ".to_string()),
                    })
                    .collect::<Result<Vec<_>>>()?;
                app(
                    go(edges, &pairs.iter().map(|p| p.0).collect::<Vec<_>>(), depth)?,
                    go(edges, &pairs.iter().map(|p| p.1).collect::<Vec<_>>(), depth)?,
                )
            }
            Term::Lam { .. } | Term::Pi { .. } => {
                let lambda = matches!(first, Term::Lam { .. });
                let pairs = values
                    .iter()
                    .map(|t| match (t, lambda) {
                        (Term::Lam { domain, body }, true) | (Term::Pi { domain, body }, false) => {
                            Ok((&**domain, &**body))
                        }
                        _ => Err("proof join: capture binder shapes differ".to_string()),
                    })
                    .collect::<Result<Vec<_>>>()?;
                let domain = go(edges, &pairs.iter().map(|p| p.0).collect::<Vec<_>>(), depth)?;
                let body = go(
                    edges,
                    &pairs.iter().map(|p| p.1).collect::<Vec<_>>(),
                    depth + 1,
                )?;
                if lambda {
                    lam(domain, body)
                } else {
                    pi(domain, body)
                }
            }
            Term::LetE { .. } => {
                let parts = values
                    .iter()
                    .map(|t| match t {
                        Term::LetE {
                            r#type,
                            value,
                            body,
                        } => Ok((&**r#type, &**value, &**body)),
                        _ => Err("proof join: capture let shapes differ".to_string()),
                    })
                    .collect::<Result<Vec<_>>>()?;
                Term::LetE {
                    r#type: Box::new(go(
                        edges,
                        &parts.iter().map(|p| p.0).collect::<Vec<_>>(),
                        depth,
                    )?),
                    value: Box::new(go(
                        edges,
                        &parts.iter().map(|p| p.1).collect::<Vec<_>>(),
                        depth,
                    )?),
                    body: Box::new(go(
                        edges,
                        &parts.iter().map(|p| p.2).collect::<Vec<_>>(),
                        depth + 1,
                    )?),
                }
            }
            _ => {
                if values.iter().any(|v| *v != first) {
                    return Err("proof join: current capture constants differ".into());
                }
                first.clone()
            }
        })
    }
    go(edges, &terms.iter().collect::<Vec<_>>(), 0)
}

#[derive(Clone, Debug)]
pub struct FlowState {
    pub joined: JoinedPoint,
    pub predecessors: Vec<SourcePoint>,
}
impl FlowState {
    /// Enter an actual source arm after a previous join. Only its model-derived
    /// control guard is introduced; lexical scope events remain explicit.
    pub fn enter_branch(self, env: &mut CheckedLogicEnv, next: Vec<SourcePoint>) -> Result<Self> {
        if next.is_empty()
            || next.len() != self.predecessors.len()
            || next.len() != self.joined.edges.len()
        {
            return Err("proof join: branch changes its incoming predecessor count".into());
        }
        let first = &next[0];
        if next.iter().any(|p| {
            p.id != first.id
                || p.boundary != first.boundary
                || p.source.scopes != self.joined.point.source.scopes
        }) {
            return Err("proof join: branch source scopes disagree".into());
        }
        let mut edges = vec![];
        let mut guards = vec![];
        for ((previous, following), edge) in
            self.predecessors.iter().zip(&next).zip(&self.joined.edges)
        {
            let old = &previous.state.binders;
            if !following.state.binders.starts_with(old)
                || following.state.binders.len() != old.len() + 1
                || edge.domains != previous.state.domains
            {
                return Err(
                    "proof join: branch must extend its exact predecessor by one guard".into(),
                );
            }
            let guard = following.state.binders.last().unwrap();
            guards.push(guard);
            edges.push(Edge {
                domains: following.state.domains.clone(),
                arguments: edge
                    .arguments
                    .iter()
                    .map(|t| shift(t, 0))
                    .collect::<Result<_>>()?,
            });
        }
        let guard = guards[0];
        if guards
            .iter()
            .any(|g| g.path != guard.path || g.origin != guard.origin)
        {
            return Err("proof join: branch guards have different origins".into());
        }
        let Origin::BranchGuard(tag) = guard.origin else {
            return Err("proof join: branch premise is not a model-derived guard".into());
        };
        // A source capture may itself have the image `false` or `true`.
        // Abstract the tested value while preserving the branch's actual tag.
        let tests = guards
            .iter()
            .map(|g| shift(&guard_condition(tag, &g.domain)?, 0))
            .collect::<Result<Vec<_>>>()?;
        let domain = bool_eq(abstract_images(&edges, &tests)?, boolean(tag));
        let mut joined = self.joined;
        joined.edges = edges;
        joined.point.id = first.id;
        joined.point.boundary = first.boundary.clone();
        joined.extend(
            env,
            Binder {
                path: guard.path.clone(),
                origin: guard.origin.clone(),
                domain: domain.clone(),
            },
            next.iter().map(|_| b(0)).collect(),
        )?;
        for (name, value) in &mut joined.point.state.locals {
            value.readable &= next
                .iter()
                .all(|p| p.state.locals.get(name).is_some_and(|v| v.readable));
        }
        joined.point.source.facts.push(control::Fact {
            origin: control::FactOrigin::Runtime {
                path: guard.path.clone(),
                origin: guard.origin.clone(),
            },
            owner: *joined.point.source.scopes.last().unwrap(),
            ty: shift(&domain, 0)?,
            proof: b(0),
        });
        Ok(Self {
            joined,
            predecessors: next,
        })
    }

    pub fn advance_straight(
        self,
        env: &mut CheckedLogicEnv,
        next: Vec<SourcePoint>,
    ) -> Result<Self> {
        self.advance_runtime(env, next, false)
    }

    /// Transport exactly the actual payload binders and selected-variant
    /// premise into the current shared source context.
    pub fn enter_enum_branch(
        self,
        env: &mut CheckedLogicEnv,
        next: Vec<SourcePoint>,
    ) -> Result<Self> {
        for (previous, following) in self.predecessors.iter().zip(&next) {
            let suffix = following
                .state
                .binders
                .get(previous.state.binders.len()..)
                .ok_or("proof join: enum arm shortened its predecessor")?;
            let guard = suffix
                .last()
                .ok_or("proof join: enum arm has no constructor premise")?;
            let Origin::EnumGuard(tag) = &guard.origin else {
                return Err("proof join: enum arm ends with a different premise".into());
            };
            if following.boundary.phase != control::Phase::Before
                || !following.boundary.path.starts_with(&guard.path)
                || following.boundary.path.len() <= guard.path.len()
            {
                return Err("proof join: enum entry is outside its actual arm".into());
            }
            let mut names = std::collections::BTreeSet::new();
            for binder in &suffix[..suffix.len() - 1] {
                let Origin::EnumPayload { variant, name, .. } = &binder.origin else {
                    return Err("proof join: enum entry includes a non-payload binder".into());
                };
                if variant != tag
                    || binder.path != guard.path
                    || name.as_ref().is_some_and(|n| !names.insert(n))
                {
                    return Err("proof join: enum payload origins differ or repeat".into());
                }
            }
        }
        self.advance_runtime(env, next, true)
    }

    fn advance_runtime(
        self,
        env: &mut CheckedLogicEnv,
        next: Vec<SourcePoint>,
        enum_arm: bool,
    ) -> Result<Self> {
        if next.is_empty()
            || next.len() != self.predecessors.len()
            || next.len() != self.joined.edges.len()
        {
            return Err("proof join: persistent continuation changes predecessor count".into());
        }
        let first = &next[0];
        if next.iter().any(|p| {
            p.id != first.id
                || p.boundary != first.boundary
                || p.source.scopes != self.joined.point.source.scopes
        }) {
            return Err("proof join: persistent lexical transition is not represented".into());
        }
        let mut suffixes = vec![];
        let mut edges = vec![];
        for ((previous, following), edge) in
            self.predecessors.iter().zip(&next).zip(&self.joined.edges)
        {
            let old = &previous.state.binders;
            if !following.state.binders.starts_with(old) || edge.domains != previous.state.domains {
                return Err(
                    "proof join: continuation does not extend its exact runtime predecessor".into(),
                );
            }
            let suffix = &following.state.binders[old.len()..];
            edges.push(Edge {
                domains: following.state.domains.clone(),
                arguments: edge
                    .arguments
                    .iter()
                    .map(|t| shifted(t, suffix.len()))
                    .collect::<Result<_>>()?,
            });
            suffixes.push(suffix);
        }
        let shape = suffixes[0]
            .iter()
            .map(|b| (&b.path, &b.origin))
            .collect::<Vec<_>>();
        if suffixes
            .iter()
            .any(|s| s.iter().map(|b| (&b.path, &b.origin)).collect::<Vec<_>>() != shape)
        {
            return Err("proof join: divergent continuation binders are not represented".into());
        }
        let mut joined = self.joined;
        joined.edges = edges;
        joined.point.id = first.id;
        joined.point.boundary = first.boundary.clone();
        joined.point.source.facts.retain(|fact| {
            !matches!(fact.origin, control::FactOrigin::Runtime { .. })
                || next
                    .iter()
                    .all(|p| p.source.facts.iter().any(|f| f.origin == fact.origin))
        });
        for (index, (path, origin)) in shape.iter().enumerate() {
            let allowed = if enum_arm {
                matches!(origin, Origin::EnumPayload { .. } | Origin::EnumGuard(_))
            } else {
                matches!(
                    origin,
                    Origin::CallFinal(_)
                        | Origin::CallResult(_)
                        | Origin::CallGuarantee
                        | Origin::ComparisonResult(_)
                        | Origin::ComparisonFacts
                        | Origin::ResourceProof(_)
                        | Origin::ResourceValue(_)
                        | Origin::ResourceSnapshotRange
                )
            };
            if !allowed {
                return Err("proof join: continuing source branches are not represented by straight-line advance".into());
            }
            let domains = suffixes
                .iter()
                .map(|suffix| shifted(&suffix[index].domain, suffix.len() - index))
                .collect::<Result<Vec<_>>>()?;
            let domain = abstract_images(&joined.edges, &domains)?;
            let arguments = suffixes
                .iter()
                .map(|suffix| b((suffix.len() - 1 - index) as u32))
                .collect();
            joined.extend(
                env,
                Binder {
                    path: (*path).clone(),
                    origin: (*origin).clone(),
                    domain: domain.clone(),
                },
                arguments,
            )?;
            let fact_origin = control::FactOrigin::Runtime {
                path: (*path).clone(),
                origin: (*origin).clone(),
            };
            if matches!(
                origin,
                Origin::CallGuarantee
                    | Origin::ComparisonFacts
                    | Origin::EnumGuard(_)
                    | Origin::ResourceProof(_)
                    | Origin::ResourceSnapshotRange
            ) && next
                .iter()
                .all(|p| p.source.facts.iter().any(|f| f.origin == fact_origin))
            {
                joined.point.source.facts.push(control::Fact {
                    origin: fact_origin,
                    owner: *joined.point.source.scopes.last().unwrap(),
                    ty: shift(&domain, 0)?,
                    proof: b(0),
                });
            }
        }
        let mut locals = BTreeMap::new();
        let mut order = vec![];
        for name in &first.state.local_order {
            let binding = &first.state.locals[name];
            let bindings = next
                .iter()
                .filter_map(|p| p.state.locals.get(name))
                .collect::<Vec<_>>();
            if bindings.len() != next.len() {
                continue;
            }
            if bindings.iter().any(|b| b.ty != binding.ty) {
                return Err("proof join: continuing source place types disagree".into());
            }
            let mut updated = binding.clone();
            if bindings.iter().any(|b| !b.readable || b.value.is_none()) {
                updated.value = None;
                updated.readable = false;
            } else {
                let value = abstract_images(
                    &joined.edges,
                    &bindings
                        .iter()
                        .map(|b| b.value.clone().unwrap())
                        .collect::<Vec<_>>(),
                )?;
                let model = runtime_model(env, &joined.point.state, &binding.ty, Some(&value))?;
                for (edge, actual) in joined.edges.iter().zip(&bindings) {
                    let ty = substitute(&edge.arguments, &model)?;
                    let image = substitute(&edge.arguments, &value)?;
                    let actual = actual.value.clone().unwrap();
                    check_at(
                        env,
                        &edge.domains,
                        apply(cu("Eq.refl", 1), [ty.clone(), actual.clone()]),
                        equal(ty, image, actual),
                    )?;
                }
                updated.value = Some(value);
                updated.readable = true;
            }
            locals.insert(name.clone(), updated);
            order.push(name.clone());
        }
        joined.point.state.locals = locals;
        joined.point.state.local_order = order;
        Ok(Self {
            joined,
            predecessors: next,
        })
    }
    pub fn event(&mut self, env: &mut CheckedLogicEnv, event: &control::EventKind) -> Result<()> {
        self.joined
            .point
            .source
            .event(env, &self.joined.point.state, event)
    }
}
/// Join named logical bindings through the checked runtime substitutions.
/// Each binding type must have one shared image, and each predecessor supplies
/// a checked value in that image.
pub fn merge_named(env: &mut CheckedLogicEnv, points: &[SourcePoint]) -> Result<JoinedPoint> {
    let joined = merge_conditional(env, points)?;
    merge_named_into(env, joined, points)
}

/// Recover named witnesses over an explicitly checked source cutpoint. This
/// also serves loop exits, whose source context excludes iteration premises.
pub fn merge_named_into(
    env: &mut CheckedLogicEnv,
    mut joined: JoinedPoint,
    points: &[SourcePoint],
) -> Result<JoinedPoint> {
    if points.is_empty() || points.len() != joined.edges.len() {
        return Err(
            "proof join: named predecessors differ from the supplied source context".into(),
        );
    }
    if points
        .iter()
        .zip(&joined.edges)
        .any(|(p, e)| p.state.domains != e.domains)
    {
        return Err("proof join: named predecessor telescope differs".into());
    }
    if points.iter().any(|p| {
        p.id != joined.point.id
            || p.boundary != joined.point.boundary
            || p.source.scopes != joined.point.source.scopes
    }) {
        return Err("proof join: named predecessor source site or scopes differ".into());
    }
    let first = points
        .first()
        .ok_or("proof join: missing named predecessor")?;
    for candidate in &first.source.facts {
        let (id, level) = match candidate.origin {
            control::FactOrigin::Named(id) => (id, 0),
            control::FactOrigin::NamedValue(id) => (id, 1),
            _ => continue,
        };
        let mut matching = vec![];
        for point in points {
            let facts = point
                .source
                .facts
                .iter()
                .filter(|f| f.origin.binding() == Some(id) && f.owner == candidate.owner)
                .collect::<Vec<_>>();
            if facts.len() > 1 {
                return Err("proof join: duplicate named proof on a predecessor".into());
            }
            if let [fact] = facts.as_slice() {
                if fact.origin != candidate.origin {
                    return Err("proof join: named binding changes kind on a predecessor".into());
                }
                if !point.source.scopes.contains(&fact.owner) {
                    return Err("proof join: named proof has no active owner".into());
                }
                check_at(
                    env,
                    &point.state.domains,
                    fact.ty.clone(),
                    Term::Sort { level },
                )?;
                check_at(
                    env,
                    &point.state.domains,
                    fact.proof.clone(),
                    fact.ty.clone(),
                )?;
                matching.push(*fact);
            }
        }
        if matching.len() != points.len()
            || joined
                .point
                .source
                .facts
                .iter()
                .any(|f| f.origin == candidate.origin)
        {
            continue;
        }
        let domain = captured::recover_images(
            env,
            &mut joined,
            &matching.iter().map(|f| f.ty.clone()).collect::<Vec<_>>(),
        )?;
        let ordinal = joined.point.state.domains.len();
        joined.extend(
            env,
            Binder {
                path: vec![],
                origin: Origin::JoinFact {
                    site: joined.point.id,
                    ordinal,
                },
                domain: domain.clone(),
            },
            matching.iter().map(|f| f.proof.clone()).collect(),
        )?;
        joined.point.source.facts.push(control::Fact {
            ty: shift(&domain, 0)?,
            proof: b(0),
            ..candidate.clone()
        });
    }
    Ok(joined)
}

/// The caller checks the declared source template at current captures. This
/// layer checks its new proof and retains the existing declaration's owner.
pub fn replace_named(
    env: &mut CheckedLogicEnv,
    point: &mut SourcePoint,
    id: u32,
    ty: Term,
    proof: Term,
) -> Result<()> {
    let positions = point
        .source
        .facts
        .iter()
        .enumerate()
        .filter_map(|(i, f)| (f.origin == control::FactOrigin::Named(id)).then_some(i))
        .collect::<Vec<_>>();
    let [position] = positions.as_slice() else {
        return Err("proof join: assigned named proof is absent or ambiguous".into());
    };
    if !point
        .source
        .scopes
        .contains(&point.source.facts[*position].owner)
    {
        return Err("proof join: assigned named proof has no active owner".into());
    }
    check_at(
        env,
        &point.state.domains,
        ty.clone(),
        Term::Sort { level: 0 },
    )?;
    check_at(env, &point.state.domains, proof.clone(), ty.clone())?;
    point.source.facts[*position].ty = ty;
    point.source.facts[*position].proof = proof;
    Ok(())
}
/// Initial join followed by persistent straight-line source actions. Later
/// forks and loops require their own traversal and are explicitly rejected.
pub fn with_persistent_events(
    mut environment: CheckedLogicEnv,
    plan: control::Plan,
    events: &[control::Event],
) -> Result<JoinedPlan> {
    use control::{Event, EventKind};
    let mut next_id = events
        .iter()
        .filter_map(|e| match e.kind {
            EventKind::Site(id) => Some(id),
            _ => None,
        })
        .max()
        .unwrap_or(0)
        .checked_add(1)
        .ok_or("proof join: site identity exhausted")?;
    let mut started = false;
    let mut raw_events = vec![];
    let mut actions = vec![];
    for event in events {
        match &event.kind {
            EventKind::Site(id) => {
                started = true;
                raw_events.push(event.clone());
                actions.push((*id, event.kind.clone()));
            }
            EventKind::Enter { .. } | EventKind::Leave(_) => {
                if started {
                    raw_events.push(Event {
                        boundary: event.boundary.clone(),
                        kind: EventKind::Site(next_id),
                    });
                    actions.push((next_id, event.kind.clone()));
                    next_id = next_id
                        .checked_add(1)
                        .ok_or("proof join: site identity exhausted")?;
                }
                raw_events.push(event.clone());
            }
            _ => {
                started = true;
                raw_events.push(Event {
                    boundary: event.boundary.clone(),
                    kind: EventKind::Site(next_id),
                });
                actions.push((next_id, event.kind.clone()));
                next_id = next_id
                    .checked_add(1)
                    .ok_or("proof join: site identity exhausted")?;
            }
        }
    }
    let raw = control::with_events_mode(&mut environment, plan, &raw_events, true)?;
    let mut incoming = BTreeMap::<u32, Vec<SourcePoint>>::new();
    for point in raw.points {
        incoming.entry(point.id).or_default().push(point);
    }
    let mut flow: Option<FlowState> = None;
    let mut output = vec![];
    for (id, action) in actions {
        let points = incoming
            .get(&id)
            .ok_or("proof join: missing action source site")?
            .clone();
        let mut next = match flow.take() {
            None => FlowState {
                joined: merge_conditional(&mut environment, &points)?,
                predecessors: points,
            },
            Some(old) => old.advance_straight(&mut environment, points)?,
        };
        if matches!(action, EventKind::Site(_)) {
            output.push(next.joined.clone());
        } else {
            next.event(&mut environment, &action)?;
        }
        flow = Some(next);
    }
    output.sort_by_key(|p| p.point.id);
    Ok(JoinedPlan {
        kernel: raw.kernel,
        points: output,
    })
}

/// Merge arm source contexts and compose their checked transports to actual
/// runtime predecessors. Every real continuing edge occurs exactly once.
pub fn join_continuations(
    env: &mut CheckedLogicEnv,
    arms: &[FlowState],
    order: Vec<SourcePoint>,
) -> Result<FlowState> {
    if arms.is_empty() {
        return Err("proof join: there is no continuing source arm".into());
    }
    let source = merge_named(
        env,
        &arms
            .iter()
            .map(|a| a.joined.point.clone())
            .collect::<Vec<_>>(),
    )?;
    compose_continuations(env, source, arms, order)
}

/// Compose a separately checked source cutpoint with all arm transports. Loop
/// exits use this without reintroducing an ordinary branch's private facts.
pub fn compose_continuations(
    env: &mut CheckedLogicEnv,
    mut source: JoinedPoint,
    arms: &[FlowState],
    order: Vec<SourcePoint>,
) -> Result<FlowState> {
    if arms.is_empty() || source.edges.len() != arms.len() {
        return Err("proof join: source cutpoint omitted an arm".into());
    }
    let mut flattened = vec![];
    for (arm, transport) in arms.iter().zip(&source.edges) {
        if transport.domains != arm.joined.point.state.domains
            || arm.joined.edges.len() != arm.predecessors.len()
        {
            return Err("proof join: arm substitution does not target its source context".into());
        }
        for (predecessor, edge) in arm.predecessors.iter().zip(&arm.joined.edges) {
            if edge.domains != predecessor.state.domains {
                return Err(
                    "proof join: composed edge does not target its actual predecessor".into(),
                );
            }
            let arguments = transport
                .arguments
                .iter()
                .map(|t| substitute(&edge.arguments, t))
                .collect::<Result<Vec<_>>>()?;
            let domains = &source.point.state.domains;
            if arguments.len() != domains.len() {
                return Err("proof join: composed edge has the wrong arity".into());
            }
            for (i, domain) in domains.iter().enumerate() {
                check_at(
                    env,
                    &edge.domains,
                    arguments[i].clone(),
                    substitute(&arguments[..i], domain)?,
                )?;
            }
            flattened.push((
                predecessor,
                Edge {
                    domains: edge.domains.clone(),
                    arguments,
                },
            ));
        }
    }
    if order.len() != flattened.len() {
        return Err("proof join: continuing predecessor coverage differs".into());
    }
    let mut edges = vec![];
    for predecessor in &order {
        let matching = flattened
            .iter()
            .enumerate()
            .filter_map(|(i, (p, _))| (*p == predecessor).then_some(i))
            .collect::<Vec<_>>();
        let [index] = matching.as_slice() else {
            return Err("proof join: continuing predecessor is missing or duplicated".into());
        };
        edges.push(flattened.remove(*index).1);
    }
    if !flattened.is_empty() {
        return Err("proof join: an arm predecessor was omitted".into());
    }
    source.edges = edges;
    Ok(FlowState {
        joined: source,
        predecessors: order,
    })
}
