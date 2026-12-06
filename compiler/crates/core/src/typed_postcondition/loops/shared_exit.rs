//! Shared source exits retain the original outer context, fresh current
//! values, and explicitly carried named proofs. Historical proof captures
//! remain separate from current contents. Every actual break must be supplied.
use super::*;
use crate::typed_postcondition::control::{Binder, Fact, FactOrigin, Origin, SourcePoint};
use crate::typed_postcondition::join::{
    self, Edge, FlowState, JoinedPoint, Predecessor, SourceLemma,
};

fn named(point: &SourcePoint, id: u32) -> Result<&Fact> {
    let mut facts = point
        .source
        .facts
        .iter()
        .filter(|f| f.origin == FactOrigin::Named(id));
    let fact = facts
        .next()
        .ok_or("proof loop exit: named proof is missing")?;
    if facts.next().is_some() {
        return Err("proof loop exit: duplicate named proof".into());
    }
    Ok(fact)
}
fn model(
    env: &mut CheckedLogicEnv,
    point: &SourcePoint,
    ty: &Ty,
    value: Option<&Term>,
) -> Result<Term> {
    crate::runtime_model::captured(
        env,
        &point.state.domains,
        &point.state.models.clone().into_iter().collect(),
        ty,
        value,
    )
}

pub fn derive(
    env: &mut CheckedLogicEnv,
    outer: &SourcePoint,
    points: Vec<SourcePoint>,
    outer_arguments: Vec<Vec<Term>>,
    changed: &[String],
    kept_ids: &[u32],
    templates: &[KeptTemplate],
) -> Result<FlowState> {
    let first = points
        .first()
        .ok_or("proof loop exit: no continuing break")?;
    if points.len() != outer_arguments.len() {
        return Err("proof loop exit: predecessor arity differs".into());
    }
    if changed.iter().collect::<BTreeSet<_>>().len() != changed.len()
        || kept_ids.iter().collect::<BTreeSet<_>>().len() != kept_ids.len()
    {
        return Err("proof loop exit: duplicated place or proof declaration".into());
    }
    if templates
        .iter()
        .map(|t| t.id)
        .collect::<BTreeSet<_>>()
        .len()
        != templates.len()
        || templates.iter().any(|t| !kept_ids.contains(&t.id))
    {
        return Err("proof loop exit: mismatched kept templates".into());
    }
    if points.iter().any(|p| {
        p.id != first.id || p.boundary != first.boundary || p.source.scopes != outer.source.scopes
    }) {
        return Err("proof loop exit: source site or lexical cleanup differs".into());
    }
    let edges = points
        .iter()
        .zip(outer_arguments)
        .map(|(p, arguments)| Edge {
            domains: p.state.domains.clone(),
            arguments,
        })
        .collect::<Vec<_>>();
    join::instantiate(
        env,
        &SourceLemma {
            domains: outer.state.domains.clone(),
            goal: c("True"),
            proof: c("True.intro"),
        },
        &edges
            .iter()
            .map(|e| Predecessor {
                domains: e.domains.clone(),
                arguments: e.arguments.clone(),
                goal: c("True"),
            })
            .collect::<Vec<_>>(),
    )?;
    let is_kept = |f: &Fact| matches!(f.origin, FactOrigin::Named(id) if kept_ids.contains(&id));
    for id in kept_ids {
        let declared = named(outer, *id)?;
        for point in &points {
            let fact = named(point, *id)?;
            if fact.owner != declared.owner || !outer.source.scopes.contains(&fact.owner) {
                return Err("proof loop exit: kept proof changed lexical owner".into());
            }
        }
    }
    for fact in &outer.source.facts {
        let FactOrigin::Named(id) = fact.origin else {
            continue;
        };
        if kept_ids.contains(&id) {
            continue;
        }
        for (point, edge) in points.iter().zip(&edges) {
            let actual = named(point, id)?;
            if actual.owner != fact.owner {
                return Err("proof loop exit: retained proof changed owner".into());
            }
            check_at(
                env,
                &edge.domains,
                actual.proof.clone(),
                join::substitute(&edge.arguments, &fact.ty)?,
            )?;
        }
    }
    let mut source = outer.clone();
    source.id = first.id;
    source.boundary = first.boundary.clone();
    source.source.facts.retain(|f| !is_kept(f));
    let mut joined = JoinedPoint {
        point: source,
        edges,
    };
    for name in changed {
        let local = joined
            .point
            .state
            .locals
            .get(name)
            .ok_or("proof loop exit: changed place has no outer declaration")?;
        let domain = model(env, &joined.point, &local.ty, local.value.as_ref())?;
        let values = points
            .iter()
            .map(|p| {
                let actual = p
                    .state
                    .locals
                    .get(name)
                    .ok_or("proof loop exit: current place disappeared")?;
                if actual.ty != local.ty || !actual.readable {
                    return Err(
                        "proof loop exit: current place changed type or is unavailable".into(),
                    );
                }
                actual
                    .value
                    .clone()
                    .ok_or("proof loop exit: current place is uninitialized".into())
            })
            .collect::<Result<Vec<_>>>()?;
        joined.extend(
            env,
            Binder {
                path: vec![],
                origin: Origin::JoinValue {
                    site: first.id,
                    name: name.clone(),
                },
                domain,
            },
            values,
        )?;
        let local = joined.point.state.locals.get_mut(name).unwrap();
        local.value = Some(Term::Bound { index: 0 });
        local.readable = true;
        local.unavailable_at = None;
    }
    for (name, local) in &joined.point.state.locals {
        if changed.contains(name) {
            continue;
        }
        for (point, edge) in points.iter().zip(&joined.edges) {
            let actual = point
                .state
                .locals
                .get(name)
                .ok_or("proof loop exit: outer place disappeared")?;
            if actual.ty != local.ty || actual.readable != local.readable {
                return Err("proof loop exit: outer place type or availability differs".into());
            }
            match (&local.value, &actual.value) {
                (None, None) => {}
                (Some(value), Some(actual)) => {
                    let model = join::substitute(
                        &edge.arguments,
                        &model(env, &joined.point, &local.ty, local.value.as_ref())?,
                    )?;
                    let expected = join::substitute(&edge.arguments, value)?;
                    check_at(
                        env,
                        &edge.domains,
                        applied(
                            Term::Constant {
                                name: "Eq.refl".into(),
                                levels: vec![1],
                            },
                            [model.clone(), actual.clone()],
                        ),
                        applied(
                            Term::Constant {
                                name: "Eq".into(),
                                levels: vec![1],
                            },
                            [model, expected, actual.clone()],
                        ),
                    )?;
                }
                _ => return Err("proof loop exit: outer capture availability changed".into()),
            }
        }
    }
    let selected = points
        .iter()
        .map(|p| {
            let mut p = p.clone();
            p.source.facts.retain(is_kept);
            p.source.rewrites.clear();
            p
        })
        .collect::<Vec<_>>();
    for template in templates {
        let witnesses = selected
            .iter()
            .map(|point| named(point, template.id))
            .collect::<Result<Vec<_>>>()?;
        let values = changed
            .iter()
            .map(|name| {
                joined.point.state.locals[name]
                    .value
                    .clone()
                    .ok_or("proof loop exit: current place is uninitialized".into())
            })
            .collect::<Result<Vec<_>>>()?;
        let depth = joined.point.state.domains.len();
        let family = shifts(&template.family, depth - outer.state.domains.len())?;
        let domain = applied(family, values);
        // Keep the declaration's relation when every stored witness still
        // proves it. A historical witness remains usable at its earlier type.
        let current = joined.edges.iter().zip(&witnesses).all(|(edge, fact)| {
            join::substitute(&edge.arguments, &domain)
                .and_then(|expected| check_at(env, &edge.domains, fact.proof.clone(), expected))
                .is_ok()
        });
        if current {
            joined.extend(
                env,
                Binder {
                    path: vec![],
                    origin: Origin::JoinFact {
                        site: joined.point.id,
                        ordinal: depth,
                    },
                    domain: domain.clone(),
                },
                witnesses.iter().map(|fact| fact.proof.clone()).collect(),
            )?;
            joined.point.source.facts.push(Fact {
                ty: shift(&domain, 0)?,
                proof: Term::Bound { index: 0 },
                ..witnesses[0].clone()
            });
        }
    }
    let joined = join::merge_named_into(env, joined, &selected)?;
    Ok(FlowState {
        joined,
        predecessors: points,
    })
}
