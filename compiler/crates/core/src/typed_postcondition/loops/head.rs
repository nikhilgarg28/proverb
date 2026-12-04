//! A shared source head from all actual specialized runtime heads. Every
//! outer image, current value and invariant premise is a checked argument.
//! Entry and the complete body still need ordinary loop certificate proofs.
use super::*;
use crate::typed_postcondition::control::{Binder, Fact, FactOrigin, Origin, SourcePoint};
use crate::typed_postcondition::join::{
    self, Edge, FlowState, JoinedPoint, Predecessor, SourceLemma,
};
use std::collections::BTreeMap;

pub fn derive(
    env: &mut CheckedLogicEnv,
    entry: &FlowState,
    heads: Vec<SourcePoint>,
    carried: &[String],
    kept: &KeptInvariant,
) -> Result<FlowState> {
    let first = heads
        .first()
        .ok_or("proof loop head: missing actual head")?;
    if heads.len() != entry.predecessors.len()
        || heads.len() != entry.joined.edges.len()
        || carried.len() != kept.domains.len()
        || carried.iter().collect::<BTreeSet<_>>().len() != carried.len()
    {
        return Err("proof loop head: predecessor or carried-value arity differs".into());
    }
    if heads.iter().any(|p| {
        p.id != first.id
            || p.boundary != first.boundary
            || p.source.scopes != entry.joined.point.source.scopes
    }) {
        return Err("proof loop head: source site or scopes differ".into());
    }
    let count = carried.len() + 1;
    let mut edges = vec![];
    for ((before, head), edge) in entry
        .predecessors
        .iter()
        .zip(&heads)
        .zip(&entry.joined.edges)
    {
        if edge.domains != before.state.domains
            || head.state.binders.len() != before.state.binders.len() + count
            || !head.state.binders.starts_with(&before.state.binders)
        {
            return Err("proof loop head: actual head does not extend its entry telescope".into());
        }
        let models = before
            .state
            .models
            .iter()
            .map(|(n, t)| Ok((n.clone(), shifts(t, count)?)))
            .collect::<Result<BTreeMap<_, _>>>()?;
        let inputs = before
            .state
            .entry_inputs
            .iter()
            .map(|(n, t)| Ok((n.clone(), shifts(t, count)?)))
            .collect::<Result<Vec<_>>>()?;
        let evidence = before
            .state
            .evidence
            .iter()
            .map(|(a, t)| Ok((a.clone(), shifts(t, count)?)))
            .collect::<Result<Vec<_>>>()?;
        if head.state.models != models
            || head.state.entry_inputs != inputs
            || head.state.evidence != evidence
        {
            return Err("proof loop head: frozen captures or model identities changed".into());
        }
        for (name, binding) in &before.state.locals {
            let actual = head
                .state
                .locals
                .get(name)
                .ok_or("proof loop head: an entry place disappeared")?;
            if actual.ty != binding.ty {
                return Err("proof loop head: runtime place changed type".into());
            }
            if let Some(index) = carried.iter().position(|n| n == name) {
                if actual.value
                    != Some(Term::Bound {
                        index: (carried.len() - index) as u32,
                    })
                    || !actual.readable
                {
                    return Err(
                        "proof loop head: carried place is not its fresh header value".into(),
                    );
                }
            } else if actual.value
                != binding
                    .value
                    .as_ref()
                    .map(|t| shifts(t, count))
                    .transpose()?
                || actual.readable != binding.readable
            {
                return Err("proof loop head: a read-only capture changed".into());
            }
        }
        edges.push(Edge {
            domains: head.state.domains.clone(),
            arguments: edge
                .arguments
                .iter()
                .map(|t| shifts(t, count))
                .collect::<Result<_>>()?,
        });
    }
    let mut owners = BTreeMap::new();
    for template in &kept.templates {
        let facts = entry
            .joined
            .point
            .source
            .facts
            .iter()
            .filter(|f| f.origin == FactOrigin::Named(template.id))
            .collect::<Vec<_>>();
        let [fact] = facts.as_slice() else {
            return Err("proof loop head: a kept proof has no source declaration".into());
        };
        if !entry.joined.point.source.scopes.contains(&fact.owner) {
            return Err("proof loop head: a kept proof has no lexical owner".into());
        }
        owners.insert(template.id, fact.owner);
    }
    let mut point = entry.joined.point.clone();
    point.id = first.id;
    point.boundary = first.boundary.clone();
    point
        .source
        .facts
        .retain(|f| !matches!(f.origin,FactOrigin::Named(id) if owners.contains_key(&id)));
    let mut joined = JoinedPoint { point, edges };
    join::instantiate(
        env,
        &SourceLemma {
            domains: joined.point.state.domains.clone(),
            goal: c("True"),
            proof: c("True.intro"),
        },
        &joined
            .edges
            .iter()
            .map(|edge| Predecessor {
                domains: edge.domains.clone(),
                arguments: edge.arguments.clone(),
                goal: c("True"),
            })
            .collect::<Vec<_>>(),
    )?;
    for (name, domain) in carried.iter().zip(&kept.domains) {
        let binding = joined
            .point
            .state
            .locals
            .get(name)
            .ok_or("proof loop head: carried place has no source declaration")?;
        let values = heads
            .iter()
            .map(|head| {
                let actual = head
                    .state
                    .locals
                    .get(name)
                    .ok_or("proof loop head: actual carried place is absent")?;
                if actual.ty != binding.ty || !actual.readable {
                    return Err("proof loop head: carried type or readability differs".into());
                }
                actual
                    .value
                    .clone()
                    .ok_or("proof loop head: unavailable current capture".into())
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
                domain: domain.clone(),
            },
            values,
        )?;
        let binding = joined.point.state.locals.get_mut(name).unwrap();
        binding.value = Some(Term::Bound { index: 0 });
        binding.readable = true;
        binding.unavailable_at = None;
    }
    let values = carried
        .iter()
        .map(|name| joined.point.state.locals[name].value.clone().unwrap())
        .collect::<Vec<_>>();
    let premise = applied(kept.shifted(carried.len())?.predicate, values);
    joined.extend(
        env,
        Binder {
            path: vec![],
            origin: Origin::JoinFact {
                site: first.id,
                ordinal: joined.point.state.domains.len(),
            },
            domain: premise,
        },
        heads.iter().map(|_| Term::Bound { index: 0 }).collect(),
    )?;
    let values = carried
        .iter()
        .map(|name| joined.point.state.locals[name].value.clone().unwrap())
        .collect::<Vec<_>>();
    let current_kept = kept.shifted(count)?;
    for (id, _, proof) in current_kept.project(
        env,
        &joined.point.state.domains,
        &values,
        Term::Bound { index: 0 },
    )? {
        let template = current_kept
            .templates
            .iter()
            .find(|t| t.id == id)
            .ok_or("proof loop head: projected proof lost its family")?;
        let mut ty = template.family.clone();
        for value in &values {
            ty = match ty {
                Term::Lam { body, .. } => replace_invariant(&body, 0, value)?,
                other => app(other, value.clone()),
            };
        }
        check_at(env, &joined.point.state.domains, proof.clone(), ty.clone())?;
        let owner = *owners
            .get(&id)
            .ok_or("proof loop head: projected proof lost its declaration")?;
        joined.point.source.facts.push(Fact {
            origin: FactOrigin::Named(id),
            owner,
            ty,
            proof,
        });
    }
    Ok(FlowState {
        joined,
        predecessors: heads,
    })
}

#[cfg(test)]
#[path = "head_tests.rs"]
mod tests;
