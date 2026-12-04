//! An exit condition is exported only with a checked witness at every exit.
//! Source traversal determines whether an exit is the failed while condition;
//! an explicit break supplies no condition. This is not a source preservation
//! proof and cannot make a private iteration value a current exit value.
use super::*;
use crate::typed_postcondition::control::{Binder, Fact, FactOrigin, Origin};
use crate::typed_postcondition::join::{self, FlowState};

pub fn retain(
    env: &mut CheckedLogicEnv,
    mut flow: FlowState,
    conditions: &[Option<(Term, Term)>],
) -> Result<FlowState> {
    if conditions.is_empty() || conditions.len() != flow.joined.edges.len() {
        return Err("proof loop condition: missing exit predecessor".into());
    }
    let site = flow.joined.point.id;
    let Some(facts) = conditions
        .iter()
        .map(Option::as_ref)
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(flow);
    };
    let domain = join::abstract_images(
        &flow.joined.edges,
        &facts.iter().map(|(ty, _)| ty.clone()).collect::<Vec<_>>(),
    )?;
    check_at(
        env,
        &flow.joined.point.state.domains,
        domain.clone(),
        Term::Sort { level: 0 },
    )?;
    let owner = *flow
        .joined
        .point
        .source
        .scopes
        .last()
        .ok_or("proof loop condition: no enclosing source scope")?;
    flow.joined.extend(
        env,
        Binder {
            path: vec![],
            origin: Origin::JoinFact { site, ordinal: 0 },
            domain: domain.clone(),
        },
        facts.iter().map(|(_, proof)| proof.clone()).collect(),
    )?;
    flow.joined.point.source.facts.push(Fact {
        origin: FactOrigin::Anonymous(site),
        owner,
        ty: shift(&domain, 0)?,
        proof: Term::Bound { index: 0 },
    });
    Ok(flow)
}
