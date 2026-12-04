//! A shared source exit checked once, then transported into each actual break.
//! The frontend must enumerate every break and reconstruct the complete body
//! certificate. Private iteration facts cannot become implicit exit facts.
use super::*;
use crate::typed_postcondition::join;

pub struct Context {
    pub outer_domains: Vec<Term>,
    pub domains: Vec<Term>,
    pub kept: KeptInvariant,
    pub values: Vec<Term>,
    pub facts: Vec<(u32, Term, Term)>,
}
pub fn context(
    env: &mut CheckedLogicEnv,
    outer_domains: &[Term],
    kept: KeptInvariant,
) -> Result<Context> {
    let count = kept.domains.len();
    let values = (0..count)
        .map(|i| Term::Bound {
            index: (count - 1 - i) as u32,
        })
        .collect::<Vec<_>>();
    let assumption = applied(kept.shifted(count)?.predicate, values);
    let domains = outer_domains
        .iter()
        .cloned()
        .chain(kept.domains.iter().cloned())
        .chain([assumption])
        .collect::<Vec<_>>();
    let values = (0..count)
        .map(|i| Term::Bound {
            index: (count - i) as u32,
        })
        .collect::<Vec<_>>();
    let facts =
        kept.shifted(count + 1)?
            .project(env, &domains, &values, Term::Bound { index: 0 })?;
    Ok(Context {
        outer_domains: outer_domains.to_vec(),
        domains,
        kept,
        values,
        facts,
    })
}
#[derive(Clone)]
pub struct Edge {
    pub domains: Vec<Term>,
    /// Images of the original outer source telescope only.
    pub outer_arguments: Vec<Term>,
    pub values: Vec<Term>,
    pub proofs: Vec<Term>,
    /// The actual ordinary suffix obligation at this break.
    pub goal: Term,
}
pub fn discharge(
    env: &mut CheckedLogicEnv,
    exit: &Context,
    goal: Term,
    proof: Term,
    edges: &[Edge],
) -> Result<Vec<join::Instance>> {
    let mut incoming = vec![];
    for edge in edges {
        if edge.outer_arguments.len() != exit.outer_domains.len() {
            return Err("proof loop exit: outer substitution has the wrong arity".into());
        }
        let templates = exit
            .kept
            .templates
            .iter()
            .map(|t| {
                Ok(KeptTemplate {
                    id: t.id,
                    family: join::substitute(&edge.outer_arguments, &t.family)?,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let ty = join::substitute(&edge.outer_arguments, &exit.kept.r#type)?;
        let kept = KeptInvariant::new(env, &edge.domains, ty, templates)?;
        let evidence = kept.establish(env, &edge.domains, &edge.values, &edge.proofs)?;
        incoming.push(join::Predecessor {
            domains: edge.domains.clone(),
            arguments: edge
                .outer_arguments
                .iter()
                .cloned()
                .chain(edge.values.iter().cloned())
                .chain([evidence])
                .collect(),
            goal: edge.goal.clone(),
        });
    }
    join::instantiate(
        env,
        &join::SourceLemma {
            domains: exit.domains.clone(),
            goal,
            proof,
        },
        &incoming,
    )
}
