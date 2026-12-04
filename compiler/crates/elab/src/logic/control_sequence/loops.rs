//! Assemble ordinary loop certificates after source-visible proof checking.
//! Invariant substitutions affect every dependent domain. Filled source proof
//! holes already use the specialized context and are never substituted twice.
use super::*;
use proverb_core::typed_postcondition::loops as kernel;
mod controller;
pub(super) use controller::Controller;

pub(super) struct Solved {
    pub predicate: Term,
    pub entry: Term,
}

pub(super) fn finish(
    recipe: Recipe,
    holes: &[Option<(Term, Term)>],
    loops: &BTreeMap<usize, Solved>,
    env: &mut CheckedLogicEnv,
    domains: &[Term],
    images: &[Term],
) -> std::result::Result<Term, String> {
    Ok(match recipe {
        Recipe::Value(value) => join::substitute(images, &value)?,
        Recipe::Hole(id) => holes
            .get(id)
            .and_then(Option::as_ref)
            .ok_or("source loop: unfilled terminal proof")?
            .1
            .clone(),
        Recipe::SharedCheck(id, body) => {
            let (ty, proof) = holes
                .get(id)
                .and_then(Option::as_ref)
                .ok_or("source loop: unchecked erased statement")?;
            sequence::checked_let(
                ty.clone(),
                proof.clone(),
                finish(*body, holes, loops, env, domains, images)?,
            )
        }
        Recipe::Check(ty, value, body) => sequence::checked_let(
            join::substitute(images, &ty)?,
            join::substitute(images, &value)?,
            finish(*body, holes, loops, env, domains, images)?,
        ),
        Recipe::Intro(domain, body) => {
            let domain = join::substitute(images, &domain)?;
            let mut extended = domains.to_vec();
            extended.push(domain.clone());
            let mut images = images
                .iter()
                .map(|t| traits::shifted(t, 1, 0))
                .collect::<Vec<_>>();
            images.push(Term::Bound { index: 0 });
            lam(
                domain,
                finish(*body, holes, loops, env, &extended, &images)?,
            )
        }
        Recipe::Pair(a, b, left, right) => apps(
            c("And.intro"),
            [
                join::substitute(images, &a)?,
                join::substitute(images, &b)?,
                finish(*left, holes, loops, env, domains, images)?,
                finish(*right, holes, loops, env, domains, images)?,
            ],
        ),
        Recipe::Loop {
            hole,
            goal,
            head_domains,
            body,
        } => {
            let solved = loops
                .get(&hole)
                .ok_or("source loop: missing checked invariant selection")?;
            let goal = join::substitute(images, &goal)?;
            let mut images = images.to_vec();
            images.push(solved.predicate.clone());
            let mut inner = domains.to_vec();
            let mut headers = vec![];
            for domain in head_domains {
                let domain = join::substitute(&images, &domain)?;
                inner.push(domain.clone());
                headers.push(domain);
                images = images.iter().map(|t| traits::shifted(t, 1, 0)).collect();
                images.push(Term::Bound { index: 0 });
            }
            let proof = finish(*body, holes, loops, env, &inner, &images)?;
            let proof = headers
                .into_iter()
                .rev()
                .fold(proof, |body, domain| lam(domain, body));
            kernel::discharge(
                env,
                domains,
                &goal,
                &solved.predicate,
                solved.entry.clone(),
                proof,
            )?
        }
    })
}
