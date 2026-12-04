//! Recover immutable historical values as checked, erased join arguments.
//! Their source places may have been overwritten. Extending this telescope
//! shifts current locals; it never assigns these old values to a runtime place.
use super::*;

fn capture_type(edge: &Edge, value: &Term) -> Result<Term> {
    match value {
        Term::Bound { index } => {
            let position = edge
                .domains
                .len()
                .checked_sub(*index as usize + 1)
                .ok_or("proof join: historical capture is out of scope")?;
            shifted(&edge.domains[position], *index as usize + 1)
        }
        Term::Nat { .. } => Ok(c("Nat")),
        Term::Constant { name, levels }
            if levels.is_empty() && matches!(name.as_str(), "Bool.true" | "Bool.false") =>
        {
            Ok(c("Bool"))
        }
        Term::Constant { name, levels } if name == "PUnit.unit" && levels == &[1] => {
            Ok(cu("PUnit", 1))
        }
        _ => Err("proof join: historical capture is not a context value".into()),
    }
}

fn missing_capture(edges: &[Edge], terms: &[Term], depth: usize) -> Result<(Vec<Term>, Vec<Term>)> {
    let first = terms
        .first()
        .ok_or("proof join: missing historical capture")?;
    let edge = edges
        .first()
        .ok_or("proof join: missing historical predecessor")?;
    if edges.len() != terms.len()
        || edges
            .iter()
            .any(|e| e.arguments.len() != edge.arguments.len())
    {
        return Err("proof join: historical capture predecessor arity differs".into());
    }
    for index in 0..edge.arguments.len() {
        let images = edges
            .iter()
            .map(|e| shifted(&e.arguments[index], depth))
            .collect::<Result<Vec<_>>>()?;
        if images == terms {
            return Err("proof join: historical capture already has an image".into());
        }
    }
    if let Ok(values) = terms
        .iter()
        .map(|t| lower(t, depth))
        .collect::<Result<Vec<_>>>()
    {
        // Constants or already shared expressions must retain their known
        // meaning, not become unconstrained source arguments.
        if abstract_images(edges, &values).is_err()
            && let Ok(domains) = edges
                .iter()
                .zip(&values)
                .map(|(edge, t)| capture_type(edge, t))
                .collect::<Result<Vec<_>>>()
        {
            return Ok((values, domains));
        }
    }
    let parts = match first {
        Term::App { .. } => terms
            .iter()
            .map(|t| match t {
                Term::App { r#fn, arg } => {
                    Ok(vec![((**r#fn).clone(), depth), ((**arg).clone(), depth)])
                }
                _ => Err("proof join: named proposition shapes differ".to_string()),
            })
            .collect::<Result<Vec<_>>>()?,
        Term::Lam { .. } | Term::Pi { .. } => {
            let lambda = matches!(first, Term::Lam { .. });
            terms
                .iter()
                .map(|t| match (t, lambda) {
                    (Term::Lam { domain, body }, true) | (Term::Pi { domain, body }, false) => {
                        Ok(vec![
                            ((**domain).clone(), depth),
                            ((**body).clone(), depth + 1),
                        ])
                    }
                    _ => Err("proof join: named proposition binder shapes differ".to_string()),
                })
                .collect::<Result<Vec<_>>>()?
        }
        Term::LetE { .. } => terms
            .iter()
            .map(|t| match t {
                Term::LetE {
                    r#type,
                    value,
                    body,
                } => Ok(vec![
                    ((**r#type).clone(), depth),
                    ((**value).clone(), depth),
                    ((**body).clone(), depth + 1),
                ]),
                _ => Err("proof join: named proposition let shapes differ".to_string()),
            })
            .collect::<Result<Vec<_>>>()?,
        _ => {
            return Err(
                "proof join: named proposition has no recoverable historical capture".into(),
            );
        }
    };
    for index in 0..parts[0].len() {
        let terms = parts.iter().map(|p| p[index].0.clone()).collect::<Vec<_>>();
        if let Ok(found) = missing_capture(edges, &terms, parts[0][index].1) {
            return Ok(found);
        }
    }
    Err("proof join: named proposition has no recoverable historical capture".into())
}

/// Recover dependencies before the value itself, then retry the original
/// proposition. Repeated occurrences reuse the checked edge image. Only named
/// facts request this operation: anonymous branch facts do not gain visibility.
pub(super) fn recover_images(
    env: &mut CheckedLogicEnv,
    joined: &mut JoinedPoint,
    terms: &[Term],
) -> Result<Term> {
    recover(env, joined, terms, &mut vec![])
}
fn recover(
    env: &mut CheckedLogicEnv,
    joined: &mut JoinedPoint,
    terms: &[Term],
    pending: &mut Vec<Vec<Term>>,
) -> Result<Term> {
    loop {
        if let Ok(term) = abstract_images(&joined.edges, terms) {
            return Ok(term);
        }
        if pending.iter().any(|p| p == terms) {
            return Err("proof join: cyclic historical model dependency".into());
        }
        let (values, domains) = missing_capture(&joined.edges, terms, 0)?;
        pending.push(terms.to_vec());
        let domain = recover(env, joined, &domains, pending);
        pending.pop();
        let domain = domain?;
        let binder = Binder {
            path: vec![],
            origin: Origin::JoinFact {
                site: joined.point.id,
                ordinal: joined.point.state.domains.len(),
            },
            domain,
        };
        joined.extend(env, binder, values)?;
    }
}
