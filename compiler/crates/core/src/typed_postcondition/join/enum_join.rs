//! Fresh current captures at enum joins. Edge checking admits actual values;
//! only constructor evidence can produce an implicit reconstruction equation.
use super::*;

fn equality_parts(term: &Term) -> Option<(&Term, &Term, &Term)> {
    let Term::App { r#fn, arg: right } = term else {
        return None;
    };
    let Term::App { r#fn, arg: left } = &**r#fn else {
        return None;
    };
    let Term::App { r#fn, arg: model } = &**r#fn else {
        return None;
    };
    (**r#fn == cu("Eq", 1)).then_some((model, left, right))
}
fn constructor_fact(fact: &control::Fact) -> bool {
    matches!(
        fact.origin,
        control::FactOrigin::Runtime {
            origin: Origin::EnumGuard(_),
            ..
        }
    )
}
fn reverse_equality(model: &Term, left: &Term, right: &Term, proof: &Term) -> Result<Term> {
    let motive = lam(
        model.clone(),
        lam(
            equal(shifted(model, 1)?, shifted(left, 1)?, b(0)),
            equal(shifted(model, 2)?, b(1), shifted(left, 2)?),
        ),
    );
    Ok(apply(
        Term::Constant {
            name: "Eq.rec".into(),
            levels: vec![0, 1],
        },
        [
            model.clone(),
            left.clone(),
            motive,
            apply(cu("Eq.refl", 1), [model.clone(), left.clone()]),
            right.clone(),
            proof.clone(),
        ],
    ))
}
pub(super) fn merge(
    env: &mut CheckedLogicEnv,
    points: &[SourcePoint],
    shared: usize,
) -> Result<JoinedPoint> {
    let first = points
        .first()
        .ok_or("proof enum join: missing predecessor")?;
    let mut path = None;
    let mut tags = std::collections::BTreeSet::new();
    for point in points {
        let suffix = &point.state.binders[shared..];
        let payloads = suffix
            .iter()
            .take_while(|b| matches!(b.origin, Origin::EnumPayload { .. }))
            .count();
        let guard = suffix
            .get(payloads)
            .ok_or("proof enum join: missing constructor premise")?;
        let Origin::EnumGuard(tag) = &guard.origin else {
            return Err("proof enum join: divergence is not an enum arm".into());
        };
        if !tags.insert(tag) || path.is_some_and(|p| p != &guard.path) {
            return Err("proof enum join: repeated variant or different match".into());
        }
        path = Some(&guard.path);
        if suffix[..payloads].iter().any(|b| !matches!(&b.origin, Origin::EnumPayload {variant,..} if variant == tag && b.path == guard.path)) {
            return Err("proof enum join: payload origins differ from the guard".into());
        }
    }
    let mut changed = Vec::new();
    for name in &first.state.local_order {
        let locals = points
            .iter()
            .filter_map(|p| p.state.locals.get(name))
            .collect::<Vec<_>>();
        if locals.len() != points.len() {
            continue;
        }
        if locals.iter().any(|l| l.ty != locals[0].ty) {
            return Err("proof enum join: place types disagree".into());
        }
        if locals.iter().any(|l| !l.readable || l.value.is_none()) {
            continue;
        }
        let values = points
            .iter()
            .zip(&locals)
            .map(|(p, l)| lower(l.value.as_ref().unwrap(), p.state.binders.len() - shared).ok())
            .collect::<Vec<_>>();
        if values[0].is_none() || values.iter().any(|v| *v != values[0]) {
            changed.push((name.clone(), locals[0].ty.clone()));
        }
    }
    let mut skeleton = points.to_vec();
    for point in &mut skeleton {
        for (name, _) in &changed {
            let local = point.state.locals.get_mut(name).unwrap();
            local.value = None;
            local.readable = false;
        }
    }
    let mut joined = merge_common(env, &skeleton)?;
    for (name, ty) in changed {
        let values = points
            .iter()
            .map(|p| p.state.locals[&name].value.clone().unwrap())
            .collect::<Vec<_>>();
        let original = runtime_model(env, &first.state, &ty, Some(&values[0]))?;
        let model = shifted(
            &lower(&original, first.state.binders.len() - shared)?,
            joined.point.state.binders.len() - shared,
        )?;
        joined.extend(
            env,
            Binder {
                path: vec![],
                origin: Origin::JoinValue {
                    site: first.id,
                    name: name.clone(),
                },
                domain: model.clone(),
            },
            values,
        )?;
        let local = joined.point.state.locals.get_mut(&name).unwrap();
        local.value = Some(b(0));
        local.readable = true;
        let mut anchors = Vec::new();
        for fact in first.source.facts.iter().filter(|f| constructor_fact(f)) {
            let Some((_, a, z)) = equality_parts(&fact.ty) else {
                continue;
            };
            for candidate in [a, z] {
                if let Ok(anchor) = lower(candidate, first.state.binders.len() - shared)
                    && !anchors.contains(&anchor)
                {
                    anchors.push(anchor);
                }
            }
        }
        for anchor in anchors {
            let equation = equal(
                shifted(&model, 1)?,
                b(0),
                shifted(&anchor, joined.point.state.binders.len() - shared)?,
            );
            let mut witnesses = Vec::new();
            for (point, edge) in points.iter().zip(&joined.edges) {
                let target = substitute(&edge.arguments, &equation)?;
                let mut found = None;
                for fact in point.source.facts.iter().filter(|f| constructor_fact(f)) {
                    let Some((m, a, z)) = equality_parts(&fact.ty) else {
                        continue;
                    };
                    for proof in [fact.proof.clone(), reverse_equality(m, a, z, &fact.proof)?] {
                        if check_at(env, &edge.domains, proof.clone(), target.clone()).is_ok() {
                            found = Some(proof);
                        }
                    }
                }
                if let Some(witness) = found {
                    witnesses.push(witness);
                }
            }
            if witnesses.len() != points.len() {
                continue;
            }
            joined.extend(
                env,
                Binder {
                    path: vec![],
                    origin: Origin::JoinFact {
                        site: first.id,
                        ordinal: joined.point.state.binders.len() - shared,
                    },
                    domain: equation.clone(),
                },
                witnesses,
            )?;
            joined.point.source.facts.push(control::Fact {
                origin: control::FactOrigin::JoinValue(first.id, name.clone()),
                owner: *joined.point.source.scopes.last().unwrap_or(&0),
                ty: shifted(&equation, 1)?,
                proof: b(0),
            });
            break;
        }
    }
    Ok(joined)
}
