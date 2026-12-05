use super::*;
use crate::typed_postcondition::control::{Boundary, Phase, PointState, SourceContext};
use crate::typed_postcondition::plan::Capture;
fn eq(a: Term, b: Term) -> Term {
    applied(
        Term::Constant {
            name: "Eq".into(),
            levels: vec![1],
        },
        [c("Nat"), a, b],
    )
}
fn num(n: u64) -> Term {
    Term::Nat {
        value: n.to_string(),
    }
}
fn binder(domain: Term) -> Binder {
    Binder {
        path: vec![],
        origin: Origin::JoinValue {
            site: 1,
            name: "private".into(),
        },
        domain,
    }
}
#[test]
fn shared_heads_check_every_capture_and_actual_premise() {
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    let local = |n| Capture {
        ty: Ty::Int(32),
        value: Some(num(n)),
        readable: true,
        exclusive_parent: None,
        unavailable_at: None,
    };
    let outer = SourcePoint {
        id: 1,
        boundary: Boundary {
            path: vec![],
            phase: Phase::Before,
        },
        state: PointState {
            binders: vec![],
            domains: vec![],
            locals: BTreeMap::from([("x".into(), local(7)), ("readonly".into(), local(5))]),
            local_order: vec!["x".into(), "readonly".into()],
            models: BTreeMap::new(),
            evidence: vec![],
            entry_inputs: vec![],
        },
        source: SourceContext {
            scopes: vec![0, 1],
            facts: vec![Fact {
                origin: FactOrigin::Named(8),
                owner: 1,
                ty: eq(num(7), num(7)),
                proof: applied(
                    Term::Constant {
                        name: "Eq.refl".into(),
                        levels: vec![1],
                    },
                    [c("Nat"), num(7)],
                ),
            }],
            ..Default::default()
        },
    };
    let kept = KeptInvariant::new(
        &mut env,
        &[],
        pi(c("Nat"), Term::Sort { level: 0 }),
        vec![KeptTemplate {
            id: 8,
            family: closed(&[c("Nat")], eq(Term::Bound { index: 0 }, num(7)), true),
        }],
    )
    .unwrap();
    let actuals = [vec![c("Nat")], vec![c("Bool"), c("Nat")]]
        .into_iter()
        .map(|ds| {
            let mut p = outer.clone();
            p.state.binders = ds.iter().cloned().map(binder).collect();
            p.state.domains = ds;
            p
        })
        .collect::<Vec<_>>();
    let entry = FlowState {
        joined: JoinedPoint {
            point: outer,
            edges: actuals
                .iter()
                .map(|p| Edge {
                    domains: p.state.domains.clone(),
                    arguments: vec![],
                })
                .collect(),
        },
        predecessors: actuals.clone(),
    };
    let heads = actuals
        .into_iter()
        .map(|mut p| {
            p.id = 2;
            p.boundary.path = vec![0];
            p.state.binders.extend([
                binder(c("Nat")),
                binder(app(kept.predicate.clone(), Term::Bound { index: 0 })),
            ]);
            p.state.domains = p.state.binders.iter().map(|b| b.domain.clone()).collect();
            p.state.locals.get_mut("x").unwrap().value = Some(Term::Bound { index: 1 });
            p
        })
        .collect::<Vec<_>>();
    let flow = derive(&mut env, &entry, heads.clone(), &["x".into()], &kept).unwrap();
    assert_eq!(flow.joined.point.state.domains.len(), 2);
    assert!(
        flow.joined
            .edges
            .iter()
            .all(|e| e.arguments == vec![Term::Bound { index: 1 }, Term::Bound { index: 0 }])
    );
    let fact = &flow.joined.point.source.facts[0];
    assert_eq!(fact.ty, eq(Term::Bound { index: 1 }, num(7)));
    check_at(
        &mut env,
        &flow.joined.point.state.domains,
        fact.proof.clone(),
        eq(Term::Bound { index: 1 }, num(7)),
    )
    .unwrap();
    for mutation in 0..5 {
        let mut bad = heads.clone();
        let mut entry = entry.clone();
        match mutation {
            0 => bad[1].state.locals.get_mut("x").unwrap().value = Some(num(7)),
            1 => {
                bad[1].state.locals.get_mut("readonly").unwrap().value =
                    Some(Term::Bound { index: 1 })
            }
            2 => {
                bad[1].state.binders.last_mut().unwrap().domain = c("True");
                *bad[1].state.domains.last_mut().unwrap() = c("True");
            }
            3 => {
                bad.pop();
            }
            _ => entry.joined.point.source.facts.clear(),
        }
        assert!(
            derive(&mut env, &entry, bad, &["x".into()], &kept).is_err(),
            "mutation {mutation}"
        );
    }
}
