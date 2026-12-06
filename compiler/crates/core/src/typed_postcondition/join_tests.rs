use super::c;
use super::join::*;
fn lam(
    domain: crate::proof_kernel::Term,
    body: crate::proof_kernel::Term,
) -> crate::proof_kernel::Term {
    crate::proof_kernel::Term::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
use crate::proof_kernel::{CheckedLogicEnv, Term};
use crate::typed_postcondition::control::{self, Boundary, Event, EventKind, Origin, Phase};
use crate::{FnDecl, Mode, Operand, Param, Place, Program, RVal, Stmt, Ty, TypedPostcondition};

#[test]
fn a_local_premise_is_checked_as_a_conditional_proof() {
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    let n = Term::Bound { index: 0 };
    let domains = [c("Nat")];
    let premise = named_equal(c("Nat"), n.clone(), n.clone());
    let h = Term::Bound { index: 0 };
    let mut prepare = |domains: &[Term], written, expected, goal, body| {
        control::conditional_proof(&mut env, domains, written, expected, goal, body)
    };
    for (written, expected) in [
        (Some(&premise), None),
        (None, Some(&premise)),
        (Some(&premise), Some(&premise)),
    ] {
        let proof = prepare(&domains, written, expected, &premise, h.clone()).unwrap();
        assert_eq!(proof, lam(premise.clone(), h.clone()));
    }
    let false_type = c("False");
    let nat = c("Nat");
    assert!(prepare(&domains, None, None, &premise, h.clone()).is_err());
    assert!(prepare(&domains, Some(&nat), None, &premise, h.clone()).is_err());
    assert!(
        prepare(
            &domains,
            Some(&premise),
            Some(&false_type),
            &premise,
            h.clone()
        )
        .is_err()
    );
    assert!(prepare(&domains, Some(&premise), None, &false_type, h.clone()).is_err());
    assert!(prepare(&[], Some(&premise), None, &premise, h.clone()).is_err());
    let alias = Term::App {
        r#fn: Box::new(lam(Term::Sort { level: 0 }, h.clone())),
        arg: Box::new(premise.clone()),
    };
    assert!(prepare(&domains, Some(&premise), Some(&alias), &premise, h.clone()).is_ok());
    assert!(
        prepare(
            &domains,
            Some(&premise),
            None,
            &nat,
            Term::Nat { value: "42".into() }
        )
        .is_err()
    );
    let conditional = prepare(&[], Some(&false_type), None, &false_type, h).unwrap();
    assert!(env.check(conditional, false_type).is_err());
}

#[test]
fn later_branches_compose_every_predecessor_without_losing_old_captures() {
    let copy = |name: &str| Operand::Copy(Place::Loc(name.into()));
    let assign = |value| Stmt::Assign(Place::Loc("answer".into()), RVal::Use(Operand::Nat(value)));
    let post = TypedPostcondition {
        entry_range_parameters: vec![],
        entry_range_fields: vec![],
        entry_range_variants: vec![],
        entry_snapshot_groups: vec![],
        body_only: false,
        call_result_snapshot_types: vec![],
        known_snapshot_groups: vec![],
        call_result_snapshots: vec![],
        call_result_snapshot_fields: vec![],
        call_result_snapshot_variants: vec![],
        call_final_snapshots: vec![],
        call_result_range_fields: vec![],
        call_result_range_variants: vec![],
        call_final_range_fields: vec![],
        call_final_range_variants: vec![],
        requirement: None,
        models: vec![],
        snapshots: vec![],
        evidence: vec![],
        proof_arguments: None,
        condition: lam(c("Bool"), lam(c("Bool"), lam(c("Nat"), c("True")))),
        proof: c("True.intro"),
    };
    let function = FnDecl {
        trusted: None,
        intrinsic: None,
        resource_step: false,
        name: "branchAgain".into(),
        linkage: Default::default(),
        params: ["choice", "other"]
            .into_iter()
            .map(|name| Param {
                name: name.into(),
                mode: Mode::Val,
                ty: Ty::Bool,
            })
            .collect(),
        lparams: vec![],
        lresults: vec![],
        needs: vec![],
        needs_p: vec![],
        ret: Ty::Int(32),
        ret_mode: Mode::Val,
        gives: vec![],
        gives_p: vec![],
        typed_postcondition: Some(post.clone()),
        body: Some(Stmt::Block(vec![
            Stmt::Var("answer".into(), Ty::Int(32)),
            Stmt::Ite(copy("choice"), Box::new(assign(7)), Box::new(assign(9))),
            Stmt::Skip,
            Stmt::Ite(
                copy("other"),
                Box::new(Stmt::Block(vec![Stmt::Skip, assign(13)])),
                Box::new(Stmt::Block(vec![Stmt::Skip, assign(17)])),
            ),
            Stmt::Ret(copy("answer"), vec![]),
        ])),
    };
    let program: Program =
        serde_json::from_str(r#"{"structs":[],"enums":[],"perms":[],"fns":[]}"#).unwrap();
    let events = [
        ([2].as_slice(), 200),
        (&[3, 0, 0], 201),
        (&[3, 1, 0], 202),
        (&[4], 203),
    ]
    .into_iter()
    .map(|(path, id)| Event {
        boundary: Boundary {
            path: path.to_vec(),
            phase: Phase::Before,
        },
        kind: EventKind::Site(id),
    })
    .collect::<Vec<_>>();
    let boundaries = events
        .iter()
        .map(|e| e.boundary.clone())
        .collect::<Vec<_>>();
    let raw = control::derive(&program, &function, &post, &[], &[], &boundaries).unwrap();
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    let raw = control::with_events_mode(&mut env, raw, &events, true).unwrap();
    let at = |id| {
        raw.points
            .iter()
            .filter(|p| p.id == id)
            .cloned()
            .collect::<Vec<_>>()
    };
    let mut named_points = at(200);
    for point in &mut named_points {
        let value = point.state.locals["answer"].value.clone().unwrap();
        let ty = named_equal(c("Nat"), value.clone(), value.clone());
        let proof = named_refl(value);
        point
            .source
            .event(
                &mut env,
                &point.state,
                &EventKind::BoundProof { id: 910, ty, proof },
            )
            .unwrap();
    }
    let named = merge_named(&mut env, &named_points).unwrap();
    let value = named.point.state.locals["answer"].value.clone().unwrap();
    let fact = named
        .point
        .source
        .facts
        .iter()
        .find(|f| f.origin == control::FactOrigin::Named(910))
        .unwrap();
    assert_eq!(fact.ty, named_equal(c("Nat"), value.clone(), value));
    let mut invalid = named_points.clone();
    invalid[1]
        .source
        .facts
        .iter_mut()
        .find(|f| f.origin == control::FactOrigin::Named(910))
        .unwrap()
        .proof = c("True.intro");
    assert!(merge_named(&mut env, &invalid).is_err());
    let mut missing = named_points;
    missing[1].source.facts.clear();
    assert!(
        !merge_named(&mut env, &missing)
            .unwrap()
            .point
            .source
            .facts
            .iter()
            .any(|f| f.origin == control::FactOrigin::Named(910))
    );
    let mut updated = named.point;
    updated
        .source
        .event(
            &mut env,
            &updated.state,
            &EventKind::Enter {
                parent: 0,
                scope: 1,
            },
        )
        .unwrap();
    let eleven = Term::Nat { value: "11".into() };
    let ty = named_equal(c("Nat"), eleven.clone(), eleven.clone());
    let proof = named_refl(eleven.clone());
    replace_named(&mut env, &mut updated, 910, ty.clone(), proof.clone()).unwrap();
    updated
        .source
        .event(&mut env, &updated.state, &EventKind::Leave(1))
        .unwrap();
    assert!(
        updated
            .source
            .facts
            .iter()
            .any(|f| f.origin == control::FactOrigin::Named(910) && f.ty == ty && f.owner == 0)
    );
    let false_goal = named_equal(c("Nat"), eleven, Term::Nat { value: "12".into() });
    assert!(replace_named(&mut env, &mut updated, 910, false_goal, proof).is_err());
    let joined = merge_conditional(&mut env, &at(200)).unwrap();
    let old = joined.point.state.binders.clone();
    let mut initial = FlowState {
        joined,
        predecessors: at(200),
    };
    let fact = initial.joined.point.source.facts[0].clone();
    initial
        .event(
            &mut env,
            &EventKind::BoundProof {
                id: 800,
                ty: fact.ty,
                proof: fact.proof,
            },
        )
        .unwrap();
    for (site, tag) in [(201, true), (202, false)] {
        let mut flow = initial.clone();
        let literal = c(if tag { "Bool.true" } else { "Bool.false" });
        flow.joined
            .extend(
                &mut env,
                control::Binder {
                    path: vec![],
                    origin: Origin::JoinValue {
                        site: 200,
                        name: "captured".into(),
                    },
                    domain: c("Bool"),
                },
                vec![literal.clone(); flow.predecessors.len()],
            )
            .unwrap();
        let arm = flow.enter_branch(&mut env, at(site)).unwrap();
        let guard = &arm.joined.point.state.binders.last().unwrap().domain;
        assert!(matches!(guard, Term::App { arg, .. } if **arg == literal));
    }
    let yes = initial.clone().enter_branch(&mut env, at(201)).unwrap();
    let no = initial.clone().enter_branch(&mut env, at(202)).unwrap();
    let ending = |tag| {
        at(203)
            .into_iter()
            .filter(|p| {
                p.state
                    .binders
                    .iter()
                    .any(|b| b.path == vec![3] && b.origin == Origin::BranchGuard(tag))
            })
            .collect::<Vec<_>>()
    };
    let yes = yes.advance_straight(&mut env, ending(true)).unwrap();
    let no = no.advance_straight(&mut env, ending(false)).unwrap();
    let arms = vec![yes, no];
    let merged = join_continuations(&mut env, &arms, at(203)).unwrap();
    assert!(merged.joined.point.state.binders.starts_with(&old));
    assert_eq!(merged.joined.edges.len(), 4);
    assert!(
        merged
            .joined
            .point
            .source
            .facts
            .iter()
            .any(|f| f.origin == control::FactOrigin::Named(800))
    );
    for fact in &merged.joined.point.source.facts {
        let source = SourceLemma {
            domains: merged.joined.point.state.domains.clone(),
            goal: fact.ty.clone(),
            proof: fact.proof.clone(),
        };
        let edges = merged
            .joined
            .edges
            .iter()
            .map(|e| Predecessor {
                domains: e.domains.clone(),
                arguments: e.arguments.clone(),
                goal: substitute(&e.arguments, &fact.ty).unwrap(),
            })
            .collect::<Vec<_>>();
        instantiate(&mut env, &source, &edges).unwrap();
    }
    assert!(join_continuations(&mut env, &arms, at(203)[1..].to_vec()).is_err());
    let mut duplicated = at(203);
    duplicated[1] = duplicated[0].clone();
    assert!(join_continuations(&mut env, &arms, duplicated).is_err());
    let mut forged = arms.clone();
    forged[0].joined.edges[0].domains.push(c("True"));
    assert!(join_continuations(&mut env, &forged, at(203)).is_err());
    let mut wrong = at(201);
    for point in &mut wrong {
        point.state.binders.last_mut().unwrap().origin = Origin::CallGuarantee;
    }
    assert!(initial.enter_branch(&mut env, wrong).is_err());
}

#[test]
fn composed_edges_cannot_add_assumptions_to_an_empty_raw_context() {
    let point = control::SourcePoint {
        id: 1,
        boundary: Boundary {
            path: vec![],
            phase: Phase::Before,
        },
        state: control::PointState {
            binders: vec![],
            domains: vec![],
            locals: Default::default(),
            local_order: vec![],
            models: Default::default(),
            evidence: vec![],
            entry_inputs: vec![],
        },
        source: Default::default(),
    };
    let mut arm = FlowState {
        joined: JoinedPoint {
            point: point.clone(),
            edges: vec![Edge {
                domains: vec![],
                arguments: vec![],
            }],
        },
        predecessors: vec![point.clone()],
    };
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    join_continuations(&mut env, &[arm.clone()], vec![point.clone()]).unwrap();
    arm.joined.edges[0].domains.push(c("False"));
    assert!(join_continuations(&mut env, &[arm], vec![point]).is_err());
}

fn named_equal(model: Term, left: Term, right: Term) -> Term {
    [model, left, right].into_iter().fold(
        Term::Constant {
            name: "Eq".into(),
            levels: vec![1],
        },
        super::app,
    )
}
fn named_refl(value: Term) -> Term {
    [c("Nat"), value].into_iter().fold(
        Term::Constant {
            name: "Eq.refl".into(),
            levels: vec![1],
        },
        super::app,
    )
}

#[test]
fn historical_named_captures_preserve_models_and_never_retarget_current_places() {
    use super::pi;
    let b = |index| Term::Bound { index };
    let nat = |value: u32| Term::Nat {
        value: value.to_string(),
    };
    use control::{Binder, Fact, FactOrigin, PointState, SourceContext, SourcePoint};
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    let make = |path: Vec<usize>| {
        let binders = vec![
            Binder {
                path: path.clone(),
                origin: Origin::CallResult("old".into()),
                domain: c("Nat"),
            },
            Binder {
                path,
                origin: Origin::CallGuarantee,
                domain: named_equal(c("Nat"), b(0), nat(7)),
            },
        ];
        SourcePoint {
            id: 20,
            boundary: Boundary {
                path: vec![],
                phase: Phase::After,
            },
            state: PointState {
                domains: binders.iter().map(|b| b.domain.clone()).collect(),
                binders,
                locals: [(
                    "x".into(),
                    super::plan::Capture {
                        ty: Ty::Int(32),
                        value: Some(nat(0)),
                        readable: true,
                        exclusive_parent: None,
                        unavailable_at: None,
                    },
                )]
                .into_iter()
                .collect(),
                local_order: vec!["x".into()],
                models: Default::default(),
                evidence: vec![],
                entry_inputs: vec![],
            },
            source: SourceContext {
                scopes: vec![0, 1],
                facts: vec![Fact {
                    origin: FactOrigin::Named(8),
                    owner: 1,
                    ty: named_equal(c("Nat"), b(1), nat(7)),
                    proof: b(0),
                }],
                rewrites: vec![],
            },
        }
    };
    let points = vec![make(vec![0]), make(vec![1])];
    let joined = merge_named(&mut env, &points).unwrap();
    let fact = &joined.point.source.facts[0];
    assert_eq!(fact.ty, named_equal(c("Nat"), b(1), nat(7)));
    assert_eq!(joined.point.state.locals["x"].value, Some(nat(0)));
    let source = SourceLemma {
        domains: joined.point.state.domains.clone(),
        goal: fact.ty.clone(),
        proof: fact.proof.clone(),
    };
    let edges = joined
        .edges
        .iter()
        .map(|e| Predecessor {
            domains: e.domains.clone(),
            arguments: e.arguments.clone(),
            goal: substitute(&e.arguments, &fact.ty).unwrap(),
        })
        .collect::<Vec<_>>();
    instantiate(&mut env, &source, &edges).unwrap();
    assert!(
        instantiate(
            &mut env,
            &SourceLemma {
                goal: named_equal(c("Nat"), nat(0), nat(7)),
                ..source
            },
            &edges
        )
        .is_err()
    );
    let mut literal = points[1].clone();
    literal.state.binders.clear();
    literal.state.domains.clear();
    literal.source.facts[0].ty = named_equal(c("Nat"), nat(7), nat(7));
    literal.source.facts[0].proof = named_refl(nat(7));
    let mixed = merge_named(&mut env, &[points[0].clone(), literal]).unwrap();
    assert_eq!(
        mixed.point.source.facts[0].ty,
        named_equal(c("Nat"), b(1), nat(7))
    );
    let plus = |n: Term| super::app(super::app(c("Nat.add"), n), nat(1));
    let mut compound = points[0].clone();
    compound.state.binders[1].domain = named_equal(c("Nat"), plus(b(0)), nat(7));
    compound.state.domains[1] = compound.state.binders[1].domain.clone();
    compound.source.facts[0].ty = named_equal(c("Nat"), plus(b(1)), nat(7));
    let mut literal = points[1].clone();
    literal.state.binders.clear();
    literal.state.domains.clear();
    literal.source.facts[0].ty = named_equal(c("Nat"), nat(7), nat(7));
    literal.source.facts[0].proof = named_refl(nat(7));
    let compounds = merge_named(&mut env, &[compound.clone(), literal.clone()]).unwrap();
    let retained = &compounds.point.source.facts[0];
    assert_eq!(retained.ty, named_equal(c("Nat"), b(1), nat(7)));
    assert_eq!(compounds.point.state.locals["x"].value, Some(nat(0)));
    let lemma = SourceLemma {
        domains: compounds.point.state.domains.clone(),
        goal: retained.ty.clone(),
        proof: retained.proof.clone(),
    };
    let edges = compounds
        .edges
        .iter()
        .map(|edge| Predecessor {
            domains: edge.domains.clone(),
            arguments: edge.arguments.clone(),
            goal: substitute(&edge.arguments, &retained.ty).unwrap(),
        })
        .collect::<Vec<_>>();
    instantiate(&mut env, &lemma, &edges).unwrap();
    assert!(
        instantiate(
            &mut env,
            &SourceLemma {
                goal: named_equal(c("Nat"), nat(0), nat(7)),
                ..lemma
            },
            &edges
        )
        .is_err()
    );
    compound.source.facts[0].proof = c("True.intro");
    assert!(merge_named(&mut env, &[compound, literal]).is_err());
    let not_bool = |value: Term| {
        [
            lam(c("Bool"), c("Bool")),
            c("Bool.true"),
            c("Bool.false"),
            value,
        ]
        .into_iter()
        .fold(
            Term::Constant {
                name: "Bool.rec".into(),
                levels: vec![1],
            },
            super::app,
        )
    };
    let mut boolean = points[0].clone();
    boolean.state.domains = vec![
        c("Bool"),
        named_equal(c("Bool"), not_bool(b(0)), c("Bool.false")),
    ];
    for (binder, domain) in boolean.state.binders.iter_mut().zip(&boolean.state.domains) {
        binder.domain = domain.clone();
    }
    boolean.source.facts[0].ty = named_equal(c("Bool"), not_bool(b(1)), c("Bool.false"));
    let mut literal = points[1].clone();
    literal.state.domains.clear();
    literal.state.binders.clear();
    literal.source.facts[0].ty = named_equal(c("Bool"), c("Bool.false"), c("Bool.false"));
    literal.source.facts[0].proof = [c("Bool"), c("Bool.false")].into_iter().fold(
        Term::Constant {
            name: "Eq.refl".into(),
            levels: vec![1],
        },
        super::app,
    );
    env.check_in_context(
        boolean.state.domains.iter(),
        &boolean.source.facts[0].ty,
        &Term::Sort { level: 0 },
    )
    .expect("Boolean type");
    env.check_in_context(
        boolean.state.domains.iter(),
        &boolean.source.facts[0].proof,
        &boolean.source.facts[0].ty,
    )
    .expect("Boolean proof");
    env.check_in_context(
        literal.state.domains.iter(),
        &literal.source.facts[0].proof,
        &literal.source.facts[0].ty,
    )
    .expect("literal proof");
    let booleans = merge_named(&mut env, &[boolean, literal]).unwrap();
    assert_eq!(
        booleans.point.source.facts[0].ty,
        named_equal(c("Bool"), b(1), c("Bool.false"))
    );
    let mut generic = points.clone();
    for point in &mut generic {
        point.state.domains = vec![Term::Sort { level: 1 }, b(0)];
        for (binder, domain) in point.state.binders.iter_mut().zip(&point.state.domains) {
            binder.domain = domain.clone();
        }
        point.source.facts[0].ty = named_equal(b(1), b(0), b(0));
        point.source.facts[0].proof = [b(1), b(0)].into_iter().fold(
            Term::Constant {
                name: "Eq.refl".into(),
                levels: vec![1],
            },
            super::app,
        );
    }
    let generic = merge_named(&mut env, &generic).unwrap();
    assert_eq!(
        generic.point.state.domains,
        vec![Term::Sort { level: 1 }, b(0), named_equal(b(1), b(0), b(0))]
    );
    let mut nested = points.clone();
    for point in &mut nested {
        point.source.facts[0].ty = pi(c("Nat"), named_equal(c("Nat"), b(2), b(2)));
        point.source.facts[0].proof = lam(c("Nat"), named_refl(b(2)));
    }
    let nested = merge_named(&mut env, &nested).unwrap();
    assert_eq!(
        nested.point.source.facts[0].ty,
        pi(c("Nat"), named_equal(c("Nat"), b(2), b(2)))
    );
    // A loop exit uses the original outer context and fresh current values,
    // rather than sharing iteration-local premises between break paths.
    let mut outer = make(vec![]);
    outer.id = 1;
    outer.state.binders.clear();
    outer.state.domains.clear();
    outer.state.locals.get_mut("x").unwrap().value = Some(nat(7));
    outer.source.facts[0].ty = named_equal(c("Nat"), nat(7), nat(7));
    outer.source.facts[0].proof = named_refl(nat(7));
    let readonly = super::plan::Capture {
        ty: Ty::Int(32),
        value: Some(nat(5)),
        readable: true,
        exclusive_parent: None,
        unavailable_at: None,
    };
    outer
        .state
        .locals
        .insert("readonly".into(), readonly.clone());
    outer.state.local_order.push("readonly".into());
    let mut exits = points.clone();
    for point in &mut exits {
        point
            .state
            .locals
            .insert("readonly".into(), readonly.clone());
        point.state.local_order.push("readonly".into());
        point.source.facts.push(Fact {
            origin: FactOrigin::Anonymous(70),
            owner: 1,
            ty: named_equal(c("Nat"), nat(0), nat(0)),
            proof: named_refl(nat(0)),
        });
    }
    let shared = super::loops::shared_exit::derive(
        &mut env,
        &outer,
        exits.clone(),
        vec![vec![], vec![]],
        &["x".into()],
        &[8],
        &[],
    )
    .unwrap();
    let joined = &shared.joined;
    assert_eq!(joined.point.state.domains.len(), 3);
    assert_eq!(joined.point.state.locals["x"].value, Some(b(2)));
    assert_eq!(joined.point.state.locals["readonly"].value, Some(nat(5)));
    assert_eq!(joined.point.source.facts.len(), 1);
    assert_eq!(
        joined.point.source.facts[0].ty,
        named_equal(c("Nat"), b(1), nat(7))
    );
    let source = SourceLemma {
        domains: joined.point.state.domains.clone(),
        goal: joined.point.source.facts[0].ty.clone(),
        proof: joined.point.source.facts[0].proof.clone(),
    };
    let edges = joined
        .edges
        .iter()
        .map(|edge| Predecessor {
            domains: edge.domains.clone(),
            arguments: edge.arguments.clone(),
            goal: substitute(&edge.arguments, &source.goal).unwrap(),
        })
        .collect::<Vec<_>>();
    instantiate(&mut env, &source, &edges).unwrap();
    assert!(
        instantiate(
            &mut env,
            &SourceLemma {
                goal: named_equal(c("Nat"), b(2), nat(0)),
                proof: named_refl(nat(0)),
                ..source.clone()
            },
            &edges
        )
        .is_err()
    );
    assert!(
        instantiate(
            &mut env,
            &SourceLemma {
                goal: named_equal(c("Nat"), b(2), nat(7)),
                ..source
            },
            &edges
        )
        .is_err()
    );
    assert!(
        super::loops::shared_exit::derive(
            &mut env,
            &outer,
            exits.clone(),
            vec![vec![], vec![]],
            &[],
            &[8],
            &[],
        )
        .is_err()
    );
    assert!(
        super::loops::shared_exit::derive(
            &mut env,
            &outer,
            exits.clone(),
            vec![vec![], vec![]],
            &["x".into()],
            &[],
            &[],
        )
        .is_err()
    );
    let mut changed_readonly = exits.clone();
    changed_readonly[1]
        .state
        .locals
        .get_mut("readonly")
        .unwrap()
        .value = Some(nat(6));
    assert!(
        super::loops::shared_exit::derive(
            &mut env,
            &outer,
            changed_readonly,
            vec![vec![], vec![]],
            &["x".into()],
            &[8],
            &[],
        )
        .is_err()
    );
    let mut missing_proof = exits.clone();
    missing_proof[1]
        .source
        .facts
        .retain(|f| f.origin != FactOrigin::Named(8));
    assert!(
        super::loops::shared_exit::derive(
            &mut env,
            &outer,
            missing_proof,
            vec![vec![], vec![]],
            &["x".into()],
            &[8],
            &[],
        )
        .is_err()
    );
    let mut inner_scope = exits.clone();
    inner_scope[1].source.scopes.push(2);
    assert!(
        super::loops::shared_exit::derive(
            &mut env,
            &outer,
            inner_scope,
            vec![vec![], vec![]],
            &["x".into()],
            &[8],
            &[],
        )
        .is_err()
    );
    assert!(
        super::loops::shared_exit::derive(
            &mut env,
            &outer,
            exits,
            vec![vec![]],
            &["x".into()],
            &[8],
            &[],
        )
        .is_err()
    );
    let mut forged = points.clone();
    forged[1].source.facts[0].proof = c("True.intro");
    assert!(merge_named(&mut env, &forged).is_err());
    let mut missing = points;
    missing[1].source.facts.clear();
    assert!(
        merge_named(&mut env, &missing)
            .unwrap()
            .point
            .source
            .facts
            .is_empty()
    );
}

#[test]
fn enum_arm_transport_checks_payload_models_and_actual_scope() {
    let fixture: serde_json::Value = serde_json::from_str(include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../litmus-core/enum-match-0-certificate-fault-0.accept.json"
    )))
    .unwrap();
    let program: Program = serde_json::from_value(fixture["program"].clone()).unwrap();
    let mut function = program
        .fns
        .iter()
        .find(|f| f.name == "restore")
        .unwrap()
        .clone();
    let body = function.body.take().unwrap();
    let Stmt::CaseE(_, arms) = &body else {
        panic!("fixture must retain terminal enum arms")
    };
    let arm = arms.iter().position(|a| a.variant == "One").unwrap();
    function.body = Some(Stmt::Block(vec![Stmt::Skip, body]));
    let post = function.typed_postcondition.as_ref().unwrap();
    let events = [vec![0], vec![1, arm]]
        .into_iter()
        .enumerate()
        .map(|(id, path)| Event {
            boundary: Boundary {
                path,
                phase: Phase::Before,
            },
            kind: EventKind::Site(id as u32),
        })
        .collect::<Vec<_>>();
    let boundaries = events
        .iter()
        .map(|e| e.boundary.clone())
        .collect::<Vec<_>>();
    let raw = control::derive(&program, &function, post, &[], &[], &boundaries).unwrap();
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    let raw = control::with_events_mode(&mut env, raw, &events, true).unwrap();
    let entry = raw.points.iter().find(|p| p.id == 0).unwrap().clone();
    let arm = raw.points.iter().find(|p| p.id == 1).unwrap().clone();
    let flow = FlowState {
        joined: merge_common(&mut env, std::slice::from_ref(&entry)).unwrap(),
        predecessors: vec![entry],
    };
    let entered = flow
        .clone()
        .enter_enum_branch(&mut env, vec![arm.clone()])
        .unwrap();
    assert_eq!(
        entered.joined.point.state.locals["n"].value,
        Some(Term::Bound { index: 1 })
    );
    assert_eq!(entered.joined.point.source.facts.len(), 1);
    assert!(
        flow.clone()
            .advance_straight(&mut env, vec![arm.clone()])
            .is_err()
    );
    let mut outside = arm.clone();
    outside.boundary = Boundary {
        path: vec![],
        phase: Phase::After,
    };
    assert!(
        flow.clone()
            .enter_enum_branch(&mut env, vec![outside])
            .is_err(),
        "a completed match was accepted as its arm entry"
    );
    let mut wrong_model = arm.clone();
    for (binder, domain) in wrong_model
        .state
        .binders
        .iter_mut()
        .zip(&mut wrong_model.state.domains)
    {
        if matches!(binder.origin, Origin::EnumPayload { .. }) {
            binder.domain = c("Bool");
            *domain = c("Bool");
        }
    }
    assert!(
        flow.clone()
            .enter_enum_branch(&mut env, vec![wrong_model])
            .is_err()
    );
    let mut wrong_tag = arm;
    wrong_tag.state.binders.last_mut().unwrap().origin = Origin::EnumGuard("Other".into());
    assert!(flow.enter_enum_branch(&mut env, vec![wrong_tag]).is_err());
}

#[test]
fn loop_enum_premise_cannot_select_another_variant() {
    let fixture: serde_json::Value = serde_json::from_str(include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../litmus-core/enum-loop-0-certificate-fault-8.reject.json"
    )))
    .unwrap();
    let program: Program = serde_json::from_value(fixture["program"].clone()).unwrap();
    assert!(
        crate::check_program(&program).is_err(),
        "a forged loop variant premise accepted a changed tag"
    );
}

#[test]
fn enum_continuation_values_keep_only_checked_constructor_equations() {
    let b = |index| Term::Bound { index };
    let cu = |name: &str, level| Term::Constant {
        name: name.into(),
        levels: vec![level],
    };
    let apply = |head, args: [Term; 3]| args.into_iter().fold(head, super::app);
    use control::FactOrigin;
    let fixture: serde_json::Value = serde_json::from_str(include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../litmus-core/enum-match-0-certificate-fault-0.accept.json"
    )))
    .unwrap();
    for fault in 0..3 {
        let program: Program = serde_json::from_value(fixture["program"].clone()).unwrap();
        let mut function = program.fns[0].clone();
        let Stmt::CaseE(operand, mut arms) = function.body.take().unwrap() else {
            panic!()
        };
        for arm in &mut arms {
            let Stmt::Block(body) = &arm.body else {
                panic!()
            };
            let mut assignment = body[1].clone();
            if arm.variant == "One" {
                let Stmt::Assign(_, RVal::Enum(_, tag, payloads)) = &mut assignment else {
                    panic!()
                };
                if fault == 1 {
                    *tag = "Other".into();
                }
                if fault == 2 {
                    payloads[0] = Operand::Nat(7);
                }
            }
            arm.body = Stmt::Block(
                std::iter::once(assignment)
                    .chain(arm.binds.iter().cloned().map(Stmt::End))
                    .collect(),
            );
        }
        function.body = Some(Stmt::Block(vec![
            Stmt::Var("result".into(), function.ret.clone()),
            Stmt::CaseE(operand, arms),
            Stmt::Ret(Operand::Move(Place::Loc("result".into())), vec![]),
        ]));
        let events = vec![Event {
            boundary: Boundary {
                path: vec![2],
                phase: Phase::Before,
            },
            kind: EventKind::Site(7),
        }];
        let plan = control::derive(
            &program,
            &function,
            function.typed_postcondition.as_ref().unwrap(),
            &[],
            &[],
            &[events[0].boundary.clone()],
        )
        .unwrap();
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let raw = control::with_events_mode(&mut env, plan, &events, true).unwrap();
        assert_eq!(raw.points.len(), 3);
        let joined = merge_conditional(&mut env, &raw.points).unwrap();
        let value = joined.point.state.locals["result"].value.clone().unwrap();
        let input = joined.point.state.entry_inputs[0].1.clone();
        let model = crate::runtime_model::captured(
            &mut env,
            &joined.point.state.domains,
            &joined.point.state.models.clone().into_iter().collect(),
            &function.ret,
            Some(&value),
        )
        .unwrap();
        let expected = apply(cu("Eq", 1), [model, value.clone(), input]);
        let facts = joined
            .point
            .source
            .facts
            .iter()
            .filter(|f| f.ty == expected)
            .collect::<Vec<_>>();
        assert_eq!(
            !facts.is_empty(),
            fault == 0,
            "wrong reconstruction equality for fault {fault}"
        );
        for (edge, point) in joined.edges.iter().zip(&raw.points) {
            assert_eq!(
                substitute(&edge.arguments, &value).unwrap(),
                point.state.locals["result"].value.clone().unwrap()
            );
            for fact in &facts {
                env.check_in_context(
                    &edge.domains,
                    &substitute(&edge.arguments, &fact.proof).unwrap(),
                    &substitute(&edge.arguments, &expected).unwrap(),
                )
                .unwrap();
            }
        }
        assert!(!joined.point.state.locals.contains_key("n"));
        let mut hidden = raw.points.clone();
        for p in &mut hidden {
            for f in &mut p.source.facts {
                f.origin = FactOrigin::Runtime {
                    path: vec![],
                    origin: Origin::CallGuarantee,
                };
            }
        }
        let hidden = merge_conditional(&mut env, &hidden).unwrap();
        assert!(
            !hidden
                .point
                .source
                .facts
                .iter()
                .any(|f| matches!(f.origin, FactOrigin::JoinValue(..))),
            "private callee facts were promoted into match equations"
        );
        let mut duplicated = raw.points.clone();
        duplicated.push(raw.points[0].clone());
        assert!(merge_conditional(&mut env, &duplicated).is_err());
        let mut bad = raw.points;
        bad[0].source.scopes.push(99);
        assert!(merge_conditional(&mut env, &bad).is_err());
    }
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    assert!(merge_conditional(&mut env, &[]).is_err());
    assert!(conditional_value_test(&b(0)).is_none());
}
