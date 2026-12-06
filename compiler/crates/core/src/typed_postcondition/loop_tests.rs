use super::loops::*;
use super::*;
fn b(index: u32) -> Term {
    Term::Bound { index }
}
fn lam(domain: Term, body: Term) -> Term {
    Term::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
fn apps(t: Term, xs: impl IntoIterator<Item = Term>) -> Term {
    xs.into_iter().fold(t, app)
}
fn close(ds: &[Term], mut body: Term, lambda: bool) -> Term {
    for domain in ds.iter().rev() {
        body = if lambda {
            lam(domain.clone(), body)
        } else {
            pi(domain.clone(), body)
        };
    }
    body
}
/// Small test-only constructor: introductions, exact hypotheses, reflexivity
/// and True loop invariants. Every returned term is checked by the real kernel.
fn solve(env: &mut CheckedLogicEnv, ds: &[Term], goal: &Term) -> Result<Term> {
    let mut reduced = env.normalize_opaque(close(ds, goal.clone(), false))?;
    for _ in ds {
        let Term::Pi { body, .. } = reduced else {
            return Err("bad normalized telescope".into());
        };
        reduced = *body;
    }
    let answer = if reduced == c("True") {
        c("True.intro")
    } else if let Term::Pi { domain, body } = &reduced {
        // A Church existential is the only sort-0 argument generated here.
        if **domain == (Term::Sort { level: 0 }) {
            let Term::Pi {
                domain: handler, ..
            } = &**body
            else {
                return Err("missing handler".into());
            };
            let Term::Pi {
                domain: carrier_type,
                ..
            } = &**handler
            else {
                return Err("missing invariant type".into());
            };
            let ty = super::join::lower(carrier_type, 1)?;
            fn truth(ty: &Term) -> Term {
                match ty {
                    Term::Pi { domain, body } => lam((**domain).clone(), truth(body)),
                    _ => c("True"),
                }
            }
            let predicate = truth(&ty);
            let obligations = specialize(env, ds, &reduced, &predicate)?;
            let entry = solve(env, ds, &obligations.entry)?;
            let body = solve(env, ds, &obligations.body)?;
            discharge(env, ds, &reduced, &predicate, entry, body)?
        } else {
            let mut next = ds.to_vec();
            next.push((**domain).clone());
            lam((**domain).clone(), solve(env, &next, body)?)
        }
    } else {
        let mut head = &reduced;
        let mut args = vec![];
        while let Term::App { r#fn, arg } = head {
            args.push((**arg).clone());
            head = r#fn;
        }
        args.reverse();
        if *head == c("And") && args.len() == 2 {
            let a = solve(env, ds, &args[0])?;
            let z = solve(env, ds, &args[1])?;
            apps(c("And.intro"), [args[0].clone(), args[1].clone(), a, z])
        } else if *head
            == (Term::Constant {
                name: "Eq".into(),
                levels: vec![1],
            })
            && args.len() == 3
            && args[1] == args[2]
        {
            apps(
                Term::Constant {
                    name: "Eq.refl".into(),
                    levels: vec![1],
                },
                [args[0].clone(), args[1].clone()],
            )
        } else {
            let mut found = None;
            for i in 0..ds.len() {
                let term = b(i as u32);
                if env
                    .check(
                        close(ds, term.clone(), true),
                        close(ds, reduced.clone(), false),
                    )
                    .is_ok()
                {
                    found = Some(term);
                    break;
                }
            }
            found.ok_or_else(|| format!("test constructor cannot prove {reduced:?}"))?
        }
    };
    env.check(
        close(ds, answer.clone(), true),
        close(ds, goal.clone(), false),
    )?;
    Ok(answer)
}
fn fixture(generic: bool) -> (crate::Program, FnDecl, Vec<TypeParameter>) {
    let mut parameters = vec![];
    let mut inputs = vec![crate::Param {
        name: "flag".into(),
        mode: Mode::Val,
        ty: Ty::Bool,
    }];
    let mut ret = Ty::Bool;
    let mut condition = lam(
        c("Bool"),
        lam(c("Bool"), equality(c("Bool"), b(0), c("Bool.false"))),
    );
    let mut models = vec![];
    let returned = if generic {
        ret = Ty::Param("T".into());
        models.push(ret.clone());
        parameters.push(TypeParameter {
            name: "T".into(),
            copy: false,
            discard: true,
        });
        inputs.insert(
            0,
            crate::Param {
                name: "x".into(),
                mode: Mode::Val,
                ty: ret.clone(),
            },
        );
        condition = lam(
            Term::Sort { level: 1 },
            lam(b(0), lam(c("Bool"), lam(b(2), equality(b(3), b(0), b(2))))),
        );
        "x"
    } else {
        "flag"
    };
    let branch = Stmt::Ite(
        Operand::Copy(Place::Loc("flag".into())),
        Box::new(Stmt::Block(vec![
            Stmt::Drop(Place::Loc("flag".into())),
            Stmt::Assign(
                Place::Loc("flag".into()),
                crate::RVal::Use(Operand::Bool(false)),
            ),
            Stmt::Cont("L".into()),
        ])),
        Box::new(Stmt::Brk("L".into())),
    );
    let f = FnDecl {
        name: "finish".into(),
        trusted: None,
        intrinsic: None,
        resource_step: false,
        linkage: Default::default(),
        params: inputs,
        lparams: vec![],
        lresults: vec![],
        needs: vec![],
        needs_p: vec![],
        ret,
        ret_mode: Mode::Val,
        gives: vec![],
        gives_p: vec![],
        body: Some(Stmt::Block(vec![
            Stmt::Loop("L".into(), Box::new(branch)),
            Stmt::Ret(Operand::Move(Place::Loc(returned.into())), vec![]),
        ])),
        typed_postcondition: Some(TypedPostcondition {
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
            models,
            evidence: vec![],
            snapshots: vec![],
            proof_arguments: None,
            condition,
            proof: c("True.intro"),
        }),
    };
    let p = serde_json::from_str(r#"{"structs":[],"enums":[],"perms":[],"fns":[]}"#).unwrap();
    (p, f, parameters)
}
#[test]
fn actual_loop_obligations_admit_checked_bool_and_arbitrary_generic_results() {
    for generic in [false, true] {
        let (mut p, mut f, params) = fixture(generic);
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let (_, goal) = obligation_in(
            &p,
            &f,
            f.typed_postcondition.as_ref().unwrap(),
            &params,
            &[],
        )
        .unwrap();
        let certificate = solve(&mut env, &[], &goal).unwrap();
        f.typed_postcondition.as_mut().unwrap().proof = certificate;
        if generic {
            p.generics.functions.push(crate::GenericFnDecl {
                parameters: params,
                equalities: vec![],
                logical: false,
                bounds: vec![],
                definition: f.clone(),
            });
        } else {
            p.fns.push(f.clone());
        }
        crate::check_program(&p).unwrap();
        // The same certificate cannot prove the modified loop's actual exit.
        if !generic {
            let mut invalid = f.clone();
            invalid.name = "invalid_unused_callee".into();
            invalid.typed_postcondition.as_mut().unwrap().proof = c("True.intro");
            p.fns.push(invalid);
            assert!(crate::check_program(&p).is_err());
            p.fns.pop();
            let Stmt::Block(body) = f.body.as_mut().unwrap() else {
                unreachable!()
            };
            let Stmt::Loop(_, body) = &mut body[0] else {
                unreachable!()
            };
            let Stmt::Ite(_, _, no) = &mut **body else {
                unreachable!()
            };
            **no = Stmt::Block(vec![
                Stmt::Drop(Place::Loc("flag".into())),
                Stmt::Assign(
                    Place::Loc("flag".into()),
                    crate::RVal::Use(Operand::Bool(true)),
                ),
                Stmt::Brk("L".into()),
            ]);
            p.fns[0] = f;
            assert!(crate::check_program(&p).is_err());
        }
    }
}
#[test]
fn kept_proof_templates_check_current_captures_and_cannot_duplicate_names() {
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    let ty = pi(c("Bool"), Term::Sort { level: 0 });
    let template = KeptTemplate {
        id: 7,
        family: lam(c("Bool"), equality(c("Bool"), b(0), c("Bool.false"))),
    };
    let kept = KeptInvariant::new(&mut env, &[], ty.clone(), vec![template.clone()]).unwrap();
    let refl = apps(
        Term::Constant {
            name: "Eq.refl".into(),
            levels: vec![1],
        },
        [c("Bool"), c("Bool.false")],
    );
    let proof = kept
        .establish(
            &mut env,
            &[],
            &[c("Bool.false")],
            std::slice::from_ref(&refl),
        )
        .unwrap();
    assert!(
        kept.establish(&mut env, &[], &[c("Bool.true")], &[refl])
            .is_err()
    );
    assert!(
        kept.project(&mut env, &[], &[c("Bool.true")], proof.clone())
            .is_err()
    );
    assert_eq!(
        kept.project(&mut env, &[], &[c("Bool.false")], proof)
            .unwrap()[0]
            .0,
        7
    );
    assert!(KeptInvariant::new(&mut env, &[], ty, vec![template.clone(), template]).is_err());
}
#[test]
fn carry_analysis_tracks_moves_and_nested_targets_but_not_unreachable_writes() {
    let types = vec![("x".into(), Ty::Bool), ("y".into(), Ty::Bool)];
    let moved = Stmt::Assign(
        Place::Loc("temp".into()),
        crate::RVal::Use(Operand::Move(Place::Loc("x".into()))),
    );
    assert_eq!(
        carried_places(&types, &moved).unwrap(),
        vec![types[0].clone()]
    );
    let body = Stmt::Block(vec![
        Stmt::Loop("inner".into(), Box::new(Stmt::Brk("outer".into()))),
        Stmt::Drop(Place::Loc("y".into())),
    ]);
    assert!(carried_places(&types, &body).unwrap().is_empty());
    let body = Stmt::Block(vec![
        Stmt::Loop("inner".into(), Box::new(Stmt::Brk("inner".into()))),
        Stmt::Drop(Place::Loc("y".into())),
    ]);
    assert_eq!(
        carried_places(&types, &body).unwrap(),
        vec![types[1].clone()]
    );
}

#[test]
fn loop_trace_retains_actual_heads_jumps_and_frozen_inputs() {
    use super::control::{Boundary, Origin, Phase};
    for generic in [false, true] {
        let (p, f, parameters) = fixture(generic);
        let post = f.typed_postcondition.as_ref().unwrap();
        let plan = trace::derive(&p, &f, post, &parameters, &[], None).unwrap();
        assert_eq!(
            plan.report.goal,
            obligation_in(&p, &f, post, &parameters, &[]).unwrap().1
        );
        assert_eq!(plan.report.loops.len(), 1);
        assert_eq!(
            plan.report.loops[0].carried,
            vec![("flag".into(), Ty::Bool)]
        );
        assert_eq!(plan.report.jumps.len(), 2);
        let back = plan
            .report
            .jumps
            .iter()
            .find(|j| j.kind == trace::JumpKind::Continue)
            .unwrap();
        assert_eq!(back.values, vec![c("Bool.false")]);
        assert_eq!(back.target_path, vec![0]);
        let exit = plan
            .report
            .jumps
            .iter()
            .find(|j| j.kind == trace::JumpKind::Break)
            .unwrap();
        assert_eq!(exit.values, vec![b(2)]);
        let boundary = Boundary {
            path: vec![0, 0],
            phase: Phase::Before,
        };
        let head = plan
            .report
            .points
            .iter()
            .find(|p| p.boundary == boundary)
            .unwrap();
        let n = plan.entry_domains.len();
        assert_eq!(head.state.binders.len(), n + 3);
        assert_eq!(
            head.state.binders[n + 1].origin,
            Origin::LoopValue("flag".into())
        );
        assert_eq!(head.state.locals["flag"].value, Some(b(1)));
        assert_eq!(
            head.state
                .entry_inputs
                .iter()
                .find(|(name, _)| name == "flag")
                .unwrap()
                .1,
            b(3)
        );
        if generic {
            assert_eq!(head.state.locals["x"].value, Some(b(4)));
        }
        assert_eq!(
            plan.report
                .points
                .iter()
                .filter(|p| p.boundary
                    == Boundary {
                        path: vec![0],
                        phase: Phase::After
                    })
                .count(),
            1
        );
        let sparse = trace::derive(
            &p,
            &f,
            post,
            &parameters,
            &[],
            Some(std::slice::from_ref(&boundary)),
        )
        .unwrap();
        assert_eq!(sparse.report.points.len(), 1);
        assert_eq!(sparse.report.loops.len(), 1);
        assert_eq!(sparse.report.jumps.len(), 2);
        assert!(
            trace::derive(
                &p,
                &f,
                post,
                &parameters,
                &[],
                Some(&[boundary.clone(), boundary])
            )
            .is_err()
        );
        let missing = Boundary {
            path: vec![1],
            phase: Phase::After,
        };
        assert!(trace::derive(&p, &f, post, &parameters, &[], Some(&[missing])).is_err());
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        for point in &plan.report.points {
            env.check(
                close(&point.state.domains, point.goal.clone(), true),
                close(&point.state.domains, Term::Sort { level: 0 }, false),
            )
            .unwrap();
            let models = point.state.models.clone().into_iter().collect();
            for local in point.state.locals.values() {
                if let Some(value) = &local.value {
                    env.check(
                        close(&point.state.domains, value.clone(), true),
                        close(
                            &point.state.domains,
                            model_type(&models, &local.ty).unwrap(),
                            false,
                        ),
                    )
                    .unwrap();
                }
            }
        }
    }
    let (p, mut f, parameters) = fixture(false);
    f.body = Some(Stmt::Block(vec![
        Stmt::Loop(
            "outer".into(),
            Box::new(Stmt::Loop(
                "inner".into(),
                Box::new(Stmt::Brk("outer".into())),
            )),
        ),
        Stmt::Ret(Operand::Copy(Place::Loc("flag".into())), vec![]),
    ]));
    let post = f.typed_postcondition.as_ref().unwrap();
    let nested = trace::derive(&p, &f, post, &parameters, &[], None).unwrap();
    assert_eq!(nested.report.loops.len(), 2);
    assert_eq!(nested.report.jumps[0].target_path, vec![0]);
    assert!(!nested.report.points.iter().any(|p| p.boundary
        == Boundary {
            path: vec![0, 0],
            phase: Phase::After
        }));
    let missing = Boundary {
        path: vec![0, 0],
        phase: Phase::After,
    };
    assert!(trace::derive(&p, &f, post, &parameters, &[], Some(&[missing])).is_err());
}

fn refl(model: Term, value: Term) -> Term {
    apps(
        Term::Constant {
            name: "Eq.refl".into(),
            levels: vec![1],
        },
        [model, value],
    )
}
fn loop_point(
    report: &trace::Report,
    path: &[usize],
    phase: super::control::Phase,
) -> trace::Point {
    (**report
        .points
        .iter()
        .find(|p| p.boundary.path == path && p.boundary.phase == phase)
        .unwrap())
    .clone()
}
fn source_kept(context: &source::Context, id: u32) -> &super::control::Fact {
    context
        .source
        .facts
        .iter()
        .find(|f| f.origin == super::control::FactOrigin::Named(id))
        .unwrap()
}
fn generic_loop_source_fixture(recurring: bool) -> (crate::Program, FnDecl, Vec<TypeParameter>) {
    let (mut program, mut identity, parameters) = fixture(true);
    identity.name = "identity".into();
    identity.params.pop();
    identity.typed_postcondition.as_mut().unwrap().condition = lam(
        Term::Sort { level: 1 },
        lam(b(0), lam(b(1), equality(b(2), b(0), b(1)))),
    );
    identity.typed_postcondition.as_mut().unwrap().proof =
        lam(Term::Sort { level: 1 }, lam(b(0), refl(b(1), b(0))));
    identity.body = Some(Stmt::Ret(Operand::Move(Place::Loc("x".into())), vec![]));
    program.generics.functions.push(crate::GenericFnDecl {
        definition: identity.clone(),
        parameters: parameters.clone(),
        equalities: vec![],
        bounds: vec![],
        logical: false,
    });
    crate::check_program(&program).unwrap();
    let f = FnDecl {
        name: "through_loop".into(),
        body: Some(Stmt::Block(vec![
            Stmt::Loop(
                "L".into(),
                Box::new(Stmt::Block(vec![
                    Stmt::Var("result".into(), Ty::Param("T".into())),
                    Stmt::Assign(
                        Place::Loc("result".into()),
                        crate::RVal::Instance(
                            crate::CallTarget::Function(
                                "identity".into(),
                                vec![Ty::Param("T".into())],
                                vec![],
                            ),
                            vec![crate::Arg::Val(Operand::Move(Place::Loc("x".into())))],
                            vec![],
                            vec![],
                        ),
                    ),
                    Stmt::Assign(
                        Place::Loc("x".into()),
                        crate::RVal::Use(Operand::Move(Place::Loc("result".into()))),
                    ),
                    Stmt::End("result".into()),
                    if recurring {
                        Stmt::Cont("L".into())
                    } else {
                        Stmt::Brk("L".into())
                    },
                ])),
            ),
            Stmt::Ret(Operand::Move(Place::Loc("x".into())), vec![]),
        ])),
        ..identity
    };
    (program, f, parameters)
}
#[test]
fn source_loop_specialization_checks_kept_updates_and_real_backedges() {
    use super::control::{EventKind, Origin, Phase};
    for recurring in [false, true] {
        let (mut program, mut f, parameters) = generic_loop_source_fixture(recurring);
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let report = trace::derive(
            &program,
            &f,
            f.typed_postcondition.as_ref().unwrap(),
            &parameters,
            &[],
            None,
        )
        .unwrap()
        .report;
        let initial =
            source::Context::initial(&mut env, loop_point(&report, &[], Phase::Before)).unwrap();
        let family = lam(b(1), equality(b(2), b(0), b(1)));
        let declared = initial
            .declare_kept(
                &mut env,
                11,
                &["x".into()],
                family.clone(),
                refl(b(1), b(0)),
            )
            .unwrap();
        assert!(
            initial
                .declare_kept(
                    &mut env,
                    11,
                    &["x".into()],
                    lam(c("Nat"), c("True")),
                    c("True.intro")
                )
                .is_err()
        );
        let entry = declared
            .advance(&mut env, loop_point(&report, &[0], Phase::Before))
            .unwrap();
        let raw_head = loop_point(&report, &[0, 0], Phase::Before);
        assert!(entry.advance(&mut env, raw_head.clone()).is_err());
        let head =
            source::enter_head(&mut env, &entry, &report.loops[0], &raw_head, &[11]).unwrap();
        assert_eq!(head.context.point.state.domains.len(), 4);
        assert_eq!(head.context.point.state.models["T"], b(3));
        assert_eq!(head.context.point.state.entry_inputs[0].1, b(2));
        assert_eq!(head.context.point.state.locals["x"].value, Some(b(1)));
        assert_eq!(head.context.source.facts.len(), 1);
        assert_eq!(source_kept(&head.context, 11).owner, 0);
        assert!(source::enter_head(&mut env, &entry, &report.loops[0], &raw_head, &[12]).is_err());
        assert!(
            source::specialize(&mut env, &raw_head, &[0], "other", &head.kept.predicate).is_err()
        );
        assert!(source::specialize(&mut env, &raw_head, &[0], "L", &c("True.intro")).is_err());
        let inner = head
            .context
            .event(
                &mut env,
                &EventKind::Enter {
                    parent: 0,
                    scope: 1,
                },
            )
            .unwrap();
        let next = source::specialize(
            &mut env,
            &loop_point(&report, &[0, 0, 4], Phase::Before),
            &[0],
            "L",
            &head.kept.predicate,
        )
        .unwrap()
        .point;
        let called = inner.advance(&mut env, next).unwrap();
        assert!(
            called
                .advance(&mut env, head.context.point.clone())
                .is_err()
        );
        let old = source_kept(&called, 11).proof.clone();
        assert!(called.assign_kept(&mut env, 11, old.clone()).is_err());
        if recurring {
            assert!(head.backedge(&mut env, &called, &report.jumps[0]).is_err());
        } else {
            let after = source::specialize(
                &mut env,
                &loop_point(&report, &[0], Phase::After),
                &[0],
                "L",
                &head.kept.predicate,
            )
            .unwrap()
            .point;
            assert!(called.advance(&mut env, after).is_err());
        }
        let motive = lam(
            b(5),
            lam(equality(b(6), b(4), b(0)), equality(b(7), b(3), b(1))),
        );
        let restored = apps(
            Term::Constant {
                name: "Eq.rec".into(),
                levels: vec![0, 1],
            },
            [b(5), b(3), motive, b(0), b(4), old],
        );
        let repaired = called.assign_kept(&mut env, 11, restored.clone()).unwrap();
        let fact = source_kept(&repaired, 11).clone();
        let private = repaired
            .event(
                &mut env,
                &EventKind::Proved {
                    id: 20,
                    ty: fact.ty,
                    proof: fact.proof,
                },
            )
            .unwrap();
        let rewritten = private
            .event(
                &mut env,
                &EventKind::Rewrite {
                    id: 21,
                    model: b(5),
                    left: b(1),
                    right: b(4),
                    proof: restored,
                },
            )
            .unwrap();
        let exited = rewritten.event(&mut env, &EventKind::Leave(1)).unwrap();
        assert_eq!(exited.source.facts.len(), 1);
        assert!(exited.source.rewrites.is_empty());
        let proof = if recurring {
            let proof = head.backedge(&mut env, &exited, &report.jumps[0]).unwrap();
            let mut wrong = report.jumps[0].clone();
            wrong.kind = trace::JumpKind::Break;
            assert!(head.backedge(&mut env, &exited, &wrong).is_err());
            proof
        } else {
            source_kept(&exited, 11).proof.clone()
        };
        let body = close(
            &exited.point.state.domains[entry.point.state.domains.len()..],
            proof,
            true,
        );
        let certificate = discharge(
            &mut env,
            &entry.point.state.domains,
            &entry.point.goal,
            &head.kept.predicate,
            head.entry_proof.clone(),
            body,
        )
        .unwrap();
        f.typed_postcondition.as_mut().unwrap().proof =
            close(&entry.point.state.domains, certificate, true);
        program.generics.functions.push(crate::GenericFnDecl {
            definition: f,
            parameters,
            equalities: vec![],
            bounds: vec![],
            logical: false,
        });
        crate::check_program(&program).unwrap();
        let nested = declared
            .event(
                &mut env,
                &EventKind::Enter {
                    parent: 0,
                    scope: 9,
                },
            )
            .unwrap();
        let nested = nested
            .declare_kept(&mut env, 90, &["x".into()], family, refl(b(1), b(0)))
            .unwrap();
        let gone = nested.event(&mut env, &EventKind::Leave(9)).unwrap();
        assert!(!gone.kept.iter().any(|b| b.id == 90));
        assert!(gone.assign_kept(&mut env, 90, refl(b(1), b(0))).is_err());
        let mut changed = entry.clone();
        changed.point.state.entry_inputs[0].1 = b(1);
        assert!(
            source::enter_head(&mut env, &changed, &report.loops[0], &raw_head, &[11]).is_err()
        );
        let mut wrong = raw_head.clone();
        wrong.state.binders.last_mut().unwrap().origin = Origin::CallGuarantee;
        assert!(source::enter_head(&mut env, &entry, &report.loops[0], &wrong, &[11]).is_err());
    }
}
#[test]
fn loop_source_advance_cannot_hide_completed_arms() {
    use super::control::Phase;
    let (p, mut f, _) = fixture(false);
    f.typed_postcondition.as_mut().unwrap().condition = lam(c("Bool"), lam(c("Bool"), c("True")));
    f.body = Some(Stmt::Block(vec![
        Stmt::Ite(
            Operand::Copy(Place::Loc("flag".into())),
            Box::new(Stmt::Skip),
            Box::new(Stmt::Skip),
        ),
        Stmt::Ret(Operand::Copy(Place::Loc("flag".into())), vec![]),
    ]));
    let report = trace::derive(
        &p,
        &f,
        f.typed_postcondition.as_ref().unwrap(),
        &[],
        &[],
        None,
    )
    .unwrap()
    .report;
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    let start =
        source::Context::initial(&mut env, loop_point(&report, &[], Phase::Before)).unwrap();
    let arm = start
        .advance(&mut env, loop_point(&report, &[0, 0], Phase::Before))
        .unwrap();
    let after = loop_point(&report, &[0], Phase::After);
    assert!(arm.advance(&mut env, after.clone()).is_err());
    assert!(start.advance(&mut env, after).is_err());
    assert!(
        arm.advance(&mut env, loop_point(&report, &[0, 1], Phase::Before))
            .is_err()
    );
}
#[test]
fn source_loop_exit_checks_once_then_transports_actual_kept_evidence() {
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    let nat = |n: u32| Term::Nat {
        value: n.to_string(),
    };
    let eq = |a: Term, b: Term| equality(c("Nat"), a, b);
    let ty = pi(c("Nat"), Term::Sort { level: 0 });
    let kept = KeptInvariant::new(
        &mut env,
        &[],
        ty.clone(),
        vec![KeptTemplate {
            id: 10,
            family: lam(c("Nat"), eq(b(0), nat(7))),
        }],
    )
    .unwrap();
    let exit = exit::context(&mut env, &[], kept).unwrap();
    assert_eq!(exit.domains.len(), 2);
    assert_eq!(exit.values, vec![b(1)]);
    assert_eq!(exit.facts[0].0, 10);
    let first = exit::Edge {
        domains: vec![c("Nat"), eq(b(0), nat(7))],
        outer_arguments: vec![],
        values: vec![b(1)],
        proofs: vec![b(0)],
        goal: eq(b(1), nat(7)),
    };
    let second = exit::Edge {
        domains: vec![c("Bool"), c("Nat"), eq(b(0), nat(7)), c("True")],
        outer_arguments: vec![],
        values: vec![b(2)],
        proofs: vec![b(1)],
        goal: eq(b(2), nat(7)),
    };
    let goal = eq(b(1), nat(7));
    let proof = exit.facts[0].2.clone();
    assert!(
        exit::discharge(
            &mut env,
            &exit,
            goal.clone(),
            proof.clone(),
            &[first.clone(), second.clone()]
        )
        .is_ok()
    );
    let mut stale = second.clone();
    stale.values = vec![nat(8)];
    stale.goal = eq(nat(8), nat(7));
    assert!(
        exit::discharge(
            &mut env,
            &exit,
            goal.clone(),
            proof.clone(),
            &[first.clone(), stale]
        )
        .is_err()
    );
    let mut absent = second.clone();
    absent.proofs.clear();
    assert!(
        exit::discharge(
            &mut env,
            &exit,
            goal.clone(),
            proof.clone(),
            &[first.clone(), absent]
        )
        .is_err()
    );
    let empty = KeptInvariant::new(&mut env, &[], ty, vec![]).unwrap();
    let no_facts = exit::context(&mut env, &[], empty).unwrap();
    let mut first_empty = first;
    first_empty.proofs.clear();
    let mut second_empty = second;
    second_empty.proofs.clear();
    assert!(
        exit::discharge(
            &mut env,
            &no_facts,
            goal,
            b(0),
            &[first_empty.clone(), second_empty.clone()]
        )
        .is_err()
    );
    assert!(
        exit::discharge(
            &mut env,
            &no_facts,
            eq(b(1), nat(7)),
            refl(c("Nat"), b(1)),
            &[exit::Edge {
                domains: vec![],
                outer_arguments: vec![],
                values: vec![nat(7)],
                proofs: vec![],
                goal: eq(nat(7), nat(7))
            }]
        )
        .is_err()
    );
    assert!(
        exit::discharge(
            &mut env,
            &no_facts,
            eq(b(1), b(1)),
            refl(c("Nat"), b(1)),
            &[]
        )
        .is_err()
    );
    first_empty.goal = eq(b(1), b(1));
    second_empty.goal = eq(b(2), b(2));
    assert!(
        exit::discharge(
            &mut env,
            &no_facts,
            eq(b(1), b(1)),
            refl(c("Nat"), b(1)),
            &[first_empty, second_empty]
        )
        .is_ok()
    );
}

#[test]
fn kept_family_shift_preserves_dependent_argument_binders() {
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    let family = lam(Term::Sort { level: 1 }, lam(b(0), c("True")));
    let ty = pi(Term::Sort { level: 1 }, pi(b(0), Term::Sort { level: 0 }));
    let kept = KeptInvariant::new(
        &mut env,
        &[c("Nat")],
        ty,
        vec![KeptTemplate { id: 1, family }],
    )
    .unwrap();
    let shifted = kept.shifted(1).unwrap();
    assert_eq!(shifted.domains[1], b(0));
    let domains = [c("Nat"), c("Bool")];
    let values = [c("Bool"), c("Bool.false")];
    let proof = shifted
        .establish(&mut env, &domains, &values, &[c("True.intro")])
        .unwrap();
    assert_eq!(
        shifted
            .project(&mut env, &domains, &values, proof)
            .unwrap()
            .len(),
        1
    );
}

#[test]
fn loop_source_kept_templates_mix_changed_and_read_only_captures() {
    use super::control::Phase;
    let (program, f, parameters) = fixture(true);
    let report = trace::derive(
        &program,
        &f,
        f.typed_postcondition.as_ref().unwrap(),
        &parameters,
        &[],
        None,
    )
    .unwrap()
    .report;
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    let initial =
        source::Context::initial(&mut env, loop_point(&report, &[], Phase::Before)).unwrap();
    let family = lam(b(2), lam(c("Bool"), equality(b(4), b(1), b(3))));
    let initial = initial
        .declare_kept(
            &mut env,
            41,
            &["x".into(), "flag".into()],
            family,
            refl(b(2), b(1)),
        )
        .unwrap();
    let entry = initial
        .advance(&mut env, loop_point(&report, &[0], Phase::Before))
        .unwrap();
    let head = source::enter_head(
        &mut env,
        &entry,
        &report.loops[0],
        &loop_point(&report, &[0, 0], Phase::Before),
        &[41],
    )
    .unwrap();
    assert_eq!(head.places, vec![("flag".into(), Ty::Bool)]);
    assert_eq!(head.context.point.state.locals["x"].value, Some(b(3)));
    let fact = source_kept(&head.context, 41);
    env.check(
        close(&head.context.point.state.domains, fact.proof.clone(), true),
        close(
            &head.context.point.state.domains,
            equality(b(4), b(3), b(3)),
            false,
        ),
    )
    .unwrap();
}

#[test]
fn loop_recipe_retains_every_trace_point_and_exact_loop_and_jump_goals() {
    use std::collections::VecDeque;
    use trace::Step;
    fn points<'a>(steps: &'a VecDeque<Step>, out: &mut Vec<&'a trace::Point>) {
        for step in steps {
            match step {
                Step::Point(p) => out.push(p),
                Step::Split(a, b) => {
                    points(a, out);
                    points(b, out);
                }
                Step::Loop { body, .. } => points(body, out),
                Step::Jump {
                    continuation: Some(rest),
                    ..
                } => points(rest, out),
                _ => {}
            }
        }
    }
    fn change_break(steps: &mut VecDeque<Step>) -> Option<Step> {
        for step in steps {
            match step {
                Step::Jump { jump, .. } if jump.kind == trace::JumpKind::Break => {
                    jump.goal = c("False");
                    return Some(step.clone());
                }
                Step::Split(a, b) => {
                    if let Some(step) = change_break(a).or_else(|| change_break(b)) {
                        return Some(step);
                    }
                }
                Step::Loop { body, .. } => {
                    if let Some(step) = change_break(body) {
                        return Some(step);
                    }
                }
                _ => {}
            }
        }
        None
    }
    for generic in [false, true] {
        let (p, f, parameters) = fixture(generic);
        let plan = trace::derive(
            &p,
            &f,
            f.typed_postcondition.as_ref().unwrap(),
            &parameters,
            &[],
            None,
        )
        .unwrap();
        assert_eq!(plan.erased().unwrap(), plan.report.goal);
        let mut actual = vec![];
        points(&plan.report.steps, &mut actual);
        assert_eq!(actual.len(), plan.report.points.len());
        for (a, b) in actual.iter().zip(&plan.report.points) {
            assert!(
                std::ptr::eq(*a, &**b),
                "recipe and comparison trace must share the same actual point"
            );
        }
        let mut missing_premise = plan.report.steps.clone();
        let cutpoint = missing_premise
            .iter_mut()
            .find(|s| matches!(s, Step::Loop { .. }))
            .unwrap();
        let Step::Loop { head_binders, .. } = cutpoint else {
            unreachable!()
        };
        head_binders.pop();
        assert!(trace::erase(&missing_premise).is_err());
        let mut wrong_exit = plan.report.steps.clone();
        let bad_jump = change_break(&mut wrong_exit).unwrap();
        assert!(trace::erase(&VecDeque::from([bad_jump])).is_err());
        assert!(trace::erase(&wrong_exit).is_err());
        let mut extra = plan.report.steps.clone();
        extra.push_back(Step::Goal(c("True")));
        assert!(trace::erase(&extra).is_err());
    }
}

#[test]
fn carried_effects_separate_return_cleanup_from_continuing_paths() {
    let types = vec![("x".into(), Ty::Int(32)), ("flag".into(), Ty::Bool)];
    let test = Operand::Copy(Place::Loc("flag".into()));
    let returning = Stmt::Ite(
        test.clone(),
        Box::new(Stmt::Block(vec![
            Stmt::Drop(Place::Loc("x".into())),
            Stmt::Ret(Operand::Unit, vec![]),
        ])),
        Box::new(Stmt::Cont("L".into())),
    );
    assert_eq!(carried_places(&types, &returning).unwrap(), vec![]);
    let write = Stmt::Assign(Place::Loc("x".into()), crate::RVal::Use(Operand::Nat(1)));
    let breaking = Stmt::Ite(
        test.clone(),
        Box::new(Stmt::Block(vec![write.clone(), Stmt::Brk("L".into())])),
        Box::new(Stmt::Cont("L".into())),
    );
    assert_eq!(
        carried_places(&types, &breaking).unwrap(),
        vec![("x".into(), Ty::Int(32))]
    );
    let nested = Stmt::Loop(
        "inner".into(),
        Box::new(Stmt::Ite(
            test,
            Box::new(Stmt::Block(vec![write, Stmt::Cont("inner".into())])),
            Box::new(Stmt::Brk("inner".into())),
        )),
    );
    assert_eq!(
        carried_places(&types, &Stmt::Block(vec![nested, Stmt::Cont("L".into())])).unwrap(),
        vec![("x".into(), Ty::Int(32))]
    );
}
