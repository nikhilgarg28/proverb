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
            models,
            evidence: vec![],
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
