use proverb_core::proof_kernel::{CheckedLogicEnv, Definition, Term};

fn c(name: &str) -> Term {
    Term::Constant {
        name: name.into(),
        levels: vec![],
    }
}

#[test]
fn extending_an_environment_preserves_the_original_certificate_snapshot() {
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    let original = env.check_proof(c("True.intro"), c("True")).unwrap();
    assert!(original.belongs_to(&env));
    let mut extended = env
        .with_definition(Definition {
            level_params: 0,
            name: "law".into(),
            r#type: c("True").into(),
            value: c("True.intro").into(),
            opaque_body: true,
        })
        .unwrap();
    assert!(!original.belongs_to(&extended));
    assert!(original.request().definitions.is_empty());
    let later = extended.check_proof(c("law"), c("True")).unwrap();
    assert!(later.belongs_to(&extended));
    assert_eq!(later.request().definitions.len(), 1);
    assert!(
        extended
            .with_definition(Definition {
                level_params: 0,
                name: "bad".into(),
                r#type: c("False").into(),
                value: c("law").into(),
                opaque_body: true,
            })
            .is_err()
    );
    assert_eq!(later.request().definitions.len(), 1);
    proverb_core::proof_kernel::check(&original.request()).unwrap();
    proverb_core::proof_kernel::check(&later.request()).unwrap();
}

#[test]
fn extending_cannot_replace_a_definition_or_assume_the_new_one() {
    let definition = Definition {
        level_params: 0,
        name: "law".into(),
        r#type: c("True").into(),
        value: c("True.intro").into(),
        opaque_body: false,
    };
    let env = CheckedLogicEnv::new(vec![definition.clone()]).unwrap();
    assert!(env.with_definition(definition).is_err());
    let env = CheckedLogicEnv::new(vec![]).unwrap();
    assert!(
        env.with_definition(Definition {
            level_params: 0,
            name: "law".into(),
            r#type: c("False").into(),
            value: c("law").into(),
            opaque_body: false,
        })
        .is_err()
    );
}

#[test]
fn source_comparison_preserves_names_without_changing_kernel_conversion() {
    fn app(f: Term, arg: Term) -> Term {
        Term::App {
            r#fn: Box::new(f),
            arg: Box::new(arg),
        }
    }
    fn n(value: u32) -> Term {
        Term::Nat {
            value: value.to_string(),
        }
    }
    let definition = Definition {
        level_params: 0,
        name: "identity".into(),
        r#type: Term::Pi {
            domain: Box::new(c("Nat")),
            body: Box::new(c("Nat")),
        }
        .into(),
        value: Term::Lam {
            domain: Box::new(c("Nat")),
            body: Box::new(Term::Bound { index: 0 }),
        }
        .into(),
        opaque_body: false,
    };
    let mut env = CheckedLogicEnv::new(vec![definition]).unwrap();
    let eq = |a, b| {
        app(
            app(
                app(
                    Term::Constant {
                        name: "Eq".into(),
                        levels: vec![1.into()],
                    },
                    c("Nat"),
                ),
                a,
            ),
            b,
        )
    };
    let refl = app(
        app(
            Term::Constant {
                name: "Eq.refl".into(),
                levels: vec![1.into()],
            },
            c("Nat"),
        ),
        n(1),
    );
    // Populate the ordinary reduction cache first.
    env.check(refl.clone(), eq(app(c("identity"), n(1)), n(1)))
        .unwrap();
    let value = app(c("identity"), app(app(c("Nat.add"), n(0)), n(1)));
    for _ in 0..2 {
        assert_eq!(
            env.normalize_opaque(value.clone()).unwrap(),
            app(c("identity"), n(1))
        );
        // A source comparison cache entry cannot make kernel conversion opaque.
        env.check(refl.clone(), eq(app(c("identity"), n(1)), n(1)))
            .unwrap();
    }
    assert!(env.normalize_opaque(Term::Bound { index: 0 }).is_err());
    env.check(refl, eq(app(c("identity"), n(1)), n(1))).unwrap();
}

#[test]
fn open_normalization_checks_the_binder_telescope() {
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    let argument = Term::Bound { index: 0 };
    let term = Term::LetE {
        r#type: Box::new(c("Nat")),
        value: Box::new(argument.clone()),
        body: Box::new(argument.clone()),
    };
    assert_eq!(
        env.normalize_opaque_in_context([&c("Nat")], &term).unwrap(),
        argument
    );
    assert!(
        env.normalize_opaque_in_context([&c("Bool")], &term)
            .is_err()
    );
    assert!(
        env.normalize_opaque_in_context([&c("True.intro")], &c("True.intro"))
            .is_err()
    );
}

#[test]
fn inference_reuse_keeps_the_complete_binder_context() {
    let pi = |domain, body| Term::Pi {
        domain: Box::new(domain),
        body: Box::new(body),
    };
    let call = Term::App {
        r#fn: Box::new(Term::Bound { index: 0 }),
        arg: Box::new(Term::Nat { value: "0".into() }),
    };
    let mut env = CheckedLogicEnv::new(vec![]).unwrap();
    let natural = pi(c("Nat"), c("Nat"));
    let boolean = pi(c("Bool"), c("Bool"));
    env.check(
        Term::Lam {
            domain: Box::new(natural.clone()),
            body: Box::new(call.clone()),
        },
        pi(natural, c("Nat")),
    )
    .unwrap();
    // Same interned body, different binder type: a Bool function cannot take 0.
    assert!(
        env.check(
            Term::Lam {
                domain: Box::new(boolean.clone()),
                body: Box::new(call)
            },
            pi(boolean, c("Nat"))
        )
        .is_err()
    );
}

#[test]
fn explicit_unfolding_reads_a_checked_body_on_first_use_and_respects_opacity() {
    for opaque_body in [false, true] {
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let definition = Definition {
            level_params: 0,
            name: "predicate".into(),
            r#type: Term::Sort { level: 0.into() }.into(),
            value: c("True").into(),
            opaque_body,
        };
        CheckedLogicEnv::new(vec![definition.clone()]).unwrap();
        env.admit_checked(definition).unwrap();
        for _ in 0..2 {
            let result = env.whnf_unfolding_here(&c("predicate"), "predicate");
            if opaque_body {
                assert!(result.is_err());
            } else {
                assert_eq!(result.unwrap(), c("True"));
            }
        }
    }
}

#[test]
fn explicit_unfolding_preserves_argument_order_and_stops_at_the_next_definition() {
    let app = |f, arg| Term::App {
        r#fn: Box::new(f),
        arg: Box::new(arg),
    };
    let pi = |body| Term::Pi {
        domain: Box::new(c("Nat")),
        body: Box::new(body),
    };
    let lam = |body| Term::Lam {
        domain: Box::new(c("Nat")),
        body: Box::new(body),
    };
    let mut env = CheckedLogicEnv::new(vec![
        Definition {
            level_params: 0,
            name: "zero".into(),
            r#type: c("Nat").into(),
            value: Term::Nat { value: "0".into() }.into(),
            opaque_body: false,
        },
        Definition {
            level_params: 0,
            name: "first".into(),
            r#type: pi(pi(c("Nat"))).into(),
            value: lam(lam(Term::Bound { index: 1 })).into(),
            opaque_body: false,
        },
    ])
    .unwrap();
    let call = |arg| app(app(c("first"), c("zero")), arg);
    let good = call(Term::Nat { value: "1".into() });
    for _ in 0..2 {
        assert!(env.whnf_unfolding_here(&good, "zero").is_err());
        assert!(env.whnf_unfolding_here(&call(c("True")), "first").is_err());
        assert!(
            env.whnf_unfolding_here(&app(good.clone(), c("zero")), "first")
                .is_err()
        );
        assert_eq!(env.whnf_unfolding_here(&good, "first").unwrap(), c("zero"));
    }
}
