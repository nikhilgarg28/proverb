use proverb_core::{
    Fixture,
    check::check_program_with_memo,
    check_memo::CheckMemo,
    check_program,
    proof_kernel::{CheckedLogicEnv, Definition, Term},
};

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
            name: "law".into(),
            r#type: c("True"),
            value: c("True.intro"),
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
                name: "bad".into(),
                r#type: c("False"),
                value: c("law"),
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
        name: "law".into(),
        r#type: c("True"),
        value: c("True.intro"),
        opaque_body: false,
    };
    let env = CheckedLogicEnv::new(vec![definition.clone()]).unwrap();
    assert!(env.with_definition(definition).is_err());
    let env = CheckedLogicEnv::new(vec![]).unwrap();
    assert!(
        env.with_definition(Definition {
            name: "law".into(),
            r#type: c("False"),
            value: c("law"),
            opaque_body: false,
        })
        .is_err()
    );
}

#[test]
fn unused_declarations_must_be_checked_before_core_admission() {
    let mut program = Fixture::from_json(include_str!(
        "../../../../litmus-core/typed-postcondition-follows-the-actual-scalar-body.accept.json"
    ))
    .unwrap()
    .program;
    let mut cold = CheckMemo::new([0; 32], vec![]);
    check_program_with_memo(&program, 1, &mut cold).unwrap();
    program.logical_definitions.push(Definition {
        name: "law".into(),
        r#type: c("True"),
        value: c("True.intro"),
        opaque_body: true,
    });
    let mut warm = CheckMemo::new([0; 32], cold.receipts());
    check_program_with_memo(&program, 1, &mut warm).unwrap();
    assert_eq!(warm.reused, program.fns.len());

    program.logical_definitions.last_mut().unwrap().r#type = c("False");
    let mut changed = CheckMemo::new([0; 32], warm.receipts());
    assert_eq!(
        check_program_with_memo(&program, 1, &mut changed),
        Err(check_program(&program).unwrap_err())
    );
    assert_eq!(changed.reused, 0);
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
        name: "identity".into(),
        r#type: Term::Pi {
            domain: Box::new(c("Nat")),
            body: Box::new(c("Nat")),
        },
        value: Term::Lam {
            domain: Box::new(c("Nat")),
            body: Box::new(Term::Bound { index: 0 }),
        },
        opaque_body: false,
    };
    let mut env = CheckedLogicEnv::new(vec![definition]).unwrap();
    let eq = |a, b| {
        app(
            app(
                app(
                    Term::Constant {
                        name: "Eq".into(),
                        levels: vec![1],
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
                levels: vec![1],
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
