use proverb_core::source_fact_scope::{self, Code};
use proverb_core::*;
use serde_json::json;

fn copy(n: &str) -> Operand {
    Operand::Copy(Place::Loc(n.into()))
}
fn v(n: &str) -> Term {
    Term::Var(n.into())
}
fn eq(a: Term, b: Term) -> Term {
    Term::App(
        Box::new(Term::App(Box::new(Term::Const("eq".into())), Box::new(a))),
        Box::new(b),
    )
}
fn leaf(s: Stmt) -> Code {
    Code::Leaf(s)
}
fn ret() -> Code {
    leaf(Stmt::Ret(Operand::Unit, vec![]))
}
fn prove(t: Term) -> Code {
    leaf(Stmt::Prove(t))
}
fn scope(id: u32, code: Code) -> Code {
    Code::Scope(id, Box::new(code))
}
fn block(code: Vec<Code>) -> Code {
    Code::Block(code)
}
fn branch(test: Operand, yes: Code, no: Code) -> Code {
    Code::Ite(test, Box::new(yes), Box::new(no))
}
fn program(code: &Code, gives: Vec<Term>, result: Ty) -> Program {
    serde_json::from_value(json!({"structs":[],"enums":[],"perms":[],"fns":[
        {"name":"keep","params":[{"name":"n","mode":"Val","ty":{"Int":32}}],"lparams":[],"needs":[],"needs_p":[],"ret":{"Int":32},"gives":[],"gives_p":[eq(v("result"),v("n"))],"body":Stmt::Ret(copy("n"),vec![])},
        {"name":"test","params":[{"name":"n","mode":"Val","ty":{"Int":32}},{"name":"c","mode":"Val","ty":"Bool"},{"name":"b","mode":"Val","ty":"Bool"}],"lparams":[],"needs":[],"needs_p":[],"ret":result,"gives":[],"gives_p":gives,"body":code.erase()}
    ]})).unwrap()
}
fn check(code: Code, expected: bool) {
    let p = program(&code, vec![], Ty::Unit);
    let actual = source_fact_scope::check(&p, "test", &code);
    assert_eq!(actual.is_ok(), expected, "{actual:?}\n{code:?}");
}
fn declare() -> Code {
    leaf(Stmt::Var("x".into(), Ty::Int(32)))
}
fn learn() -> Code {
    leaf(Stmt::Assign(
        Place::Loc("x".into()),
        RVal::Call("keep".into(), vec![Arg::Val(copy("n"))], vec![], vec![]),
    ))
}
fn assertion() -> Code {
    leaf(Stmt::Assert(copy("c")))
}

#[test]
fn scope_receipts_ignore_locations_but_recheck_changed_fact_lifetimes() {
    use proverb_core::check_memo::CheckMemo;
    use source_fact_scope::{Declaration, ScopedFunction, check_program_with_memo};

    let relation = eq(v("x"), v("n"));
    let overlay = |binding, location| {
        block(vec![
            declare(),
            binding,
            Code::Located(location, Box::new(prove(relation.clone()))),
            ret(),
        ])
    };
    let before = overlay(learn(), 17);
    let moved = overlay(learn(), 39);
    let after = overlay(scope(1, learn()), 61);
    assert_eq!(before.erase(), after.erase());
    let program = program(&before, vec![], Ty::Unit);
    let source = |name: &str, code| ScopedFunction {
        declaration: Declaration::Ordinary(1),
        diagnostic_name: name.into(),
        code,
    };
    let mut memo = CheckMemo::new([0; 32], vec![]);
    check_program_with_memo(&program, &[source("test", before)], 1, &mut memo).unwrap();
    let mut warm = CheckMemo::new([0; 32], memo.receipts());
    check_program_with_memo(&program, &[source("moved-test", moved)], 1, &mut warm).unwrap();
    assert_eq!(warm.reused, 2);
    let mut changed = CheckMemo::new([0; 32], warm.receipts());
    let error = check_program_with_memo(&program, &[source("moved-test", after)], 1, &mut changed)
        .unwrap_err();
    assert!(
        error.contains("moved-test: source site 61: cannot prove"),
        "{error}"
    );
}

#[test]
fn call_guarantees_and_proved_facts_have_source_scope() {
    let relation = eq(v("x"), v("n"));
    let leaked = block(vec![
        declare(),
        scope(1, learn()),
        prove(relation.clone()),
        ret(),
    ]);
    check_program(&program(&leaked, vec![], Ty::Unit)).unwrap();
    check(leaked, false);
    check(
        block(vec![
            declare(),
            learn(),
            scope(1, prove(relation.clone())),
            prove(relation.clone()),
            ret(),
        ]),
        true,
    );
    check(
        block(vec![
            declare(),
            scope(1, block(vec![learn(), prove(relation.clone())])),
            prove(relation.clone()),
            ret(),
        ]),
        false,
    );
    check(
        block(vec![
            declare(),
            learn(),
            scope(
                1,
                block(vec![prove(relation.clone()), prove(relation.clone())]),
            ),
            prove(relation),
            ret(),
        ]),
        true,
    );
    for inner_return in [false, true] {
        let code = if inner_return {
            block(vec![
                declare(),
                scope(1, block(vec![learn(), leaf(Stmt::Ret(copy("x"), vec![]))])),
            ])
        } else {
            block(vec![
                declare(),
                scope(1, learn()),
                leaf(Stmt::Ret(copy("x"), vec![])),
            ])
        };
        let p = program(&code, vec![eq(v("result"), v("n"))], Ty::Int(32));
        assert_eq!(
            source_fact_scope::check(&p, "test", &code).is_ok(),
            inner_return
        );
    }
}

#[test]
fn source_guards_and_assertion_guarantees_are_distinct() {
    check(
        block(vec![scope(1, assertion()), prove(v("c")), ret()]),
        false,
    );
    check(
        block(vec![
            scope(1, block(vec![assertion(), prove(v("c"))])),
            ret(),
        ]),
        true,
    );
    check(
        block(vec![
            scope(1, branch(copy("c"), leaf(Stmt::Skip), leaf(Stmt::Abort))),
            prove(v("c")),
            ret(),
        ]),
        true,
    );
    check(
        block(vec![
            branch(copy("b"), scope(1, assertion()), scope(2, assertion())),
            prove(v("c")),
            ret(),
        ]),
        false,
    );
    check(
        block(vec![
            branch(copy("b"), assertion(), assertion()),
            prove(v("c")),
            ret(),
        ]),
        true,
    );
    check(
        block(vec![
            assertion(),
            branch(copy("b"), scope(1, prove(v("c"))), scope(2, prove(v("c")))),
            prove(v("c")),
            ret(),
        ]),
        true,
    );
}

#[test]
fn transfers_unwind_only_exited_source_scopes() {
    let looped = |body| Code::Loop("L".into(), Box::new(scope(1, body)));
    check(
        block(vec![
            looped(block(vec![assertion(), leaf(Stmt::Brk("L".into()))])),
            prove(v("c")),
            ret(),
        ]),
        false,
    );
    check(
        block(vec![
            assertion(),
            looped(leaf(Stmt::Brk("L".into()))),
            prove(v("c")),
            ret(),
        ]),
        true,
    );
    check(
        block(vec![
            looped(branch(
                copy("b"),
                block(vec![assertion(), leaf(Stmt::Cont("L".into()))]),
                leaf(Stmt::Brk("L".into())),
            )),
            ret(),
        ]),
        true,
    );
    let nested = Code::Loop(
        "Outer".into(),
        Box::new(scope(
            1,
            Code::Loop(
                "Inner".into(),
                Box::new(scope(
                    2,
                    block(vec![assertion(), leaf(Stmt::Brk("Outer".into()))]),
                )),
            ),
        )),
    );
    check(block(vec![nested, prove(v("c")), ret()]), false);
}

#[test]
fn malformed_source_overlays_never_bypass_body_checking() {
    check(scope(1, scope(1, ret())), false);
    check(scope(0, ret()), false);
    check(block(vec![ret(), prove(Term::Bool(false))]), false);
    let code = ret();
    let p = program(&code, vec![], Ty::Unit);
    assert!(source_fact_scope::check(&p, "test", &leaf(Stmt::Abort)).is_err());
    assert!(
        source_fact_scope::check(
            &p,
            "test",
            &leaf(Stmt::Block(vec![Stmt::Ret(Operand::Unit, vec![])]))
        )
        .is_err()
    );
    assert!(source_fact_scope::check(&p, "missing", &code).is_err());
    for depth in 1..25 {
        let mut inner = assertion();
        for id in 1..=depth {
            inner = scope(id, inner);
        }
        check(block(vec![inner, prove(v("c")), ret()]), false);
    }
}

#[test]
fn typed_certificates_require_the_typed_source_policy() {
    use proverb_core::proof_kernel::Term as P;
    let c = |name: &str| P::Constant {
        name: name.into(),
        levels: vec![],
    };
    let lam = |domain: P, body: P| P::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    };
    let code = ret();
    let mut p = program(&code, vec![], Ty::Unit);
    p.fns[1].typed_postcondition = Some(TypedPostcondition {
        entry_range_parameters: vec![],
        entry_range_fields: vec![],
        requirement: None,
        models: vec![],
        evidence: vec![],
        proof_arguments: None,
        condition: lam(
            c("Nat"),
            lam(
                c("Bool"),
                lam(
                    c("Bool"),
                    lam(
                        P::Constant {
                            name: "PUnit".into(),
                            levels: vec![1],
                        },
                        c("True"),
                    ),
                ),
            ),
        ),
        proof: lam(c("Nat"), lam(c("Bool"), lam(c("Bool"), c("True.intro")))),
    });
    check_program(&p).unwrap();
    assert!(
        source_fact_scope::check(&p, "test", &code)
            .unwrap_err()
            .contains("typed certificates require")
    );
}

#[test]
fn root_only_scope_elision_never_hides_inner_or_unreachable_proofs() {
    for code in [
        scope(1, ret()),
        block(vec![scope(1, block(vec![declare(), learn(), ret()]))]),
    ] {
        assert!(code.root_scope_is_redundant());
        let p = program(&code, vec![], Ty::Unit);
        assert_eq!(
            check_program(&p).is_ok(),
            source_fact_scope::check(&p, "test", &code).is_ok()
        );
    }
    for code in [
        scope(1, scope(2, ret())),
        scope(1, block(vec![ret(), prove(Term::Const("false".into()))])),
        scope(1, Code::Located(3, Box::new(ret()))),
        block(vec![scope(1, leaf(Stmt::Skip)), ret()]),
    ] {
        assert!(!code.root_scope_is_redundant());
    }
}
