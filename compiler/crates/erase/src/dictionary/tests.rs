use super::*;

fn redeclaration(second: c::Ty, end_first: bool) -> (c::Program, c::FnDecl) {
    let mut body = vec![c::Stmt::Var("x".into(), c::Ty::Param("T".into()))];
    if end_first {
        body.push(c::Stmt::End("x".into()));
    }
    body.extend([
        c::Stmt::Var("x".into(), second),
        c::Stmt::End("x".into()),
        c::Stmt::Ret(c::Operand::Unit, vec![]),
    ]);
    let f = c::FnDecl {
        trusted: None,
        intrinsic: None,
        permission_step: false,
        deed_contract: None,
        name: "reuse".into(),
        linkage: Default::default(),
        params: vec![],
        lparams: vec![],
        needs: vec![],
        needs_p: vec![],
        ret: c::Ty::Unit,
        gives: vec![],
        gives_p: vec![],
        typed_postcondition: None,
        body: Some(c::Stmt::Block(body)),
        lresults: vec![],
        ret_mode: c::Mode::Val,
    };
    let program: c::Program = serde_json::from_value(serde_json::json!({
        "structs": [], "enums": [], "perms": [], "fns": [],
        "generics": {"functions": [{
            "parameters": [{"name":"T"}, {"name":"U"}], "definition":f
        }]}
    }))
    .unwrap();
    (program, f)
}

#[test]
fn dictionary_slot_reuse_requires_disjoint_lifetimes_and_exact_types() {
    let identity = runtime::Identity::Function("reuse".into());
    let (program, function) = redeclaration(c::Ty::Param("T".into()), true);
    c::check_program(&program).unwrap();
    let plan = Plan::new(&program, identity.clone(), function, "$result".into()).unwrap();
    assert_eq!(plan.slots.iter().filter(|(n, _)| n == "x").count(), 1);

    // Different source parameters remain distinct even when an instance gives
    // both the same representation. This input is valid core but the current
    // dictionary compiler needs separate identities for its storage slots.
    let (program, function) = redeclaration(c::Ty::Param("U".into()), true);
    c::check_program(&program).unwrap();
    let error = Plan::new(&program, identity, function, "$result".into())
        .err()
        .expect("different core types must not share a dictionary slot");
    assert!(error.message.contains("different types"), "{error}");

    // Physical reuse never bypasses admission of the original core body.
    let (program, _) = redeclaration(c::Ty::Param("T".into()), false);
    assert!(c::check_program(&program).is_err());
}

#[test]
fn an_erased_key_alone_does_not_need_a_runtime_adapter() {
    let fixture = c::Fixture::from_json(include_str!(
        "../../../../../litmus-core/a-runtime-permission-contract-preserves-the-declared-logical-key.accept.json"
    ))
    .unwrap();
    let checked = Checked::new(&fixture.program).unwrap();
    let runtime = compile(&checked, 1).unwrap();
    // The entry and its ordinary callee are the only runtime bodies.
    assert_eq!(runtime.functions.len(), 2);
}
