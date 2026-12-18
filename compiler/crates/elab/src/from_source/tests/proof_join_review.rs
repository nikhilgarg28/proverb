const PRELUDE: &str = r#"
logic fn model(n: Nat) -> Nat { n }
logic fn known(n: Nat) -> Prop { n === n }
fn keep(n: u32) -> (r: u32) gives(@(r === model(n))) {
    rewrite model(n) => (n) using prove!(model(n) === unfold!(model(n))); n
}
fn learn(n: u32) -> () gives(@(known(n))) {
    rewrite known(n) => (n === n) using prove!(known(n) === unfold!(known(n)));
}
"#;

#[test]
fn joined_proofs_keep_their_lexical_owner_and_captured_version() {
    for (body, accepted) in [
        (
            "let mut x = 0u32; { learn(n); let h: @(known(n)) = _; x = if b { 7 } else { 9 }; prove(known(n)) by h; }; x",
            true,
        ),
        (
            "let mut x = 0u32; { learn(n); let h: @(known(n)) = _; x = if b { 7 } else { 9 }; prove(known(n)) by h; }; prove(known(n)); x",
            false,
        ),
        (
            "let mut x = 0u32; { learn(n); prove(known(n)); x = if b { 7 } else { 9 }; }; prove(known(n)); x",
            false,
        ),
        (
            "let x = if b { learn(n); prove(known(n)); 7 } else { learn(n); prove(known(n)); 7 }; prove(known(n)); x",
            false,
        ),
        (
            "let x = if b { 7u32 } else { 9u32 }; let old = x; let h: @(x === old) = _; let replacement = keep(13); prove(old === old) by h; replacement",
            true,
        ),
        (
            "let x = if b { 7u32 } else { 9u32 }; let old = x; let h: @(x === old) = _; let replacement = keep(13); prove(replacement === old) by h; replacement",
            false,
        ),
        (
            "let x = if b { 7u32 } else { 9u32 }; let old = x; let h: @(x === old) = _; let x = keep(13); prove(old === old) by h; x",
            true,
        ),
        (
            "let x = if b { 7u32 } else { 9u32 }; let old = x; let h: @(x === old) = _; let x = keep(13); prove(x === old) by h; x",
            false,
        ),
        (
            "let x = if b { 7 } else { 9 }; let h: @(x === 7) = _; x",
            false,
        ),
    ] {
        let source = format!("{PRELUDE} fn f(n:u32,b:bool)->u32 {{ {body} }}");
        let result = super::check_example(&source);
        if let Err(error) = &result {
            use super::c::error::Rule;
            assert_eq!(error.decl, "example::f");
            assert!(
                matches!(error.rule, Rule::ElabHole | Rule::SyntaxTerms),
                "{body}: {error:?}"
            );
        }
        assert_eq!(result.is_ok(), accepted, "{body}: {result:?}");
    }
}

#[test]
fn unused_shared_proof_is_checked_at_the_join() {
    use super::c::{self, Stmt};
    let source = format!(
        "{PRELUDE} fn f(n:u32,b:bool)->u32 {{
        let x = if b {{ 7 }} else {{ 9 }};
        let unused: @(x === x) = _;
        x
    }}"
    );
    let (mut st, mut program) = super::checked_example(&source).unwrap();
    c::check::check_program(&mut st, &program).unwrap();
    // Both predecessors now share a single continuation. Corrupt the
    // otherwise unused proof there and check that the kernel rejects it.
    let (_, body) = program.bodies.find_mut(|(x, _)| x == "example::f").unwrap();
    let mut stmt = body;
    let mut joined = false;
    loop {
        match stmt {
            Stmt::Var { rest, .. } | Stmt::Assign { rest, .. } => stmt = rest,
            Stmt::Join { body, .. } => {
                joined = true;
                stmt = body;
            }
            Stmt::LetE { x, value, .. } if x == "unused" => {
                assert!(joined);
                *value = c::tree::id(&mut st, &c::tree::c("True.intro", &[]));
                break;
            }
            other => panic!("missing shared evidence in {other:?}"),
        }
    }
    assert!(c::check::check_program(&mut st, &program).is_err());
}
