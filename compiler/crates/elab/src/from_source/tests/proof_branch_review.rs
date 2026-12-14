const PRELUDE: &str = r#"
logic fn known(n: Nat) -> Prop { n === n }
fn learn(n: u32) -> () gives(@(known(n))) {
    rewrite known(n) => (n === n) using prove!(known(n) === unfold!(known(n)));
}
fn learn_both(n: u32) -> () gives(@(known(n) && known(n))) {
    rewrite known(n) => (n === n) using prove!(known(n) === unfold!(known(n)));
}
"#;

#[test]
fn later_branch_guards_keep_exact_captures_and_private_scope() {
    let mut failures = vec![];
    for (body, accepted) in [
        ("learn_both(x); prove(known(x)); x", true),
        (
            "if b { return x; } { if a { return x; } else {} }; prove(b === false); prove(a === false); x",
            true,
        ),
        (
            "if b { return x; } { if a { return x; } else {} }; prove(b === true); x",
            false,
        ),
        (
            "let mut flag = b; let old = flag; if flag { return x; } flag = true; prove(old === false); x",
            true,
        ),
        (
            "let mut flag = b; if flag { return x; } flag = true; prove(flag === false); x",
            false,
        ),
        (
            "if b { { learn(n); }; return x; } else {} prove(known(n)); x",
            false,
        ),
        (
            "{ if b { learn(n); } else { learn(n); } }; prove(known(n)); x",
            false,
        ),
        (
            "if b { if a { prove(x === x) by anchor; return x; } else { prove(x === x) by anchor; return x; } } prove(x === x) by anchor; x",
            true,
        ),
        (
            "if b || a { return x; } prove(b === false); prove(a === false); x",
            true,
        ),
        ("if b || a { return x; } prove(b === true); x", false),
        ("if !b { return x; } prove(b === true); x", true),
        ("{ if !b { return x; } }; prove(b === true); x", true),
        (
            "{ if b || a { return x; } }; prove(b === false); prove(a === false); x",
            true,
        ),
    ] {
        let source = format!(
            "{PRELUDE} fn f(n:u32,a:bool,b:bool)->u32 {{ let x=if a {{7u32}}else{{9u32}}; let anchor:@(x===x)=_; {body} }}"
        );
        let result = super::check_example(&source);
        if let Err(error) = &result {
            use super::c::error::Rule;
            assert_eq!(error.decl, "example::f");
            assert!(
                matches!(error.rule, Rule::ElabHole | Rule::SyntaxTerms),
                "{body}: {error:?}"
            );
        }
        if result.is_ok() != accepted {
            failures.push(format!("{body} expected {accepted}, got {result:?}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
