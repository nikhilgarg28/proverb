use proverb_resolve::{PackageSource, resolve};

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
        let resolved = resolve(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let core = proverb_elab::elaborate(&resolved, &checked, 1);
        let diagnostics = core.render(&resolved);
        if accepted {
            if !core.diags.is_empty() {
                failures.push(format!("{body}\n{diagnostics}"));
                continue;
            }
            assert!(
                core.program
                    .fns
                    .iter()
                    .find(|f| f.name == "f")
                    .is_some_and(|f| f.typed_postcondition.is_some()),
                "the review must exercise the typed controller"
            );
            proverb_core::check_program(&core.program).unwrap();
        } else {
            assert_eq!(core.diags.len(), 1, "{body}\n{diagnostics}");
            assert!(
                matches!(
                    core.diags[0].1.code,
                    proverb_elab::codes::PROOF_NOT_FOUND | proverb_types::codes::MISMATCH
                ),
                "the proof boundary must reject: {body}\n{diagnostics}"
            );
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
