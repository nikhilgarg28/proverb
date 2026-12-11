use proverb_core::proof_kernel::Term;
use proverb_resolve::{PackageSource, resolve};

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

fn elaborate(body: &str) -> (proverb_elab::Elaborated, String) {
    let source = format!("{PRELUDE} fn f(n:u32,b:bool)->u32 {{ {body} }}");
    let resolved = resolve(PackageSource::from_example(&source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    let diagnostics = elaborated.render(&resolved);
    (elaborated, diagnostics)
}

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
        let (core, diagnostics) = elaborate(body);
        if accepted {
            assert!(core.diags.is_empty(), "{body}\n{diagnostics}");
            proverb_core::check_program(&core.program).unwrap();
        } else {
            assert_eq!(core.diags.len(), 1, "{body}\n{diagnostics}");
            assert!(
                matches!(
                    core.diags[0].1.code,
                    proverb_elab::codes::PROOF_NOT_FOUND | proverb_types::codes::MISMATCH
                ),
                "the proof boundary, not an unsupported join, must reject: {body}\n{diagnostics}"
            );
        }
    }
}

fn corrupt_checks(term: &mut Term) -> usize {
    match term {
        Term::Lam { domain, body } | Term::Pi { domain, body } => {
            corrupt_checks(domain) + corrupt_checks(body)
        }
        Term::App { r#fn, arg } => corrupt_checks(r#fn) + corrupt_checks(arg),
        Term::LetE { value, body, .. } => {
            **value = Term::Constant {
                name: "True.intro".into(),
                levels: vec![],
            };
            1 + corrupt_checks(body)
        }
        _ => 0,
    }
}

#[test]
fn unused_shared_proof_checks_survive_transport_into_both_predecessors() {
    let (mut core, diagnostics) =
        elaborate("let x = if b { 7 } else { 9 }; let unused: @(x === x) = _; x");
    assert!(core.diags.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let certificate = core
        .program
        .logical_definitions
        .iter_mut()
        .find(|d| d.name == "$source postcondition f")
        .unwrap();
    assert!(
        corrupt_checks(&mut certificate.value) >= 2,
        "both real predecessors must retain the shared source proof check"
    );
    assert!(proverb_core::check_program(&core.program).is_err());
}
