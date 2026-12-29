//! RFC 0088. Keep the explicit calls as a reference for inferred forms.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn proof_arguments_preserve_order_scope_and_versions() {
    let w = Workspace::new();
    let source = include_str!("proof_arguments.prvb");
    w.write("proof.prvb", source);
    let good = w.run(&["check", "--deny-warnings", "proof.prvb"]);
    assert!(
        good.status.success(),
        "{}",
        String::from_utf8_lossy(&good.stderr)
    );

    for (before, after, expected) in [
        ("-> @(b === a)", "-> @(a === b)", "P0312"),
        ("_h: @(a == b)", "_h: @(a == a)", "P0312"),
        (
            "let copy # (h) = same(original);",
            "let mut copy # (h) = same(original);\n    copy = 0u32;",
            "P0200",
        ),
        ("left == right {", "left != right {", "P0200"),
        ("prove!(0 === 0) by sym", "prove!(0 === 1) by sym", "P0200"),
        (
            "    exact<Nat>(p.same)",
            "    exact<Nat>(_other.same)",
            "P0312",
        ),
        (
            "= exact<Nat>(p.same);",
            "= exact<Nat>(_other.same);",
            "P0200",
        ),
        ("exact<Nat, a, b>({ h })", "exact(_)", "P0281"),
        (
            "None => {}",
            "None => { prove!(out[0] === byte); }",
            "P0312",
        ),
        ("out[0] = byte;", "out[0] = 0;", "P0200"),
        (
            "let _eq: @(byte === out[0])",
            "out[0] = 0;\n                let _eq: @(byte === out[0])",
            "P0200",
        ),
        (
            "let _direct: @(byte === out[0])",
            "out[0] = 0;\n                let _direct: @(byte === out[0])",
            "P0200",
        ),
    ] {
        assert_eq!(source.matches(before).count(), 1, "{before}");
        w.write("proof.prvb", source.replace(before, after));
        let out = w.run(&["check", "--verify-incremental", "proof.prvb"]);
        let diagnostic = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && diagnostic.contains(&format!("error[{expected}]")),
            "{after}: {diagnostic}"
        );
    }
    // Return to the original file in the same cache after rejected edits.
    w.write("proof.prvb", source);
    let restored = w.run(&[
        "check",
        "--deny-warnings",
        "--verify-incremental",
        "proof.prvb",
    ]);
    assert!(
        restored.status.success(),
        "{}",
        String::from_utf8_lossy(&restored.stderr)
    );
}

#[test]
fn a_block_exports_its_claim_but_not_its_bindings() {
    let w = Workspace::new();
    let source = include_str!("proof_claims.prvb");
    let check = |text: &str, expected: Option<&str>| {
        w.write("claims.prvb", text);
        let out = w.run(&[
            "check",
            "--verify-incremental",
            "--deny-warnings",
            "claims.prvb",
        ]);
        let diagnostic = String::from_utf8_lossy(&out.stderr);
        if let Some(code) = expected {
            assert!(
                !out.status.success() && diagnostic.contains(&format!("error[{code}]")),
                "{diagnostic}"
            );
        } else {
            assert!(out.status.success(), "{diagnostic}");
        }
    };
    check(source, None);
    for (from, to, code) in [
        ("_h: @(a == b)", "_h: @(a == a)", "P0312"),
        ("prove!(a == b) by h", "prove!(_) by h", "P0281"),
        (
            "with_evidence(a: Nat, b: Nat, h: @(a == b))",
            "with_evidence(a: Nat, b: Nat, h: @(a == a))",
            "P0200",
        ),
        (
            "let q: @(a == b) = h;",
            "let a = b; let q: @(a == a) = _;",
            "P0281",
        ),
        (
            "            prove!(a == b)",
            "            prove!(a == b);",
            "P0200",
        ),
    ] {
        assert_eq!(source.matches(from).count(), 1, "{from}");
        check(&source.replace(from, to), Some(code));
    }
    check(source, None);
}
