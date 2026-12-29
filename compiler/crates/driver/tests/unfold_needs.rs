//! A written opening keeps its call obligations. Its two occurrences
//! can give those proofs different local hole numbers.

#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn opening_matches_checked_needs_without_forgetting_their_arguments() {
    let w = Workspace::new();
    let source = r#"
logic fn choose(i: Nat, j: Nat) -> Nat needs(@(i <= j)) { i }
logic fn open_it(i: Nat, j: Nat, h: @(i <= j)) -> @(choose(i, j) === i) {
    let _eq = prove!(choose(i, j) === unfold!(choose(i, j)));
    _
}
"#;
    let check = |text: &str| {
        w.write("chosen.prvb", text);
        w.run(&[
            "check",
            "--deny-warnings",
            "--verify-incremental",
            "chosen.prvb",
        ])
    };
    for (from, to) in [
        ("h: @(i <= j)", "h: @(i <= j + 1)"),
        ("unfold!(choose(i, j))", "unfold!(choose(j, j))"),
        ("{ i }", "{ j }"),
    ] {
        let good = check(source);
        assert!(
            good.status.success(),
            "{}",
            String::from_utf8_lossy(&good.stderr)
        );
        let bad = source.replace(from, to);
        assert_ne!(bad, source);
        let rejected = check(&bad);
        let error = String::from_utf8_lossy(&rejected.stderr);
        assert_eq!(rejected.status.code(), Some(1), "{to}: {error}");
        assert!(error.contains("error[P0312]"), "{to}: {error}");
    }
    let restored = check(source);
    assert!(
        restored.status.success(),
        "{}",
        String::from_utf8_lossy(&restored.stderr)
    );
}
