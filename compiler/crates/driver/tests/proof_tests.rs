//! Reference programs for RFC 0190. These are ordinary, completed functions.
//! The tests exercise the obligations a copied body would inherit. They do
//! not implement the proposed marker syntax or the comparison of two copies.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

fn package() -> Workspace {
    let w = Workspace::new();
    w.write("Proverb.toml", "[package]\nname = \"laws\"\n");
    std::fs::create_dir(w.0.join("src")).unwrap();
    w
}

fn check(w: &Workspace, source: &str, failure: Option<(&str, &str)>) {
    w.write("src/lib.prvb", source);
    let result = w.run(&["check", "--lib", "--verify-incremental", "--deny-warnings"]);
    let shown = String::from_utf8_lossy(&result.stderr);
    if let Some((code, site)) = failure {
        assert_eq!(result.status.code(), Some(1), "{shown}");
        assert!(
            shown.contains(&format!("error[{code}]")) && shown.contains(site),
            "{shown}"
        );
    } else {
        assert!(result.status.success(), "{shown}");
    }
}

#[test]
fn read_after_write_needs_both_contracts_even_when_the_bodies_are_correct() {
    let w = package();
    let source = include_str!("proof_tests.prvb");
    let claim = Some(("P0312", "prove!(y === x)"));
    check(&w, source, None);
    for post in ["final!(dst) === x", "r === src"] {
        // Weaken the declaration and its restatement together. The
        // operations alone still verify. Only the client catches the loss.
        assert_eq!(source.matches(post).count(), 2);
        let weakened = source.replace(post, "true");
        let (only_operations, _) = weakened.split_once("    fn read_back").unwrap();
        check(&w, &format!("{only_operations}}}\n"), None);
        check(&w, &weakened, claim);
        check(&w, source, None);
    }
    let stale = source.replace("let y #", "dst = 0;\n        let y #");
    check(&w, &stale, claim);
    // Changing the write alone must fail at the implementation.
    let broken = source.replace("dst = x;", "dst = 0;");
    check(&w, &broken, Some(("P0312", "fn set(dst:")));
    check(&w, source, None);
}

#[test]
fn a_private_proof_establishes_a_fact_for_the_next_statement() {
    let w = package();
    let source = include_str!("proof_claim.prvb");
    check(&w, source, None);
    let missing = source.replace("fn make(", "fn another(");
    check(&w, &missing, Some(("P0100", "make(model!(x))")));
    let claim = "prove!(Mark(model!(x)))";
    let first = source.find(claim).unwrap();
    let second = source.rfind(claim).unwrap();
    assert!(first < second);
    let mut omitted = source.to_owned();
    omitted.replace_range(first..second, "");
    check(&w, &omitted, Some(("P0312", "prove!(Mark(model!(x)));")));
    check(&w, source, None);
}
