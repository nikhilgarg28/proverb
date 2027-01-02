#[path = "common/runs.rs"]
mod runs;
#[path = "common/workspace.rs"]
mod workspace;

#[test]
fn every_returned_proof_is_checked() {
    let source = r#"
#[attr(Erase)]
fn laws() -> (a: @(true), b: @(true), c: @(true)) {
    (_, _, _)
}
fn main() {}
"#;
    let w = workspace::Workspace::new();
    w.write("main.prvb", source);
    let out = w.run(&["check", "main.prvb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    for name in ["a", "b", "c"] {
        let bad = source.replace(&format!("{name}: @(true)"), &format!("{name}: @(false)"));
        runs::refused(&bad, "P0312", "(_, _, _)");
    }
}
