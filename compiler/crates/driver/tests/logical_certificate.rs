//! A dependency on List.length must survive declaration scheduling even
//! when a constructor asks the checker to fill a proof.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn bounded_list_proof_follows_the_payload() {
    let ws = Workspace::new();
    let program = r#"use std::logical::{List, length};
#[derive(Logical)]
pub struct Bounded<T: Logical> {
    data: List<T>,
    fits: @(length(data) <= usize::MAX),
}
pub logic fn make<T: Logical>(
    data: List<T>, h: @(length(data) <= usize::MAX),
) -> Bounded<T> {
    Bounded { fits: _, data }
}
pub logic fn bound<T: Logical>(a: Bounded<T>) -> @(length(a.data) <= usize::MAX) {
    let ok = a.fits;
    ok
}"#;
    let run = |s| {
        ws.write("main.prvb", s);
        ws.run(&["elab", "main.prvb"])
    };
    let good = run(program);
    assert!(
        good.status.success(),
        "{}",
        String::from_utf8_lossy(&good.stderr)
    );
    let other = program.replace(
        "data: List<T>, h: @(length(data)",
        "data: List<T>, other: List<T>, h: @(length(other)",
    );
    let bad = run(&other);
    let why = String::from_utf8_lossy(&bad.stderr);
    assert!(!bad.status.success() && why.contains("P0312"), "{why}");
    assert!(run(program).status.success());
}
