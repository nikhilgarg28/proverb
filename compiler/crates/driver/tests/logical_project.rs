//! A view must survive ordinary checking, term construction and replay.
//! Changing an upper bound or a trait application must invalidate it.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn checked_one_step_view() {
    let ws = Workspace::new();
    let run = |program: &str, expected: Option<&str>| {
        ws.write("main.prvb", program);
        let result = ws.run(&["elab", "main.prvb"]);
        let diag = String::from_utf8_lossy(&result.stderr);
        if let Some(code) = expected {
            assert!(
                !result.status.success() && diag.contains(code),
                "{code}: {diag}"
            );
        } else {
            assert!(result.status.success(), "{diag}");
        }
    };
    let good = include_str!("logical_project.prvb");
    run(good, None);
    run(
        &good.replace("self.projection().len()", "self.projection().len() + 1"),
        Some("P0312"),
    );
    run(&good.replace("i < x.len()", "i <= x.len()"), Some("P0312"));
    run(
        &good.replace(
            "size<X: Project<Target = List<Nat>>>",
            "size<Y: Project<Target = List<Nat>>, X: Project<Target = Y>>",
        ),
        Some("P0200"),
    );
    run(good, None);
}
