//! The snapshot's list is available to logical calls and indices.
//! A bound still refers to the original list, with an exclusive end.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn slice_snapshot_as_list() {
    let ws = Workspace::new();
    let good = include_str!("logical_slice_view.prvb");
    let check = |source: &str| {
        ws.write("main.prvb", source);
        ws.run(&["elab", "main.prvb"])
    };
    let result = check(good);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    for (from, to) in [
        ("    s[i]", "    s[s.len()]"),
        ("n === from_snapshot", "n === from_snapshot + 1"),
        ("read_at(xs, i, _)", "read_at(xs, xs.len(), _)"),
        (
            "snap!(s).len() === s.len()",
            "snap!(s).len() === s.len() + 1",
        ),
    ] {
        let edited = good.replace(from, to);
        assert_ne!(edited, good);
        let bad = check(&edited);
        let diag = String::from_utf8_lossy(&bad.stderr);
        assert!(!bad.status.success() && diag.contains("P0312"), "{diag}");
    }
}
