//! RFC 0182 baseline. Ordinary free lemmas must still require every
//! premise that a client will need when calling them as methods.

#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn proof_calls_preserve_strictness_intermediate_arguments_and_snapshots() {
    let workspace = Workspace::new();
    let good = include_str!("proof_method_calls.prvb");
    let check = |source: &str| {
        workspace.write("bounds.prvb", source);
        workspace.run(&["check", "--deny-warnings", "bounds.prvb"])
    };
    let result = check(good);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );

    for (change, expected, source) in [
        // A second occurrence of a duplicate key cannot be a lower bound.
        (
            "weak left comparison",
            "P0312",
            good.replace(
                "small: @(read_at(xs, i, _) < key)",
                "small: @(read_at(xs, i, _) <= key)",
            ),
        ),
        (
            "unrelated intermediate positions",
            "P0312",
            good.replace(", same: @(c === b)", ""),
        ),
        (
            "use after replacement",
            "P0200",
            good.replace("    let before = snap!(x);\n", "")
                .replace("y === u32::model(before)", "y === x"),
        ),
    ] {
        let result = check(&source);
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(
            !result.status.success() && error.starts_with(&format!("error[{expected}]")),
            "{change}: {error}"
        );
    }
}
