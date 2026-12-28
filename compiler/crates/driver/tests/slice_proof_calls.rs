//! RFC 0181 baseline. Exercise the existing language without injecting
//! lemmas into std or making snapshot methods available to the caller.

#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn local_range_lemmas_check_both_offsets_and_the_end_of_the_range() {
    let workspace = Workspace::new();
    let good = include_str!("slice_proof_calls.prvb");
    let check = |source: &str| {
        workspace.write("page.prvb", source);
        workspace.run(&["check", "--deny-warnings", "page.prvb"])
    };
    let result = check(good);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );

    // Pin the index explicitly when weakening the bound. Otherwise the
    // matcher rejects the argument before trying the actual obligation.
    let explicit = good.replace(
        "at(same, inside)",
        "at<Nat, a, 0, b, 0, n, i>(same, inside)",
    );
    let result = check(&explicit);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );

    for (change, source) in [
        (
            "wrong intermediate offset",
            good.replace("bc: @(RangeEq(b, 0,", "bc: @(RangeEq(b, 1,"),
        ),
        (
            "gap in the destination",
            good.replace(
                "next: @(RangeEq(a, m, b, m,",
                "next: @(RangeEq(a, m, b, m + 1,",
            ),
        ),
        (
            "one past the range",
            explicit.replace("inside: @(i < n)", "inside: @(i <= n)"),
        ),
        (
            "one past the slice",
            good.replace("bound: @(i < length", "bound: @(i <= length"),
        ),
    ] {
        let result = check(&source);
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(
            !result.status.success() && error.starts_with("error[P0312]"),
            "{change}: {error}"
        );
    }
}
