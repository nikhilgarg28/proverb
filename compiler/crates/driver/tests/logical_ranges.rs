//! Reference obligations for RFC 0189. The implementation uses existing
//! logical calls so this test can run before enabling range notation.

#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn logical_intervals_require_order_and_a_bound_on_the_current_list() {
    let w = Workspace::new();
    let good = include_str!("logical_ranges.prvb");
    let check = |source: &str, label: &str| {
        w.write("selection.prvb", source);
        let result = w.run(&[
            "check",
            "--deny-warnings",
            "--verify-incremental",
            "selection.prvb",
        ]);
        let shown = String::from_utf8_lossy(&result.stderr);
        if source == good {
            assert!(result.status.success(), "{label}: {shown}");
        } else {
            assert_eq!(result.status.code(), Some(1), "{label}: {shown}");
            assert!(shown.starts_with("error[P0312]"), "{label}: {shown}");
        }
    };
    check(good, "fresh");
    check(good, "unchanged");
    for (label, from, to) in [
        (
            "missing order",
            "order: @(lo <= hi)",
            "order: @(lo <= hi + 1)",
        ),
        (
            "past the end",
            "suffix(all, length(all))",
            "suffix(all, length(all) + 1)",
        ),
        (
            "unused prefix",
            "prefix(xs, length(xs))",
            "prefix(xs, length(xs) + 1)",
        ),
        (
            "wrong receiver",
            "interval(front, 0, length(front))",
            "interval(front, 0, length(xs))",
        ),
        (
            "short width",
            "length(interval(xs, lo, hi)) + lo === hi)",
            "length(interval(xs, lo, hi)) + lo + 1 === hi)",
        ),
    ] {
        let bad = good.replace(from, to);
        assert_ne!(bad, good, "{label} did not edit the source");
        check(&bad, label);
    }
    check(good, "restored");
}
