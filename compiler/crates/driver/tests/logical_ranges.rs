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

// Compare equal increments so the size of the fixed library cancels
// out. A rewrite copying the previous selection into both its receiver
// and a premise can pass all the semantic checks above.
#[test]
fn named_prefixes_keep_one_copy_of_each_selection() {
    let w = Workspace::new();
    let (library, _) = include_str!("logical_ranges.prvb")
        .split_once("// xs[lo..hi]")
        .unwrap();
    let size = |depth| {
        let mut source = format!("{library}pub logic fn run(x: List<Nat>) -> List<Nat> {{\n");
        let mut previous = String::from("x");
        for i in 0..depth {
            source.push_str(&format!("let x{i} = prefix({previous}, 0);\n"));
            previous = format!("x{i}");
        }
        source.push_str(&format!("{previous} }}\n"));
        w.write("nested.prvb", source);
        let result = w.run(&["elab", "--core", "nested.prvb"]);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        result.stdout.len()
    };
    let [a, b, c] = [4, 8, 12].map(size);
    // Allow changes in printed identifier width. Duplicating the
    // preceding expression costs a factor of 16 in four more calls.
    assert!(a < b && b < c && c - b <= 2 * (b - a), "{a}, {b}, {c}");
}
