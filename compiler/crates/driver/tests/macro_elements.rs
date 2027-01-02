//! Array fills have a fixed element type but a per-use cardinality.
#[path = "common/workspace.rs"]
mod workspace;

use workspace::Workspace;

#[test]
fn array_fills_follow_edits_and_preserve_bindings() {
    let project = Workspace::new();
    let run = |text: &str, expected: i32, messages: &[&str]| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        for s in messages {
            assert!(err.contains(s), "{err}");
        }
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-array-fill.prvb");
    run(src, 43, &[]);
    for (args, count) in [("", 2), ("3u32", 4), ("3u32, 11u32, 12u32", 8)] {
        run(
            &src.replace("3u32, 11u32", args),
            1,
            &[
                "error[P0272]",
                "main.prvb:12:18",
                &format!("expected 6 array elements, found {count}"),
            ],
        );
        run(src, 43, &[]);
    }
    let wrong = src
        .split("fn main")
        .next()
        .unwrap()
        .replace("mask | $a", "true");
    run(
        &format!("{wrong}fn main() {{}}"),
        1,
        &[
            "error[P0200]: expected `u32`, found `bool`",
            "main.prvb:7:37",
        ],
    );
    run(
        r#"use std::macros::{ConstArray, Expr};
macro fn nothing(..xs: ConstArray<Expr<u32>>) -> Expr<[u32; 0]> {
    `[$for _x in xs { }]`
}
fn main() -> u32 { let _a = nothing!(1u32); let _b = nothing!(); 43u32 }"#,
        43,
        &[],
    );
    run(
        r#"use std::macros::{ConstArray, Expr};
macro fn rows(..xs: ConstArray<Expr<u32>>) -> Expr<[[u32; 2]; 2]> {
    `[$for x in xs { [$for y in xs { $x | $y, }], }]`
}
fn main() -> u32 { let rows = rows!(3u32, 40u32); rows[0][1] }"#,
        43,
        &[],
    );
}

#[test]
fn stored_lists_check_every_entry_and_the_combined_length() {
    let project = Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-element-list.prvb");
    let run = |text: &str, expected: Option<(&str, &str, &str)>| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        if let Some((code, message, at)) = expected {
            assert_eq!(output.status.code(), Some(1), "{err}");
            assert_eq!(err.matches("error[").count(), 1, "{err}");
            for part in [code, message, at] {
                assert!(err.contains(part), "{err}");
            }
        } else {
            assert_eq!(output.status.code(), Some(43), "{err}");
        }
    };
    run(src, None);
    run(
        &src.replace("3u32, $x,", "3u32, false,"),
        Some((
            "error[P0272]",
            "element 2 of the fragment does not match the array element type",
            "main.prvb:17:13",
        )),
    );
    run(src, None);
    run(
        &src.replace("17u32, 43u32", ""),
        Some((
            "error[P0272]",
            "expected 6 array elements, found 2",
            "main.prvb:17:13",
        )),
    );
    run(src, None);
    run(
        &src.replace("3u32, $x,", "3u32, 0u32 + true,"),
        Some((
            "error[P0200]",
            "expected `u32`, found `bool`",
            "main.prvb:4:48",
        )),
    );
    run(src, None);
}

#[test]
fn result_counts_are_checked_once_and_published_per_subject() {
    let project = Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-computed-count.prvb");
    let run = |text: &str, expected: i32, messages: &[&str]| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        if expected == 1 {
            assert_eq!(err.matches("error[").count(), 1, "{err}");
        }
        for part in messages {
            assert!(err.contains(part), "{err}");
        }
    };
    run(src, 43, &[]);
    let two = src.replace("fn published()", "#[derive(keys)]\nstruct Other {}\nfn one() -> [u32; 1] { Other::keys() }\nfn published()")
        .replace("if keys[0]", "let single = one(); if single[0] == 43u32 && keys[0]");
    run(&two, 43, &[]);
    let longer = src.replace("wrapping_add(1usize)", "wrapping_add(2usize)");
    let unused_method = longer.split("fn published").next().unwrap();
    run(
        &format!("{unused_method}fn main() {{}}"),
        1,
        &[
            "error[P0272]",
            "expected 4 array elements, found 3",
            "main.prvb:15:5",
        ],
    );
    let changed = longer.replace("43u32,", "43u32, 19u32,");
    run(
        &changed,
        1,
        &[
            "error[P0200]: expected `[u32; 3]`, found `[u32; 4]`",
            "main.prvb:21:30",
        ],
    );
    run(
        &changed
            .replace("-> [u32; 3]", "-> [u32; 4]")
            .replace("{ keys[2] }", "{ keys[3] }"),
        19,
        &[],
    );
    let unused = src
        .split("#[derive(keys)]")
        .next()
        .unwrap()
        .replace("$len", "$(true)");
    run(
        &format!("{unused}fn main() {{}}"),
        1,
        &[
            "error[P0200]: expected `usize`, found `bool`",
            "main.prvb:15:36",
        ],
    );
    run(src, 43, &[]);
}
