//! Stored arm sequences keep typed patterns and lexical binders across
//! quotation, concatenation, edits and reloading the same program.
#[path = "common/workspace.rs"]
mod workspace;

use workspace::Workspace;

#[test]
fn match_arm_placement_rechecks_every_run() {
    let project = Workspace::new();
    let run = |text: &str, expected: i32, reason: &str| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        if !reason.is_empty() {
            assert!(err.contains(reason), "{err}");
        }
    };
    let source = include_str!("../../testkit/tests/source-runs/macro-arm-list.prvb");
    run(source, 43, "");
    run(&source.replace("if false", "if true"), 3, "");
    run(&source.replace("$choices _", "$choices $choices _"), 43, "");
    run(
        &source.replace("if false", "if 2u32"),
        1,
        "expected `bool`, found `u32`",
    );
    run(
        &source.replace("2u32 => 3u32", "true => 3u32"),
        1,
        "arm pattern does not match the scrutinee type",
    );
    run(
        &source.replace("2u32 => 3u32", "2u32 => true"),
        1,
        "the computed expression does not match its hole",
    );
    run(&source.replace("2u32 => 3u32,", ""), 41, "");
    run(&source.replace("2u32 => 3u32,", "_ => 3u32,"), 43, "");
    run(source, 43, "");

    // Without a computed local this takes the fixed-template path.
    // A dropped arm would silently execute the fallback and return zero.
    run(
        "use std::macros::Expr;
macro fn invalid(e: Expr<u32>) -> Expr<u32> { `match $e { $e _ => 0u32 }` }
fn main() -> u32 { invalid!(3u32) }",
        1,
        "expected a sequence of match arms",
    );
}
