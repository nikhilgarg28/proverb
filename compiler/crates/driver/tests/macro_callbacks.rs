//! Exercise the driver's ordinary closure lowering across macro edits.
#[path = "common/workspace.rs"]
mod workspace;

use workspace::Workspace;

#[test]
fn derive_callbacks_follow_captures_and_method_edits() {
    let project = Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-callback.prvb");
    let check = |source: &str, failure: Option<(&str, &str)>| {
        project.write("main.prvb", source);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        if let Some((message, location)) = failure {
            assert_eq!(output.status.code(), Some(1), "{err}");
            assert!(err.contains(message) && err.contains(location), "{err}");
        } else {
            assert_eq!(output.status.code(), Some(43), "{err}");
        }
    };
    check(src, None);
    let changed = src.replace("|r| r.to", "|r| r.to.wrapping_add(1u32)");
    check(
        &changed,
        Some((
            "error[P0203]: `User` has no method `get_id`",
            "main.prvb:22:34",
        )),
    );
    check(&changed.replace("u.get_id()", "u.get_user_id()"), None);
    let captured = src
        .replace("let key =", "let enabled = true; let key =")
        .replace(
            "|r| r.to",
            "[enabled] |r| if enabled { r.to } else { 0u32 }",
        );
    check(&captured, None);
    check(
        &captured.replace("[enabled] |r|", "|r|"),
        Some((
            "error[P0209]: this closure has not captured `enabled`",
            "main.prvb:10:72",
        )),
    );
    check(
        &src.replace("|r| r.to", "|r| r.typo"),
        Some((
            "error[P0203]: `Rename` has no field `typo`",
            "main.prvb:10:51",
        )),
    );
    check(
        &src.replace(
            "map(|r| r.to)",
            "map(|r| r.to).map(|n| n.wrapping_add(0u32))",
        ),
        None,
    );
    check(src, None);
}

#[test]
fn macro_captures_keep_their_stage_through_edits() {
    let project = Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-captured-field.prvb");
    let run = |src: &str, code: i32, expected: &[&str]| {
        project.write("main.prvb", src);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(code), "{err}");
        for message in expected {
            assert!(err.contains(message), "{err}");
        }
    };
    run(src, 43, &[]);
    // Only the callback observes the field name in this revision.
    run(
        &src.replace("unwrap_or(f.name)", "unwrap_or(Name::of(\"active\"))"),
        43,
        &[],
    );
    let changed = src.replace("of(\"id\")", "of(\"key\")");
    run(
        &changed,
        1,
        &[
            "error[P0203]: `User` has no method `get_id`",
            "main.prvb:27:10",
        ],
    );
    run(&changed.replace("u.get_id()", "u.get_key()"), 43, &[]);
    run(
        &src.replace("[f] |r|", "|r|"),
        1,
        &[
            "error[P0209]: this closure has not captured `f`",
            "main.prvb:11:64",
        ],
    );
    run(
        "use std::macros::{Field, Name};\nstruct ProverbCallbackGuestTest { field: Field, name: Name }\nfn main() {}\n",
        1,
        &[
            "error[P0271]: `Field` is a compile-time marker",
            "main.prvb:2:42",
            "error[P0271]: `Name` is available while building code",
        ],
    );
    let types = include_str!("../../testkit/tests/source-runs/macro-callback-type.prvb");
    run(types, 43, &[]);
    run(
        &types.replace("[t] |_f| t", "[t] |f| if t == f.ty { t } else { f.ty }"),
        1,
        &["error[P0206]: types cannot be compared", "main.prvb:6:58"],
    );
    run(
        "use std::macros::Type;\nstruct ProverbCallbackGuestFake { slot: Type }\nfn main() {}\n",
        1,
        &[
            "error[P0271]: `Type` is a compile-time marker",
            "main.prvb:2:41",
        ],
    );
    run(
        include_str!("../../testkit/tests/source-runs/macro-callback-arguments.prvb"),
        43,
        &[],
    );
    let expressions = include_str!("../../testkit/tests/source-runs/macro-filter-expressions.prvb");
    run(expressions, 43, &[]);
    run(&expressions.replace("3u32, other,", "3u32, 4u32,"), 47, &[]);
    run(expressions, 43, &[]);
    run(
        "use std::macros::Expr;\nstruct ProverbCallbackGuestFake { slot: Expr<u32> }\nfn main() {}\n",
        1,
        &[
            "error[P0271]: `Expr` describes code for an expression",
            "main.prvb:2:41",
        ],
    );
    run(src, 43, &[]);
}

#[test]
fn filtered_fields_follow_attribute_edits() {
    let project = Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-filter-fields.prvb");
    let hidden = src.replace("u.get_score()", "u.get_internal()");
    let visible = hidden.replace("#[attr(Skip)] ", "");
    for (program, expected) in [
        (src, 43),
        (&hidden, 1),
        (&visible, 21),
        (&hidden, 1),
        (src, 43),
    ] {
        project.write("main.prvb", program);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        if expected == 1 {
            assert!(
                err.contains("error[P0203]: `User` has no method `get_internal`"),
                "{err}"
            );
            assert!(err.contains("main.prvb:25:31"), "{err}");
        }
    }
}
