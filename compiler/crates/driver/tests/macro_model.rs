//! The derive entry checks the nominal receiver against the merged Model index.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

const DECL: &str = r#"use std::macros::{Struct, Impl};
use std::logical::{Model, Snap};
macro fn measured<S: DerivedModel>(s: Struct<S>) -> Impl<S> {
    `impl S { fn n() -> usize { $(s.fields.len()) } }`
}
"#;
const SUBJECT: &str = "#[derive(measured)] struct Meters { raw: u32 }\n";
const MODEL: &str = "impl Model for Meters {
    type M = Snap<u32>;
    logic fn model(s: Snap<Self>) -> Snap<u32> { s.raw }
}\n";

#[test]
fn derived_model_tracks_replacements_and_their_removal() {
    let project = Workspace::new();
    let run = |text: &str, expected: i32, reason: &str| {
        project.write("main.prvb", text);
        let output = project.run(&["check", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{text} {err}");
        assert!(err.contains(reason), "{err}");
    };
    let plain = format!("{DECL}{SUBJECT}");
    run(&plain, 0, "");
    run(
        &plain.replace("derive(measured)", "derive(Model, measured)"),
        0,
        "",
    );
    let late = format!("{plain}{MODEL}");
    let reason = "Meters does not have the derived model";
    run(&late, 1, reason);
    run(&format!("{DECL}{MODEL}{SUBJECT}"), 1, reason);
    run(
        &late.replace("DerivedModel", "std::marker::DerivedModel"),
        1,
        reason,
    );
    run(&late.replace("$(s.fields.len())", "1usize"), 1, reason);
    run(&late.replace(": DerivedModel", ""), 0, "");
    run(&plain, 0, "");
    run(
        "struct P {}\nimpl DerivedModel for P {}",
        1,
        "`DerivedModel` is derived, not implemented",
    );
    run(
        "fn identity<T: DerivedModel>(x:T) -> T { x }",
        1,
        "requires a declaring macro subject",
    );
    run(
        "#[derive(DerivedModel)] struct P {}",
        1,
        "requires a declaring macro subject",
    );
    run(
        "trait DerivedModel {}\nstruct P {}\nimpl DerivedModel for P {}",
        0,
        "",
    );
}

#[test]
fn model_opening_preserves_the_selected_relation() {
    let project = Workspace::new();
    let run = |text: &str, expected: i32, reason: &str| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{text} {err}");
        assert!(err.contains(reason), "{err}");
    };
    let source = include_str!("../../testkit/tests/source-runs/macro-model-opening.prvb");
    run(source, 43, "");
    run(
        &source.replace(": DerivedModel", ""),
        1,
        "opening the subject's model requires `DerivedModel`",
    );
    run(
        &source.replace("unfold!($me == $other)", "unfold!(true == true)"),
        1,
        "`unfold!` opens a call",
    );
    for wrong in [
        source.replace("unfold!($me == $other)", "unfold!($me == $me)"),
        source.replace("by $law", "by same_nil()"),
    ] {
        run(
            &wrong,
            1,
            "the term does not have the expected logical type",
        );
    }
    run(source, 43, "");
}
