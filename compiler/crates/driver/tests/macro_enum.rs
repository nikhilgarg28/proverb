//! Enum descriptors expose variant names in declaration order.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn enum_entry_names_follow_declaration_edits() {
    let project = Workspace::new();
    let run = |text: &str, expected: i32, reason: &str| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            output.status.code(),
            Some(expected),
            "{reason} {text} {err}"
        );
        assert!(err.contains(reason), "{err}");
    };
    let source = include_str!("../../testkit/tests/source-runs/macro-enum-entries.prvb");
    run(source, 43, "");
    run(&source.replace("43u32", "19u32"), 19, "");
    run(
        &source.replace("Circle(u32)", "Disk(u32)"),
        1,
        "has no function `has_Circle`",
    );
    run(&source.replace("Circle", "Disk"), 43, "");
    run(
        &source.replace("s.variants", "s.fields"),
        1,
        "has no field `fields`",
    );
    run(
        &source.replace(
            "enum Shape { Point, Circle(u32), Rect(u32, u32) }",
            "struct Shape { x: u32 }",
        ),
        1,
        "is derived for an enum",
    );
    run(source, 43, "");
}

#[test]
fn variant_payload_arity_is_an_observation() {
    let project = Workspace::new();
    let source = include_str!("../../testkit/tests/source-runs/macro-variant-width.prvb");
    let run = |text: &str, expected: i32| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        assert_eq!(
            output.status.code(),
            Some(expected),
            "{text} {}",
            String::from_utf8_lossy(&output.stderr)
        );
    };
    run(source, 43);
    // Same names and variant count. Only the payload changed.
    run(&source.replace("Rect(u32, u32)", "Rect(u32)"), 9);
    run(
        &source.replace("Rect(u32, u32), Dot", "Rect(u32, u32), Dot(u32)"),
        9,
    );
    run(source, 43);
}

#[test]
fn bound_patterns_must_cover_the_actual_enum() {
    let project = Workspace::new();
    let source = include_str!("../../testkit/tests/source-runs/macro-variant-match.prvb");
    let run = |text: &str, expected: i32, reason: &str| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{text} {err}");
        assert!(err.contains(reason), "{err}");
    };
    run(source, 43, "");
    run(
        &source.replace("Dot, Circle(u32)", "Circle(u32), Dot"),
        43,
        "",
    );
    run(&source.replace("=> 1usize", "=> 2usize"), 9, "");
    run(
        &source.replace("$(b.pat)", "$v"),
        1,
        "expected a variant pattern",
    );
    run(
        &source.replace("$(b.pat) => 0usize,", ""),
        1,
        "generated match does not cover every variant",
    );
    run(
        &source.replace("$(b.pat) => 0usize", "$(b.pat) if true => 0usize"),
        1,
        "generated match does not cover every variant",
    );
    run(
        &source.replace(
            "$(b.pat) => 0usize,",
            "$(b.pat) => 0usize, $(b.pat) => 2usize,",
        ),
        1,
        "duplicate unguarded variant pattern",
    );
    run(source, 43, "");
}

#[test]
fn payload_reads_require_the_same_binding_and_type() {
    let project = Workspace::new();
    let source = include_str!("../../testkit/tests/source-runs/macro-variant-payload.prvb");
    let run = |text: &str, expected: i32, reason: &str| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{text} {err}");
        assert!(err.contains(reason), "{err}");
    };
    run(source, 43, "");
    run(
        &source.replace("get(1usize)", "get(0usize)"),
        1,
        "variant payload has a different type",
    );
    run(
        &source.replace("b.fields", "v.bind().fields"),
        1,
        "variant payload is outside the scope",
    );
    run(&source.replace("get(1usize)", "get(2usize)"), 2, "");
    run(
        &source
            .replace("Tag(bool, u32)", "Tag(u32, u32)")
            .replace("false,", "8u32,")
            .replace("get(1usize)", "get(0usize)"),
        9,
        "",
    );
    run(source, 43, "");
}

#[test]
fn structural_equality_scales_to_large_payload_enums() {
    let project = Workspace::new();
    let cases = (0..100)
        .map(|i| format!("V{i}(u32)"))
        .collect::<Vec<_>>()
        .join(", ");
    project.write(
        "main.prvb",
        &format!(
            r#"
use std::logical::{{PartialEquiv, Equiv}};
#[derive(Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Structural)]
enum E {{ {cases} }}
fn main() -> u32 {{
    if E::V99(1u32) == E::V99(1u32) && E::V99(1u32) != E::V99(2u32)
        && E::V0(1u32) != E::V99(1u32) {{ 43u32 }} else {{ 0u32 }}
}}
"#
        ),
    );
    let output = project.run(&["run", "--threads", "1", "main.prvb"]);
    assert_eq!(
        output.status.code(),
        Some(43),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn a_nested_match_takes_the_result_type_of_the_arm_it_fills() {
    let project = Workspace::new();
    let source = r#"
use std::macros::{Enum, Impl, Arms, Var};
macro fn same<S>(e: Enum<S>) -> Impl<S> {
    let other: Var<S> = Var::new("other");
    let mut cases: Arms = ``;
    for v in e.variants {
        let a = v.bind();
        let b = v.bind();
        let rhs: Arms = `$(b.pat) => true, _ => false,`;
        cases += `$(a.pat) => match &$other { $rhs },`;
    }
    `impl S { fn same(&self, $other: &Self) -> bool { match self { $cases } } }`
}
#[derive(same)]
enum E { A, B(u32) }
fn main() -> u32 {
    let x = E::B(7u32);
    let y = E::A;
    if x.same(&x) && !x.same(&y) { 43u32 } else { 0u32 }
}
"#;
    project.write("main.prvb", source);
    let output = project.run(&["run", "--threads", "1", "main.prvb"]);
    assert_eq!(
        output.status.code(),
        Some(43),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );

    let mismatched = source.replace("true, _ => false", "1u32, _ => 0u32");
    project.write("main.prvb", &mismatched);
    let bad = project.run(&["run", "--threads", "1", "main.prvb"]);
    let err = String::from_utf8_lossy(&bad.stderr);
    assert_eq!(bad.status.code(), Some(1), "{err}");
    assert!(
        err.contains("the computed expression does not match its hole"),
        "{err}"
    );
}
