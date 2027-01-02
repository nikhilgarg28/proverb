//! Field openings are local to one quote. A closed result can be reused.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn field_expressions_hide_the_field_index() {
    let project = Workspace::new();
    let run = |text: &str, expected: i32, reason: &str| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{text} {err}");
        assert!(err.contains(reason), "{err}");
    };
    let source = include_str!("../../testkit/tests/source-runs/macro-field-expression.prvb");
    run(source, 43, "");
    run(
        &source.replace("let part:", "let hidden: Expr = `$me.$x`; let part:"),
        1,
        "which is in scope only inside the block",
    );
    run(
        &source
            .replace(
                "let part:",
                "let y: Some<|T: PartialEq| -> FieldOf<S, T>> = field.require(); let part:",
            )
            .replace("&$other.$x", "&$other.$y"),
        1,
        "expected `field type of x`, found `field type of y`",
    );
    run(&source.replace("&$other.$x", "&$me.$x"), 9, "");
    run(source, 43, "");
}

#[test]
fn computed_propositions_must_match_the_checked_evidence() {
    let project = Workspace::new();
    let run = |text: &str, expected: i32, reason: &str| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{text} {err}");
        assert!(err.contains(reason), "{err}");
    };
    let source = include_str!("../../testkit/tests/source-runs/macro-field-comparison.prvb");
    let stored = source
        .replace("FieldOf, Stmts", "FieldOf, Stmts, Expr")
        .replace(
            "let step: Stmts",
            "let law: Expr<Prop> = `$me.$x == $other.$x`;\n        let step: Stmts",
        )
        .replace("$prefix && $me.$x == $other.$x", "$prefix && $law");
    run(&stored, 43, "");
    run(
        &stored.replace("$me.$x == $other.$x", "$me.$x == $me.$x"),
        1,
        "the term does not have the expected logical type",
    );
    run(
        &stored
            .replace(
                "let step: Stmts",
                "let next: Expr<Prop> = `$law`; let step: Stmts",
            )
            .replace("$prefix && $law", "$prefix && $next"),
        43,
        "",
    );
    run(source, 43, "");
}

#[test]
fn composed_proofs_keep_their_claim() {
    let project = Workspace::new();
    let run = |text: &str, expected: i32, reason: &str| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{text} {err}");
        assert!(err.contains(reason), "{err}");
    };
    let source = include_str!("../../testkit/tests/source-runs/macro-proof-expression.prvb");
    run(source, 43, "");
    let direct = source.replace("for field in s.fields { law = `again($law)`; }", "");
    run(&direct, 43, "");
    run(
        &direct.replace("`same_nil()`", "`other()`"),
        1,
        "the term does not have the expected logical type",
    );
    run(
        &direct.replace("`same_nil()`", "`42u32`"),
        1,
        "the computed expression does not match its hole",
    );
    run(
        &source.replace("true <==> true) by", "false <==> true) by"),
        1,
        "the term does not have the expected logical type",
    );
    run(source, 43, "");
}

#[test]
fn a_fragment_uses_only_the_method_receiver() {
    let project = Workspace::new();
    let run = |text: &str, expected: i32, reason: &str| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{text} {err}");
        assert!(err.contains(reason), "{err}");
    };
    let source = include_str!("../../testkit/tests/source-runs/macro-fragment-receiver.prvb");
    run(source, 43, "");
    run(&source.replace("self.$g.same", "$other.$g.same"), 7, "");
    let explicit = source
        .replace("ok: Var<bool>, other", "ok: Var<bool>, me: Var<S>, other")
        .replace("self.$g", "$me.$g")
        .replace("let ok:", "let me: Var<S> = Var::receiver(); let ok:")
        .replace("fn same(&self, $other", "fn same(&$me, $other")
        .replace("(), ok, other", "(), ok, me, other");
    run(&explicit, 43, "");
    run(
        &explicit
            .replace("let ok:", "let unbound: Var<S> = Var::receiver(); let ok:")
            .replace("ok, me, other", "ok, unbound, other"),
        1,
        "error[P0272]",
    );
    run(source, 43, "");
}

#[test]
fn descriptor_reads_grant_no_methods_and_do_not_export_locals() {
    let project = Workspace::new();
    let run = |text: &str, expected: i32, reason: &str| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{text} {err}");
        assert!(err.contains(reason), "{err}");
    };
    let source = include_str!("../../testkit/tests/source-runs/macro-field-descriptor.prvb");
    run(source, 43, "");
    for selector in ["$(f.name)", "$(label)"] {
        let changed = source
            .replace(
                "let seen = &self.$f;",
                &format!("let seen = &self.{selector};"),
            )
            .replace("    `impl S", "    let label = s.name;\n    `impl S");
        run(
            &changed,
            1,
            "text introduces a name and does not look one up",
        );
    }
    run(
        &source.replace("1usize", "self.$f.len()"),
        1,
        "no declared bound of `field type of f` supplies the method `len`",
    );
    run(
        &source.replace("            n\n", "            let again = seen; n\n"),
        1,
        "nothing named `seen` is in scope",
    );
    run(source, 43, "");
}

#[test]
fn expression_requirements_follow_the_actual_arguments_on_every_call() {
    let project = Workspace::new();
    let run = |src: &str, expected| {
        project.write("main.prvb", src);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr).into_owned();
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert_eq!(
            err.matches("error[").count(),
            usize::from(expected == 1),
            "{err}"
        );
        err
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-expression-witness.prvb");
    run(src, 43);
    let missing = src.replace("join!(false, true)", "join!(false, 5u64)");
    let err = run(&missing, 1);
    assert!(
        err.contains("argument requires `Show`") && err.contains("join shows each argument"),
        "{err}"
    );
    let line = missing.lines().find(|s| s.contains("5u64")).unwrap();
    let column = line.find("5u64").unwrap() + 1;
    assert!(err.contains(&format!("main.prvb:21:{column}")), "{err}");
    let discarded = missing
        .lines()
        .filter(|line| !line.contains("parts +="))
        .collect::<Vec<_>>()
        .join("\n");
    let err = run(&discarded, 1);
    assert!(err.contains("join shows each argument"), "{err}");
    let skipped = discarded
        .replace("for a in args {", "for a in args { if false {")
        .replace("    }\n    `{", "    } }\n    `{");
    run(&skipped, 0);
    run(src, 43);
}

#[test]
fn opaque_moves_in_heterogeneous_element_sequences() {
    let project = Workspace::new();
    let run = |source: &str, code: i32, reason: &str| {
        project.write("main.prvb", source);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(code), "{source} {err}");
        assert!(err.contains(reason), "{err}");
    };
    let source = include_str!("../../testkit/tests/source-runs/macro-tuple-elements.prvb");
    let opaque = source
        .replace(", FieldOf", "")
        .replace("let g: Some<|T: Copy| -> FieldOf<S, T>> = f.require();", "")
        .replace("$g", "$f");
    let unused = format!(
        "{}fn main() -> u32 {{ 43u32 }}",
        opaque.split("#[derive").next().unwrap()
    );
    run(&unused, 1, "is moved twice");
    run(&unused.replace("$me.$f, $me.$f", "$me.$f,"), 43, "");
    run(&opaque, 1, "is moved twice");
    run(&opaque.replace("$me.$f, $me.$f", "$me.$f,"), 43, "");
    run(
        &opaque.replace("$me.$f, $me.$f", "if true { $me.$f } else { $me.$f },"),
        43,
        "",
    );
    run(source, 43, "");
    let bad = source
        .replace(
            "#[derive(pairs)] struct Row { x: u32",
            "struct Item { x: u32 }\n#[derive(pairs)] struct Row { x: Item",
        )
        .replace("x: 2u32", "x: Item { x: 2u32 }");
    run(&bad, 1, "requires `Copy`");
    run(source, 43, "");
}

#[test]
fn copy_is_checked_even_when_a_witness_is_discarded() {
    let project = Workspace::new();
    let source = r#"use std::macros::Expr;
struct Item { x: u32 }
macro fn verify(x: Expr) -> Expr<u32> {
    let _w: Some<|T: Copy| -> Expr<T>> = x.require_with("copy this argument");
    `43u32`
}
fn main() -> u32 { verify!(1u32) }
"#;
    let bad = source.replace("1u32", "Item { x: 43u32 }");
    for (text, expected) in [(source, 43), (bad.as_str(), 1), (source, 43)] {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        if expected == 1 {
            assert!(
                err.contains("argument requires `Copy`: copy this argument"),
                "{err}"
            );
            assert!(err.contains("main.prvb:7:28"), "{err}");
        }
    }
}

#[test]
fn tuple_splices_preserve_order_and_recompute_the_read_mode() {
    let project = Workspace::new();
    let source = include_str!("../../testkit/tests/source-runs/macro-tuple-sequence.prvb");
    project.write("main.prvb", source);
    let output = project.run(&["run", "--threads", "1", "main.prvb"]);
    assert_eq!(
        output.status.code(),
        Some(43),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
