//! Conditional declarations participate in ordinary lookup after guest evaluation.
#[path = "common/workspace.rs"]
mod workspace;

fn program_runner() -> impl Fn(&str, i32, Option<(&str, &str)>) {
    let project = workspace::Workspace::new();
    move |source: &str, expected, error: Option<(&str, &str)>| {
        project.write("main.prvb", source);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert_eq!(
            err.matches("error[").count(),
            usize::from(error.is_some()),
            "{err}"
        );
        if let Some((message, site)) = error {
            assert!(err.contains(message) && err.contains(site), "{err}");
        }
    }
}

#[test]
fn an_options_layout_can_precede_its_own_computed_derive() {
    let src = include_str!("../../testkit/tests/source-runs/macro-pending-options.prvb");
    let run = program_runner();
    run(src, 43, None);
    run(&src.replace("40u32", "30u32"), 33, None);
    let missing = src.replace("derive Weight using weigh;", "").replace(
        "opts.weight().wrapping_add(Client::offset())",
        "Client::offset()",
    );
    run(
        &missing,
        1,
        Some((
            "error[P0271]: Weight cannot be derived for `Options`",
            "main.prvb:23:82",
        )),
    );
    run(src, 43, None);
}

#[test]
fn expression_array_index_requires_a_bounds_proof() {
    let src = include_str!("../../testkit/tests/source-runs/macro-expression-array.prvb");
    let run = program_runner();
    run(src, 43, None);
    let invalid = src.replace("0usize", "1usize");
    run(
        &invalid,
        1,
        Some((
            "error[P0312]: cannot prove that `a[1usize]` is in bounds",
            "main.prvb:3:57",
        )),
    );
    run(&invalid.replace("[e]", "[e, e]"), 43, None);
    run(src, 43, None);
}

#[test]
fn a_reader_law_checks_each_field_and_the_selected_nested_witness() {
    let src = include_str!("../../testkit/tests/source-runs/macro-reader-law.prvb");
    let run = program_runner();
    run(src, 43, None);
    for proof in [
        "        let p = A::separate(a.left, b.left, l);\n",
        "        let q = B::separate(a.right, b.right, r);\n",
    ] {
        run(
            &src.replace(proof, ""),
            1,
            Some((
                "error[P0312]: no fact in scope proves what this needs",
                "main.prvb:36:32",
            )),
        );
    }
    run(
        &src.replace("<Record as Model>::model(b)", "<Record as Model>::model(a)"),
        1,
        Some((
            "error[P0312]: a proof in this definition does not prove",
            "main.prvb:51:1",
        )),
    );
    run(
        &src.replace(
            "        T::separate(a, b, h)",
            "        let same: @(a === a) = _; same",
        ),
        1,
        Some((
            "error[P0312]: this proof could not be checked against the declared result",
            "main.prvb:67:35",
        )),
    );
    run(src, 43, None);
}

#[test]
fn qualified_model_reads_preserve_the_proof_and_custom_equality() {
    let src = include_str!("../../testkit/tests/source-runs/macro-model-reader.prvb");
    let run = program_runner();
    run(src, 43, None);
    run(
        &src.replace("::model(b)", "::model(a)"),
        1,
        Some(("error[P0312]: the strategy found no proof", "main.prvb:8:5")),
    );
    // The Key model forgets display. Its equality implementation is
    // valid, but equal keys need not have identical snapshots.
    let laws = include_str!("../../testkit/tests/source-runs/macro-reader-law.prvb");
    let declarations = laws.split_once("#[derive").unwrap().0;
    let (_, law) = declarations.split_once("trait Faithful").unwrap();
    let lossy = format!(
        "{src}\nimpl Eq for Key {{}}\ntrait Faithful{}",
        law.replace("for u32", "for Key")
    );
    run(
        &lossy,
        1,
        Some((
            "error[P0312]: the strategy found no proof",
            "main.prvb:46:9",
        )),
    );
    run(src, 43, None);
}

#[test]
fn static_handle_equality_uses_the_target_implementation_and_proof() {
    let src = include_str!("../../testkit/tests/source-runs/macro-static-handle-equality.prvb");
    let run = program_runner();
    run(src, 43, None);
    run(
        &src.replace(
            "RIGHT: Word = Word { value: 3",
            "RIGHT: Word = Word { value: 4",
        ),
        7,
        None,
    );
    run(
        &src.replace("a.eq(&b)", "a.eq(&a)"),
        1,
        Some((
            "error[P0312]: cannot prove the function's guarantee",
            "main.prvb:15:5",
        )),
    );
    run(src, 43, None);
}

#[test]
fn text_helpers_observe_transitive_initializer_edits() {
    let src = include_str!("../../testkit/tests/source-runs/macro-text-helper.prvb");
    let run = program_runner();
    run(src, 43, None);
    let changed = src.replace(r#""look""#, r#""find""#);
    run(
        &changed,
        1,
        Some((
            "error[P0203]: `Entry` has no method `look_id`",
            "main.prvb:23:11",
        )),
    );
    run(&changed.replace("look_id", "find_id"), 43, None);
    run(
        &src.replace(r#""look""#, r#""not legal""#),
        1,
        Some(("not legal_id is not an identifier", "main.prvb:18:10")),
    );
    run(&src.replace("label(PREFIX)", r#"label("look")"#), 43, None);
    let qualified = src.replace("text.get()", "Static::get(text)");
    run(&qualified, 43, None);
    run(
        &qualified.replace("get(text)", "get(&text)"),
        1,
        Some((
            "error[P0202]: `get` takes `self` by value",
            "main.prvb:7:61",
        )),
    );
    run(
        &qualified.replace("Static::get", "Static<str>::get"),
        43,
        None,
    );
    run(src, 43, None);
}

#[test]
fn text_attributes_and_options_change_generated_names_on_edits() {
    let src = include_str!("../../testkit/tests/source-runs/macro-text-attributes.prvb");
    let run = program_runner();
    run(src, 43, None);
    let renamed = src.replace("read_", "find_");
    run(
        &renamed.replace("find_id", "read_id"),
        1,
        Some((
            "error[P0203]: `User` has no method `read_id`",
            "main.prvb:27:34",
        )),
    );
    run(&renamed, 43, None);
    let field = src
        .replace(r#""id""#, r#""no""#)
        .replace("read_id", "read_no")
        .replace("43u32", "29u32");
    run(&field, 29, None);
    run(
        &src.replace(r#""id""#, r#""score""#),
        1,
        Some((
            "error[P0219]: the derive would declare `get_score` twice",
            "main.prvb:22:10",
        )),
    );
    run(src, 43, None);
}

#[test]
fn text_equality_in_a_contract_requires_the_proof() {
    let src = include_str!("../../testkit/tests/source-runs/macro-text-options.prvb");
    let run = program_runner();
    run(src, 43, None);
    run(
        &src.replace("needs(@(a == b)) ", ""),
        1,
        Some((
            "error[P0312]: cannot prove the function's guarantee",
            "main.prvb:35:65",
        )),
    );
    run(src, 43, None);
}

#[test]
fn text_options_recompute_utf8_lengths_on_edits() {
    let src = include_str!("../../testkit/tests/source-runs/macro-text-length.prvb");
    let run = program_runner();
    run(src, 43, None);
    let changed = src.replace("π_", "a_");
    run(&changed, 7, None);
    run(&changed.replace("a == 3usize", "a == 2usize"), 43, None);
    run(&src.replace("four", "three"), 7, None);
    run(&src.replace("猫", "ß"), 7, None);
    run(src, 43, None);
}

#[test]
fn array_options_use_the_same_equality_as_ordinary_fields() {
    let src = include_str!("../../testkit/tests/source-runs/macro-array-options.prvb");
    let run = program_runner();
    run(src, 43, None);
    run(&src.replace("[1u32, 7]", "[1u32, 2]"), 7, None);
    run(&src.replace("== 2usize", "== 3usize"), 7, None);
}

#[test]
fn generated_snapshot_proofs_need_the_projected_equality() {
    let src = include_str!("../../testkit/tests/source-runs/macro-snapshot-proof.prvb");
    let run = program_runner();
    run(src, 43, None);
    run(
        &src.replace("@(a == b)", "@(a == a)"),
        1,
        Some((
            "error[P0312]: the strategy found no proof",
            "main.prvb:10:13",
        )),
    );
    run(src, 43, None);
    run(
        &src.replace("let b = 43", "let b = 44"),
        1,
        Some((
            "error[P0312]: cannot prove the condition required by this call",
            "main.prvb:19:17",
        )),
    );
    run(src, 43, None);
}

#[test]
fn proof_parameters_bind_to_the_declared_method_not_the_producer() {
    let run = program_runner();
    let src = include_str!("../../testkit/tests/source-runs/macro-proof-parameter.prvb");
    let fixed = src.replace("$(43u32)", "43u32");
    for program in [src, &fixed] {
        run(program, 43, None);
        run(&program.replace("true, false", "true, true"), 7, None);
        run(
            &program.replace("true, false", "false, true"),
            1,
            Some((
                "error[P0312]: cannot prove the condition required by this call",
                "main.prvb:18:5",
            )),
        );
        run(program, 43, None);
        run(
            &program.replace("q: @(a)", "q: @(b)"),
            1,
            Some((
                "error[P0200]: the term does not have the expected logical type",
                "main.prvb:9:17",
            )),
        );
        run(program, 43, None);
        let (definition, _) = program.split_once("#[derive").unwrap();
        let unused = format!("{definition}fn main() -> u32 {{ 43u32 }}");
        run(
            &unused.replace("@(a)", "@(b)"),
            1,
            Some((
                "error[P0271]: the template does not implement the stated trait",
                "main.prvb:7:6",
            )),
        );
        run(&unused, 43, None);
    }
}

#[test]
fn conditional_members_follow_options_and_check_unselected_bodies() {
    let project = workspace::Workspace::new();
    let run = |src: &str, expected, message: &str| {
        project.write("main.prvb", src);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert!(err.contains(message), "{err}");
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-conditional-members.prvb");
    run(src, 43, "");
    run(
        &src.replace("on = true", "on = false"),
        1,
        "error[P0203]: `P` has no function `enabled`",
    );
    run(src, 43, "");
    run(
        &src.replace("P::enabled", "Q::enabled"),
        1,
        "error[P0203]: `Q` has no function `enabled`",
    );
    run(
        &src.replace("else {}", "else { fn bad() -> u32 { true } }"),
        1,
        "error[P0200]: expected `u32`, found `bool`",
    );
    run(&src.replace("40u32 } } }", "40u32 } } else {} }"), 43, "");
}

#[test]
fn a_single_record_crosses_helpers_and_publishes_only_the_selected_name() {
    let project = workspace::Workspace::new();
    let run = |src: &str, expected, message: &str| {
        project.write("main.prvb", src);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert!(err.contains(message), "{err}");
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-single-record.prvb");
    run(src, 43, "");
    let forward = src.replace(
        "if s.fields.is_empty() { `struct Nothing {}` } else { wrapper(s) }",
        "wrapper(s)",
    );
    run(&forward, 1, "nothing named `Nothing` is in scope");
    run(
        &forward.replace("let _ = Nothing {};", "let _ = QBox { inner: Q {} };"),
        43,
        "",
    );
    let items = src
        .replace("Struct, concat", "Struct, Items, concat")
        .replace(
            "fn boxed<S>(s: Struct<S>) -> Struct",
            "fn boxed<S>(s: Struct<S>) -> Items",
        );
    run(&items, 1, "expected `Fragments<Fn>`, found `Struct`");
    run(
        &items.replace(
            "else { wrapper(s) }",
            "else { let d: Struct = wrapper(s); `$d` }",
        ),
        43,
        "",
    );
    run(src, 43, "");
}

#[test]
fn pending_record_names_explain_failed_lookups_without_entering_scope() {
    let project = workspace::Workspace::new();
    let run = |src: &str, expected, message: &str| {
        project.write("main.prvb", src);
        let output = project.run(&["check", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert!(err.contains(message), "{err}");
        if message.contains("which a macro generates") {
            assert_eq!(err.matches("error[").count(), 1, "{err}");
            assert!(err.contains("main.prvb:3:16"), "{err}");
        } else {
            assert!(!err.contains("which a macro generates"), "{err}");
        }
    };
    let src = r#"use std::macros::{Struct, concat};
macro fn first<S>(s: Struct<S>) -> Struct {
    let probe: BSecond = BSecond {};
    `struct $(concat(s.name, "First")) {}`
}
macro fn second<S>(s: Struct<S>) -> Struct {
    `struct $(concat(s.name, "Second")) {}`
}
#[derive(first)] struct A {}
#[derive(second)] struct B {}
"#;
    let fixed = "let probe: BSecond = BSecond {};";
    let reversed = src.replace(
        "#[derive(first)] struct A {}\n#[derive(second)] struct B {}",
        "#[derive(second)] struct B {}\n#[derive(first)] struct A {}",
    );
    for code in [src, &reversed] {
        run(code, 1, "first names BSecond, which a macro generates");
        run(&code.replace(fixed, ""), 0, "");
    }
    run(
        &src.replace("BSecond", "AFirst"),
        1,
        "first names AFirst, which a macro generates",
    );
    run(
        &src.replace("\"Second\"", "\"Other\""),
        1,
        "nothing named `BSecond` is in scope",
    );
    run(
        &src.replace(
            "`struct $(concat(s.name, \"Second\")) {}`",
            "if s.fields.is_empty() { `struct Other {}` } else { `struct BSecond {}` }",
        ),
        1,
        "nothing named `BSecond` is in scope",
    );
}

#[test]
fn removing_either_derive_breaks_the_opposite_requirement() {
    let project = workspace::Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-requirement-cycle.prvb");
    let (decls, _) = src.split_once("fn main()").unwrap();
    for (removed, field) in [("A", "a"), ("B", "b")] {
        project.write(
            "main.prvb",
            decls.replace(
                &format!("#[derive(!Discard, Same)]\nstruct {removed}"),
                &format!("#[derive(!Discard)]\nstruct {removed}"),
            ),
        );
        let output = project.run(&["check", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{err}");
        assert_eq!(err.matches("error[").count(), 1, "{err}");
        assert!(
            err.contains(&format!("error[P0271]: field `{field}` requires `Same`")),
            "{err}"
        );

        project.write("main.prvb", src);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        assert_eq!(
            output.status.code(),
            Some(43),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn generic_implementations_recheck_each_field_when_bounds_change() {
    let project = workspace::Workspace::new();
    let run = |src: &str, expected, message: &str| {
        project.write("main.prvb", src);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert!(err.contains(message), "{err}");
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-generic-impl.prvb");
    run(src, 43, "");
    run(
        &src.replace(
            "impl Same for bool { fn same(&self, other: &Self) -> bool { self == other } }",
            "",
        ),
        1,
        "does not satisfy `Same`",
    );
    run(
        &src.replace("impl<$gens>", "impl<$body>"),
        1,
        "expected a Generics sequence",
    );
    let append = "gens += `$(p.name): Same,`;";
    for join in [
        "gens = `$gens $(p.name): Same,`;",
        "let part: Generics = `$(p.name): Same,`; gens = `$gens $part`;",
    ] {
        let combined = src.replace(append, join);
        assert_ne!(combined, src);
        run(&combined, 43, "");
        run(
            &combined.replace("in s.generics ", "in s.generics.rev() "),
            1,
            "expected the subject's type parameters in declaration order",
        );
    }
    run(
        &src.replace(append, "gens = `$gens: Same,`;"),
        1,
        "expected `Name`, found `Fragments<Generic>`",
    );
    run(
        &src.replace(
            append,
            "let bad: Stmts = ``; gens = `$bad $(p.name): Same,`;",
        ),
        1,
        "expected `Name`, found",
    );
    let bare = src.replace("$(p.name): Same,", "$(p.name),");
    run(
        &bare.replace("Wrap<T, U>", "Wrap<T: Same, U>"),
        1,
        "U does not implement Same",
    );
    run(
        &bare.replace("Wrap<T, U>", "Wrap<T: Same, U: Same>"),
        43,
        "",
    );
    run(
        &src.replace("in s.generics ", "in s.generics.rev() "),
        1,
        "expected the subject's type parameters in declaration order",
    );
    run(
        &src.replace("gens += ", "gens += `$(p.name),`; gens += "),
        1,
        "expected the subject's type parameters in declaration order",
    );
    run(src, 43, "");
}

#[test]
fn helper_sites_follow_the_selected_result_and_propagate_errors() {
    let project = workspace::Workspace::new();
    let run = |src: &str, expected, message: &str| {
        project.write("main.prvb", src);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert!(err.contains(message), "{err}");
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-helper-members.prvb");
    run(src, 43, "");
    run(
        &src.replace("Present::answer", "Absent::answer"),
        1,
        "`Absent` has no function `answer`",
    );
    run(
        &src.replace("derive(optional)", "derive(choose)"),
        1,
        "error[P0271]: expected a field",
    );
    run(&src.replace("x: bool", ""), 1, "rejected by macro `choose`");
    run(src, 43, "");
}

#[test]
fn only_selected_written_methods_are_visible() {
    let project = workspace::Workspace::new();
    let run = |src: &str, expected, message: &str| {
        project.write("main.prvb", src);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert!(err.contains(message), "{err}");
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-method-alternatives.prvb");
    run(src, 43, "");
    run(
        &src.replace("Full::extra", "Empty::extra"),
        1,
        "`Empty` has no function `extra`",
    );
    run(
        &format!("{src}\nimpl Full {{ fn extra() -> u32 {{ 1u32 }} }}"),
        1,
        "the derive would declare `extra` twice",
    );
    run(
        &src.replace("x: u32", "").replace("40u32", "true"),
        1,
        "expected `u32`, found `bool`",
    );
    run(src, 43, "");
}

#[test]
fn subject_calls_use_the_declared_trait_even_with_a_matching_inherent_name() {
    let project = workspace::Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-bound-associated.prvb");
    let missing = src.replace("impl Named for P { fn code() -> u32 { 43u32 } }", "");
    for (program, expected) in [(src, 43), (missing.as_str(), 1), (src, 43)] {
        project.write("main.prvb", program);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        if expected == 1 {
            assert_eq!(err.matches("error[").count(), 1, "{err}");
            assert!(err.contains("subject `P` requires `Named`"), "{err}");
            assert!(err.contains(":12:10"), "{err}");
        }
    }
}

#[test]
fn closed_types_remain_opaque_when_forwarded() {
    let project = workspace::Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-type-handles.prvb");
    let check = |text: &str, expected, message: &str| {
        project.write("main.prvb", text);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert!(err.contains(message), "{err}");
    };
    check(src, 43, "");
    check(
        &src.replace("keep(chosen)", "keep(chosen) == word"),
        1,
        "types cannot be compared",
    );
    check(
        &src.replace("`u32`", "`S`"),
        1,
        "expected a closed type template",
    );
    check(src, 43, "");
}

#[test]
fn borrowed_initializers_check_the_values_and_destination_layout() {
    let project = workspace::Workspace::new();
    let run = |src: &str, expected, message: &str| {
        project.write("main.prvb", src);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert_eq!(
            err.matches("error[").count(),
            usize::from(expected == 1),
            "{err}"
        );
        assert!(err.contains(message), "{err}");
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-field-transform.prvb");
    let entry = "inits += `$field: $me.$f.change(),`;";
    run(&src.replace("S { $inits }", "Self { $inits }"), 43, "");
    run(src, 43, "");
    run(
        &src.replace(entry, &format!("{entry} {entry}")),
        1,
        "the field `x` is given twice",
    );
    run(&src.replace(entry, ""), 1, "missing the field `x`");
    run(
        &src.replace("$me.$f.change()", "43u32"),
        1,
        "does not match its hole",
    );
    run(
        &src.replace("$me.$f.change()", "$me.$field.change()"),
        1,
        "no declared bound",
    );
    run(
        &src.replace(
            "impl Change for bool { fn change(&self) -> Self { !self } }",
            "",
        ),
        1,
        "field `y` requires `Change`",
    );
    run(src, 43, "");
    run(
        include_str!("../../testkit/tests/source-runs/macro-field-clone.prvb"),
        43,
        "",
    );
}

#[test]
fn model_patterns_require_structure_and_leave_the_law_to_the_proof_checker() {
    let project = workspace::Workspace::new();
    let run = |src: &str, expected, messages: &[&str]| {
        project.write("main.prvb", src);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert_eq!(
            err.matches("error[").count(),
            usize::from(expected == 1),
            "{err}"
        );
        for &message in messages {
            assert!(err.contains(message), "{message}: {err}");
        }
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-model-match.prvb");
    run(src, 43, &[]);
    let decl = src.replace("Struct", "Decl");
    run(&decl, 43, &[]);
    run(
        &decl
            .replace("struct Unit {}", "enum Unit { A }")
            .replace("(Unit {})", "(Unit::A)"),
        1,
        &[
            "error[P0272]: a whole structural model pattern requires a struct subject",
            "main.prvb:10:5",
        ],
    );
    run(
        &decl.replace(": DerivedModel", ""),
        1,
        &[
            "error[P0271]: opening the subject's model requires `DerivedModel`",
            "main.prvb:15:21",
        ],
    );
    run(
        &src.replace(": DerivedModel", ""),
        1,
        &[
            "error[P0271]: opening the subject's model requires `DerivedModel`",
            "main.prvb:15:21",
        ],
    );
    run(
        &src.replace("S { .. } =>", "S { .. } if false =>"),
        1,
        &["error[P0214]", "main.prvb:14:48"],
    );
    run(
        &src.replace("struct Unit {}", "struct Unit { n: u32 }")
            .replace("(Unit {})", "(Unit { n: 1u32 })"),
        1,
        &[
            "error[P0312]",
            "main.prvb:13:17",
            "main.prvb:22:10",
            "implementation requested here",
        ],
    );
    // Bind the same handle independently in the claim and its proof.
    let (head, proof) = src.split_once("let law:").unwrap();
    let spliced = format!(
        "{}let law:{}",
        head.replace(
            "let me:",
            "let left: Var<ModelOf<S>> = Var::new(\"a\");\n    let me:"
        ),
        proof
            .replace("|a:", "|$left:")
            .replace("a === b", "$left === b")
            .replace("match a", "match $left")
    );
    run(&spliced, 43, &[]);
    run(
        &spliced.replace(
            "true #",
            "let _p = prove!($left === $left);\n            true #",
        ),
        1,
        &[
            "error[P0272]: variable a is outside the scope of its declaration",
            "main.prvb:18:29",
        ],
    );
    run(src, 43, &[]);

    let record = include_str!("../../testkit/tests/source-runs/macro-duplicate-record.prvb");
    run(record, 43, &[]);
    // The result still contains all fields. Only the proof is missing
    // the second equality, so the error must point to the written law.
    let partial = record
        .replace("    for field", "    let mut first = true;\n    for field")
        .replace("        premise = ", "        if first {\n        premise = ")
        .replace("        facts = `$facts && $result.$f === $me.$f`;",
            "        facts = `$facts && $result.$f === $me.$f`;\n            first = false;\n        }");
    run(
        &partial,
        1,
        &["error[P0312]", "main.prvb:38:17", "main.prvb:51:10"],
    );
    run(
        &record.replace(
            "let $result = S",
            "let _ = match $me { S { .. } => true }; let $result = S",
        ),
        1,
        &[
            "error[P0271]: expected a whole structural model pattern",
            "main.prvb:33:33",
        ],
    );
    run(record, 43, &[]);
}

#[test]
fn nested_options_preserve_field_identity_and_check_each_level() {
    let project = workspace::Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-nested-options.prvb");
    let run = |source: &str, expected, error: Option<(&str, &str)>| {
        project.write("main.prvb", source);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert_eq!(
            err.matches("error[").count(),
            usize::from(error.is_some()),
            "{err}"
        );
        if let Some((message, site)) = error {
            assert!(err.contains(message) && err.contains(site), "{err}");
        }
    };
    run(src, 43, None);
    run(&src.replace("z: u32, a: u32", "a: u32, z: u32"), 43, None);
    run(&src.replace("Some(5u32)", "Some(6u32)"), 45, None);
    run(&src.replace("extra: Some(STEP)", "extra: None"), 40, None);
    for (from, to, message, site) in [
        (
            "style = NORMAL",
            "style = STEP",
            "error[P0200]: expected `Style`, found `Offset`",
            "main.prvb:31:22",
        ),
        (
            "z: 10u32, a: 1u32",
            "z: false, a: 1u32",
            "error[P0200]: expected `u32`, found `bool`",
            "main.prvb:37:53",
        ),
    ] {
        run(&src.replace(from, to), 1, Some((message, site)));
        run(src, 43, None);
    }
}

#[test]
fn fixed_arrays_check_elements_lengths_and_index_proofs() {
    let project = workspace::Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-fixed-array-options.prvb");
    let run = |source: &str, expected, error: Option<(&str, &str)>| {
        project.write("main.prvb", source);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert_eq!(
            err.matches("error[").count(),
            usize::from(error.is_some()),
            "{err}"
        );
        if let Some((message, site)) = error {
            assert!(err.contains(message) && err.contains(site), "{err}");
        }
    };
    let shared = include_str!("../../testkit/tests/source-runs/macro-shared-array.prvb");
    run(&shared.replace("through(&o)", "o.values[1usize]"), 43, None);
    run(shared, 43, None);
    run(&shared.replace("1usize", "0usize"), 7, None);
    run(
        &shared.replace("1usize", "2usize"),
        1,
        Some((
            "error[P0312]: cannot prove that `p.values[2usize]` is in bounds",
            "main.prvb:5:28",
        )),
    );
    run(shared, 43, None);
    run(src, 43, None);
    run(&src.replace("5u32; 2", "6u32; 2"), 44, None);
    run(&src.replace("3u32, 10u32", "3u32, 12u32"), 45, None);
    run(&src.replace("20u32, 7u32", "21u32, 7u32"), 44, None);
    for (from, to, message, site) in [
        (
            "pair = BASE",
            "pair = [3u32]",
            "error[P0200]: expected `[u32; 2]`, found `[u32; 1]`",
            "main.prvb:21:21",
        ),
        (
            "20u32, 7u32",
            "false, 7u32",
            "error[P0200]: expected `u32`, found `bool`",
            "main.prvb:26:64",
        ),
        (
            "let x = o.pair[1usize]",
            "let x = o.pair[2usize]",
            "error[P0312]: cannot prove that `o.pair[2usize]` is in bounds",
            "main.prvb:7:13",
        ),
    ] {
        run(&src.replace(from, to), 1, Some((message, site)));
        run(src, 43, None);
    }
}

#[test]
fn enum_options_share_a_helper_and_preserve_nominal_identity() {
    let project = workspace::Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-variant-options.prvb");
    let run = |source: &str, expected, site: Option<&str>| {
        project.write("main.prvb", source);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert_eq!(
            err.matches("error[").count(),
            usize::from(site.is_some()),
            "{err}"
        );
        if let Some(site) = site {
            assert!(
                err.contains("error[P0200]: expected `Case`, found `Other`"),
                "{err}"
            );
            assert!(err.contains(site), "{err}");
        }
    };
    run(src, 43, None);
    run(&src.replace("Snake, Camel", "Camel, Snake"), 43, None);
    run(
        &src.replace("Case = Case::Camel", "Case = Case::Snake"),
        25,
        None,
    );
    run(&src.replace("alternate = Case::Snake, ", ""), 41, None);
    run(
        &src.replace(
            "score!(primary = DEFAULT)",
            "score!(primary = DEFAULT, alternate = Case::Snake)",
        ),
        45,
        None,
    );
    for (from, to, site) in [
        (
            "alternate = Case::Snake",
            "alternate = Other::Snake",
            "main.prvb:31:30",
        ),
        (
            "score!(primary = DEFAULT)",
            "score!(primary = Other::Camel)",
            "main.prvb:36:49",
        ),
    ] {
        let control = format!("{src}#[derive(Copy, Literal)] enum Other {{ Snake, Camel }}");
        run(&control.replace(from, to), 1, Some(site));
        run(&control, 43, None);
    }
}

#[test]
fn optional_attribute_values_survive_edits_and_keep_source_errors() {
    let project = workspace::Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-optional-attribute.prvb");
    for (value, expected) in [
        ("Some(40u32)", 43),
        ("None", 5),
        ("Some(0u32)", 3),
        ("Some(false)", 1),
        ("Some(40u32)", 43),
    ] {
        project.write("main.prvb", src.replace("Some(40u32)", value));
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{value}: {err}");
        if expected == 1 {
            assert_eq!(err.matches("error[").count(), 1, "{err}");
            assert!(
                err.contains("error[P0200]: expected `Option<u32>`, found `Option<bool>`"),
                "{err}"
            );
            assert!(err.contains("main.prvb:18:28"), "{err}");
        }
    }
}

#[test]
fn named_attributes_are_unique_per_field_even_without_a_reader() {
    let project = workspace::Workspace::new();
    let run = |src: &str, expected, messages: &[&str]| {
        project.write("main.prvb", src);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert_eq!(
            err.matches("error[").count(),
            messages.iter().filter(|m| m.starts_with("error[")).count(),
            "{err}"
        );
        for &message in messages {
            assert!(err.contains(message), "{message}: {err}");
        }
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-attribute-constants.prvb");
    run(src, 43, &[]);
    run(
        &src.replace("YES: Flag = ACTIVE", "YES: Flag = OTHER"),
        7,
        &[],
    );
    run(
        &src.replace("((Flags::YES))", "(Flag { on: true })"),
        43,
        &[],
    );
    for program in [
        src.to_owned(),
        src.replace("#[derive(show)]", "")
            .replace("User::result()", "43u32"),
    ] {
        for second in ["Flags::YES", "OTHER", "Flag { on: false }"] {
            let duplicate = program.replace("((Flags::YES))", &format!("ACTIVE)] #[attr({second}"));
            run(
                &duplicate,
                1,
                &[
                    "error[P0101]: x already has a Flag",
                    "main.prvb:17:38",
                    "first attached here",
                ],
            );
            run(&program, 43, &[]);
        }
    }
}

#[test]
fn computed_constants_share_the_value_namespace_and_follow_edits() {
    let project = workspace::Workspace::new();
    let run = |src: &str, expected, messages: &[&str]| {
        project.write("main.prvb", src);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert_eq!(
            err.matches("error[").count(),
            messages.iter().filter(|m| m.starts_with("error[")).count(),
            "{err}"
        );
        for &message in messages {
            assert!(err.contains(message), "{message}: {err}");
        }
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-constant-items.prvb");
    run(src, 43, &[]);
    run(&src.replace("41usize", "40usize"), 0, &[]);
    run(&src.replace(", y: bool", ""), 0, &[]);
    // Runtime code can read FIRST. A macro input has to be determined
    // from written declarations alone, even across a short circuit.
    let attribute = format!(
        "{src}use std::logical::{{PartialEquiv, Equiv}}; #[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]\nstruct Flag {{ on: bool }}\n\
         const OK: bool = true || FIRST == 0usize;\n\
         struct User {{ #[attr(Flag {{ on: OK }})] x: u32 }}"
    );
    let written = attribute.replace(
        "#[derive(width)]",
        "const FIRST: usize = 2usize; const OTHER: usize = 43usize;",
    );
    run(&written, 43, &[]);
    run(
        &attribute,
        1,
        &[
            "error[P0271]: a field attribute cannot name generated declaration `FIRST`",
            "main.prvb:14:22",
        ],
    );
    run(&attribute.replace("|| FIRST", "|| 2usize"), 43, &[]);
    run(&written, 43, &[]);
    let scalar = src.replace("if FIRST", "if as_number!(FIRST)")
        + "use std::macros::Expr;\nmacro fn as_number(n: usize) -> Expr<usize> { `$n` }";
    run(
        &scalar,
        1,
        &[
            "error[P0271]: an argument of a macro cannot name generated declaration `FIRST`",
            "main.prvb:9:34",
        ],
    );
    run(
        &scalar.replace("as_number!(FIRST)", "as_number!(2usize)"),
        43,
        &[],
    );
    // A transitive input also depends on whether the declaration is
    // written. Keep the alias, the value and the caller unchanged.
    let alias =
        scalar.replace("as_number!(FIRST)", "as_number!(ALIAS)") + "\nconst ALIAS: usize = FIRST;";
    let written_alias = alias.replace(
        "#[derive(width)]",
        "const FIRST: usize = 2usize; const OTHER: usize = 43usize;",
    );
    run(&written_alias, 43, &[]);
    run(
        &alias,
        1,
        &[
            "error[P0271]: an argument of a macro cannot name generated declaration `FIRST`",
            "main.prvb:9:34",
        ],
    );
    run(&alias.replace("as_number!(ALIAS)", "ALIAS"), 43, &[]);
    run(&written_alias, 43, &[]);
    // A conflict aborts publication of the entire batch, including OTHER.
    let conflicting = format!("{src}const FIRST: usize = 2usize;");
    run(
        &conflicting,
        1,
        &[
            "error[P0100]: nothing named `OTHER` is in scope",
            "error[P0101]: `FIRST` is already declared",
        ],
    );
    run(
        &conflicting.replace(" && OTHER == 43usize", ""),
        1,
        &[
            "error[P0101]",
            "cannot generate another constant named `FIRST`",
        ],
    );
    run(src, 43, &[]);
    let unused = "use std::macros::{Struct, Items};\nmacro fn width<S>(s: Struct<S>) -> Items {\n    let n = true;\n    `const W: usize = $n;`\n}\nfn main() -> u32 { 43u32 }";
    run(
        unused,
        1,
        &[
            "error[P0200]: expected `usize`, found `bool`",
            "main.prvb:4:24",
        ],
    );
    let call = format!(
        "use std::mem::size_of;\n{}",
        unused.replace("true", "size_of<S>()")
    );
    run(
        &call,
        1,
        &[
            "error[P0271]: this call computes with the type parameter `S`",
            "main.prvb:4:21",
            "the concrete type is unavailable during macro evaluation",
        ],
    );
    run(&call.replace("size_of<S>()", "1usize"), 43, &[]);
}

#[test]
fn requirement_messages_follow_the_executed_field_and_keep_the_error_location() {
    let project = workspace::Workspace::new();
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
    let src = include_str!("../../testkit/tests/source-runs/macro-generic-impl.prvb")
        .replace("Generics};", "Generics, concat};")
        .replace(
            "f.require()",
            r#"f.require_with(concat("compare ", f.name))"#,
        );
    run(&src, 43);
    let bare = src.replace("$(p.name): Same,", "$(p.name),");
    for (bounds, missing, field, other) in [
        ("Wrap<T: Same, U>", "U", "next", "inner"),
        ("Wrap<T, U: Same>", "T", "inner", "next"),
    ] {
        let broken = bare.replace("Wrap<T, U>", bounds);
        let err = run(&broken, 1);
        assert!(
            err.contains(&format!("error[P0271]: {missing} does not implement Same")),
            "{err}"
        );
        assert!(err.contains(&format!("compare {field}")), "{err}");
        assert!(!err.contains(&format!("compare {other}")), "{err}");
        let line = broken
            .lines()
            .position(|line| line.starts_with("struct Wrap"))
            .unwrap()
            + 1;
        assert!(err.contains(&format!("main.prvb:{line}:")), "{err}");
        let literal = broken.replace(r#"concat("compare ", f.name)"#, r#""missing comparison""#);
        assert!(run(&literal, 1).contains("missing comparison"));
    }
    let wrong = src.replace(r#"concat("compare ", f.name)"#, "true");
    let err = run(&wrong, 1);
    assert!(
        err.contains("error[P0200]") && err.contains("bool"),
        "{err}"
    );
    run(&src, 43);
}

#[test]
fn indexed_helpers_preserve_the_promised_interface_and_field_origin() {
    let project = workspace::Workspace::new();
    let run = |src: &str, expected| {
        project.write("main.prvb", src);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert_eq!(
            err.matches("error[").count(),
            usize::from(expected == 1),
            "{err}"
        );
        err.into_owned()
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-trait-helper.prvb");
    run(src, 43);
    let err = run(
        &src.replace("y: u32", "y: bool")
            .replace("y: 3u32", "y: false")
            .replace("y: 4u32", "y: true"),
        1,
    );
    assert!(
        err.contains("error[P0271]: field `y` requires `Same`") && err.contains("main.prvb:24:23"),
        "{err}"
    );
    run(src, 43);
    let (defs, _) = src.split_once("derive Same").unwrap();
    let wrong = defs.replace("Impl<S: Same> { via(s) }", "Impl<S: Other> { via(s) }");
    let err = run(
        &format!("{wrong}trait Other {{ fn other(&self) -> bool; }}\nfn main() -> u32 {{ 43u32 }}"),
        1,
    );
    assert!(
        err.contains("error[P0200]: expected `Impl<S: Other>`, found `Impl<S: Same>`")
            && err.contains("main.prvb:19:52"),
        "{err}"
    );
}

#[test]
fn whole_entries_join_in_guest_order_and_preserve_their_categories() {
    let project = workspace::Workspace::new();
    let run = |s: &str, expected, message: &str| {
        project.write("main.prvb", s);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        assert!(err.contains(message), "{err}");
    };
    let s = include_str!("../../testkit/tests/source-runs/macro-composed-records.prvb");
    run(s, 43, "");
    run(&s.replace("$first $b", "$b $first"), 43, "");
    run(
        &s.replace("$first $b", "$first $(false)"),
        1,
        "expected `Fragments<Fn>`, found `bool`",
    );
    run(
        &s.replace("$first $b", "$first $a"),
        1,
        "`PA` is already declared",
    );
    let fields = include_str!("../../testkit/tests/source-runs/macro-computed-fields.prvb");
    run(
        &fields.replace("fields += slot;", "fields = `$slot $fields`;"),
        43,
        "",
    );
    run(s, 43, "");
}

#[test]
fn generated_derives_see_the_placed_fields_and_verify_the_guest_conversion() {
    let project = workspace::Workspace::new();
    let run = |s: &str, expected| {
        project.write("main.prvb", s);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        err.into_owned()
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-generated-derive.prvb");
    run(src, 43);
    let bad = src.replace(
        "if n <= 4294967295usize { n as u32 } else { 0u32 }",
        "n as u32",
    );
    let error = run(&bad, 1);
    assert!(
        error.contains("error[P0312]") && error.contains("main.prvb:9:34"),
        "{error}"
    );
    let fixed = src
        .replace("Option<$(f.ty)>", "u32")
        .replace("Some(43u32)", "43u32")
        .replace("Some(false)", "0u32");
    run(&fixed, 43);
    run(
        &fixed
            .replace(
                "fields += slot;",
                "fields += slot; fields += `$(concat(\"extra_\", f.name)): bool,`;",
            )
            .replace(
                "slot_y: 0u32",
                "slot_y: 0u32, extra_x: false, extra_y: true",
            )
            .replace("3u32 &&", "5u32 &&"),
        43,
    );
    run(src, 43);
}

#[test]
fn caller_derive_lists_cross_helpers_and_blame_the_selected_entry() {
    let project = workspace::Workspace::new();
    let run = |action: &str, source: &str, expected| {
        project.write("main.prvb", source);
        let output = project.run(&[action, "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        err.into_owned()
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-chosen-derive.prvb");
    run("run", src, 43);
    let (decls, _) = src.split_once("fn main").unwrap();
    let fixed = decls.replace("derive($(ordered(ts)))", "derive(Tag, $(ordered(ts)))");
    for (source, col) in [
        (fixed.clone(), 24),
        // Reversing the list makes the left entry the repeated one.
        (decls.replace("Tag, Copy", "Tag, Tag"), 24),
        (
            decls
                .replace("Tag, Copy", "Tag, Tag")
                .replace("ts.rev()", "ts"),
            29,
        ),
    ] {
        let error = run("check", &source, 1);
        assert_eq!(error.matches("error[").count(), 1, "{error}");
        assert!(
            error.contains("error[P0100]: mirror already derives Tag for PairView")
                && error.contains(&format!("main.prvb:21:{col}")),
            "{error}"
        );
    }
    run("check", &fixed.replace("Tag, Copy", "Copy"), 0);
    let missing = run("check", &decls.replace("derive Tag using tag;", ""), 1);
    assert!(
        missing.contains("Tag cannot be derived for `PairView`")
            && missing.contains("declared by `mirror`")
            && missing.contains("main.prvb:21:24"),
        "{missing}"
    );
    let invalid = run("check", &decls.replace("Tag, Copy", "Pair, Copy"), 1);
    assert!(
        invalid.contains("expected a trait or class") && invalid.contains("main.prvb:21:24"),
        "{invalid}"
    );
    run("run", src, 43);
}

#[test]
fn selected_requirements_follow_the_callers_entry_across_edits() {
    let project = workspace::Workspace::new();
    let run = |action: &str, source: &str, expected| {
        project.write("main.prvb", source);
        let result = project.run(&[action, "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(expected), "{err}");
        err.into_owned()
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-chosen-requirement.prvb");
    run("run", src, 43);
    let (decls, _) = src.split_once("fn main").unwrap();
    let bad = decls.replace(": $(f.ty),", ": Option<$(f.ty)>,");
    for (source, pos) in [
        (bad.clone(), "28:27"),
        (
            format!("\n{}", bad.replace("derive(Same)", "derive(Copy, Same)")),
            "29:33",
        ),
    ] {
        let err = run("check", &source, 1);
        assert_eq!(err.matches("error[").count(), 1, "{err}");
        assert!(
            err.contains("error[P0271]: Option<u32> does not implement Same")
                && err.contains(&format!("main.prvb:{pos}"))
                && err.contains("declared by `transform`"),
            "{err}"
        );
    }
    run(
        "check",
        &bad.replace("transform(derive(Same))", "transform"),
        0,
    );
    run("run", src, 43);
}

#[test]
fn closed_and_projected_field_types_keep_their_definition_site_constructors() {
    let project = workspace::Workspace::new();
    let run = |action: &str, source: &str, expected| {
        project.write("main.prvb", source);
        let result = project.run(&[action, "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(expected), "{err}");
        err.into_owned()
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-closed-constructors.prvb");
    run("run", src, 43);
    let err = run("check", &src.replace("Some(43u32)", "Some(true)"), 1);
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains("error[P0200]: expected `Option<u32>`, found `Option<bool>`")
            && err.contains("main.prvb:24:12"),
        "{err}"
    );
    let projected = src
        .replace("$(f.name): Option<u32>", "$(f.name): Option<$(f.ty)>")
        .replace("Some(43u32)", "Some(true)")
        .replace("Some(v) => v", "Some(v) => if v { 43u32 } else { 1u32 }");
    run("run", &projected, 43);
    run("run", src, 43);
}

#[test]
fn caller_choices_cannot_supply_template_receiver_methods() {
    let project = workspace::Workspace::new();
    let check = |body: &str, expected| {
        let source = r#"use std::macros::{Struct, ConstArray, Items, Trait, concat};
macro fn tagged<S>(s: Struct<S>, derive: ConstArray<Trait>) -> Items {
    let b: Struct = `#[derive($derive)] struct $(concat(s.name, "Tagged")) {}`;
    `$b impl $(b.ty) { fn first(&self) -> u32 { BODY } }`
}
"#;
        project.write("main.prvb", source.replace("BODY", body));
        let result = project.run(&["check", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(expected), "{err}");
        err.into_owned()
    };
    for method in ["tag", "custom"] {
        let err = check(&format!("self.{method}()"), 1);
        assert_eq!(err.matches("error[").count(), 1, "{err}");
        assert!(
            err.contains("error[P0203]")
                && err.contains("main.prvb:4:54")
                && err.contains(&format!("nothing the macro names gives {method}")),
            "{err}"
        );
    }
    check("0u32", 0);
}

#[test]
fn spliced_lists_and_literal_entries_check_the_same_categories() {
    let project = workspace::Workspace::new();
    let run = |action: &str, source: &str, expected| {
        project.write("main.prvb", source);
        let result = project.run(&[action, "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(expected), "{err}");
        err.into_owned()
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-mixed-entries.prvb");
    run("run", src, 43);
    let (defs, _) = src.split_once("#[derive(views)]").unwrap();
    for (bad, kind, pos) in [
        (defs.replace("$slots", "$(true)"), "Field", "5:23"),
        (
            defs.replace("$head struct", "$head $(false) struct"),
            "Fn",
            "9:14",
        ),
    ] {
        let err = run("check", &bad, 1);
        assert_eq!(err.matches("error[").count(), 1, "{err}");
        assert!(
            err.contains(&format!(
                "error[P0200]: expected `Fragments<{kind}>`, found `bool`"
            )) && err.contains(&format!("main.prvb:{pos}")),
            "{err}"
        );
    }
    run("check", defs, 0);
    let empty = src
        .replace("struct P { x: u32 }", "struct P {}")
        .replace(", x: mid.n", "")
        .replace("{ a.x }", "{ mid.n }");
    run("run", &empty, 43);
    run("run", src, 43);
}

#[test]
fn inherent_methods_belong_to_the_returned_record_value() {
    let project = workspace::Workspace::new();
    let run = |action: &str, source: &str, expected| {
        project.write("main.prvb", source);
        let result = project.run(&[action, "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(expected), "{err}");
        err.into_owned()
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-record-methods.prvb");
    run("run", src, 43);
    let after = src
        .replace("$functions $b", "$b $functions")
        .replace("43u32", "47u32");
    run("run", &after, 47);
    run(
        "run",
        &after
            .replace("View", "ResultView")
            .replace("answer", "value"),
        47,
    );
    let (defs, _) = src.split_once("fn main").unwrap();
    for bad in [
        defs.replace("attach(b, methods())", "attach(make(s, derive), methods())"),
        defs.replace("$functions $b", "$b $functions $b"),
        defs.replace("$functions $b", "$functions"),
    ] {
        let err = run("check", &bad, 1);
        assert_eq!(err.matches("error[").count(), 1, "{err}");
        assert!(
            err.contains("implementation receiver must be returned exactly once"),
            "{err}"
        );
    }
    run("run", src, 43);
}

#[test]
fn generated_selectors_use_the_actual_slot_and_its_written_type() {
    let project = workspace::Workspace::new();
    let run = |action: &str, source: &str, expected| {
        project.write("main.prvb", source);
        let result = project.run(&[action, "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(expected), "{err}");
        err.into_owned()
    };
    let source = include_str!("../../testkit/tests/source-runs/macro-record-selectors.prvb");
    run("run", source, 43);
    let (defs, _) = source.split_once("#[derive(builder)]").unwrap();
    let err = run("check", &defs.replace("Some(v)", "true"), 1);
    assert!(
        err.contains("error[P0200]: expected `Option<") && err.contains("found `bool`"),
        "{err}"
    );
    let fixed = defs
        .replace("struct $(concat", "#[derive(Clone)] struct $(concat")
        .replace(
            "$setters }",
            "$setters fn twin(&self) -> Self { self.clone() } }",
        );
    run("check", &fixed, 0);
    let err = run("check", &fixed.replace("#[derive(Clone)] ", ""), 1);
    assert!(err.contains("nothing the macro names gives clone"), "{err}");
    let bad = source.split_once("fn main").unwrap().0.replace(
        "fields += slot;",
        "let other: Field = `$(concat(\"saved_\", f.name)): Option<$(f.ty)>,`; fields += other;",
    );
    let err = run("check", &bad, 1);
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains("the selected field must occur exactly once on the implementation receiver"),
        "{err}"
    );
    run(
        "run",
        &source
            .replace("s.fields.rev()", "s.fields")
            .replace("43u32", "47u32"),
        47,
    );
}

#[test]
fn source_field_selectors_keep_the_declaring_type() {
    let project = workspace::Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-record-input.prvb");
    let run = |action: &str, source: &str, expected| {
        project.write("main.prvb", source);
        let result = project.run(&[action, "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(expected), "{err}");
        err.into_owned()
    };
    let (prefix, _) = src.split_once("fn main").unwrap();
    let one = prefix.replace(", flag: bool", "");
    run("check", &one, 0);
    let wrong = one.replace("&$(s.ty)", "&$(b.ty)");
    let err = run("check", &wrong, 1);
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains("error[P0271]: x is a field of P, not of PView")
            && err.contains("main.prvb:12:10"),
        "{err}"
    );
    run("check", &one, 0);
    run("run", src, 43);
}

#[test]
fn shared_helpers_can_compute_records_but_cannot_read_generated_layouts() {
    let project = workspace::Workspace::new();
    let run = |action: &str, source: &str, expected| {
        project.write("main.prvb", source);
        let result = project.run(&[action, "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(expected), "{err}");
        err.into_owned()
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-shared-record.prvb");
    run("run", src, 43);
    run("run", &src.replace("count: None", "count: Some(31u32)"), 47);
    run("run", src, 43);
    let make = r#"use std::macros::{Struct, Name, Impl};
macro fn record(n: Name) -> Struct { `struct $n { x: bool }` }
record!("Made");
fn fresh() -> Made { Made { x: true } }
macro fn value<S>(_s: Struct<S>) -> Impl<S> {
    let a = fresh();
    `impl S { fn test() -> bool { $(a.x) } }`
}
#[derive(value)] struct P {}
"#;
    let err = run("check", make, 1);
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    assert!(
        err.contains("fresh names Made, which a macro generates") && err.contains("main.prvb:4:15"),
        "{err}"
    );
    run(
        "check",
        &make.replace("record!(\"Made\");", "struct Made { x: bool }"),
        0,
    );
}

#[test]
fn generated_records_open_as_fresh_subjects_in_helpers() {
    let project = workspace::Workspace::new();
    let run = |action: &str, source: &str, expected| {
        project.write("main.prvb", source);
        let result = project.run(&[action, "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(expected), "{err}");
        err.into_owned()
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-generated-view.prvb");
    run("run", src, 43);
    let bare = src.replace("describe<T>(b: Struct<T>)", "describe(b: Struct)");
    run("run", &bare, 43);
    let reversed = src
        .replace("s.fields.rev()", "s.fields")
        .replace("_y_x", "_x_y");
    run("run", &reversed, 43);
    let empty = src
        .replace("first: bool, $entries last: u32", "$entries")
        .replace("RowViewfirst_y_xlast", "RowView_y_x")
        .replace(
            "struct RowView {",
            "struct EmptyView { n: u32 }\nstruct RowView {",
        )
        .replace("EmptyViewfirstlast", "EmptyView");
    run("run", &empty, 43);

    let (producer, _) = src.split_once("// Inspecting").unwrap();
    let wrong = producer.replace("describe<T>(b: Struct<T>)", "describe(b: Struct<u32>)");
    let err = run("check", &wrong, 1);
    assert!(
        err.contains("expected `Struct<u32>`, found `Struct`"),
        "{err}"
    );
    let pair = producer
        .replace("b: Struct<T>)", "b: Struct<T>, _other: Struct<T>)")
        .replace(
            "describe(b)",
            "let other: Struct = `struct D { x: u32 }`; describe(b, other)",
        );
    let err = run("check", &pair, 1);
    assert!(
        err.contains("record type of b") && err.contains("record type of other"),
        "{err}"
    );

    let linear = producer.replace("`struct $(concat", "`#[derive(!Discard)] struct $(concat");
    let err = run("check", &linear, 1);
    assert!(err.contains("does not satisfy Discard"), "{err}");
    run(
        "check",
        &linear.replace("describe<T>", "describe<T: ?Discard>"),
        0,
    );
    run("run", src, 43);
}

#[test]
fn computed_trait_bodies_preserve_the_selected_record_and_executed_effects() {
    let project = workspace::Workspace::new();
    let run = |action: &str, src: &str, expected| {
        project.write("main.prvb", src);
        let out = project.run(&[action, "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(expected), "{err}");
        err.into_owned()
    };
    // No derive registration. The producer selects the actual value
    // computed by the helper, even when returned before the record.
    let src = include_str!("../../testkit/tests/source-runs/macro-composed-impl.prvb");
    let item = "`$b $(same_impl(b))`";
    run("run", src, 43);
    run(
        "run",
        &src.replace(item, "let m = same_impl(b); `$m $b`"),
        43,
    );
    let via = src
        .replace(
            "macro fn mirror",
            "fn relay<T>(s: Struct<T>) -> Impl<T: Same> { same_impl(s) }\nmacro fn mirror",
        )
        .replace("$(same_impl(b))", "$(relay(b))");
    run("run", &via, 43);
    let pair=src.replace(item,"let c: Struct = `struct Another { other: u32 }`; `$(same_impl(c)) $b $c $(same_impl(b))`")
        .replace("if a.same(&a)","let d = Another { other: 9u32 }; if d.same(&d) && a.same(&a)");
    run("run", &pair, 43);
    let (defs, _) = src.split_once("fn main()").unwrap();
    let missing = defs.replace(item, "`$(same_impl(b))`");
    let err = run("check", &missing, 1);
    assert!(
        err.contains("implementation receiver must be returned exactly once"),
        "{err}"
    );
    let bad = defs
        .replace(
            "#[derive(mirror)]",
            "struct Opaque { raw: u64 }\n#[derive(mirror)]",
        )
        .replace("tag: u32", "tag: Opaque");
    for bad in [
        bad.clone(),
        bad.replace("{ $fields }", "{ n: u32, $fields }"),
        bad.replace(item, "let _ = same_impl(b); `$b`"),
        bad.replace(item, "let _ = same_impl(s); ``"),
    ] {
        let err = run("check", &bad, 1);
        assert_eq!(err.matches("error[").count(), 1, "{err}");
        assert!(
            err.contains("error[P0271]: Opaque does not implement Same")
                && err.contains("field `tag`")
                && err.contains("main.prvb:34:10"),
            "{err}"
        );
        run("check", &bad.replace("tag: Opaque", "tag: u32"), 0);
    }
    run(
        "check",
        &bad.replace(
            item,
            "if s.fields.is_empty() { `$b $(same_impl(b))` } else { `$b` }",
        ),
        0,
    );
    run("check", &bad.replace("{ $fields }", "{ only: u32 }"), 0);
    run("run", src, 43);
}

#[test]
fn constant_types_report_the_resolved_generic_occurrence() {
    let project = workspace::Workspace::new();
    for ty in ["S", "Option<S>", "[S; 3]", "(bool, S)", "Opts"] {
        let prefix = "macro fn pick<S>(s: Struct<S>, d: ";
        let source = format!(
            "use std::macros::{{Struct, Impl}};\nuse std::logical::{{PartialEquiv, Equiv}}; #[derive(Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)] struct Opts {{ d: u32 }}\n{prefix}{ty}) -> Impl<S> {{ `impl S {{}}` }}\n"
        );
        project.write("main.prvb", &source);
        let out = project.run(&["check", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&out.stderr);
        if let Some(pos) = ty.find('S') {
            assert_eq!(out.status.code(), Some(1), "{err}");
            assert_eq!(err.matches("error[").count(), 1, "{err}");
            assert!(
                err.contains(
                    "error[P0271]: this constant parameter type names a generic parameter"
                ) && err.contains(&format!("main.prvb:3:{}", prefix.len() + pos + 1)),
                "{err}"
            );
        } else {
            assert!(out.status.success(), "{err}");
        }
    }
}

#[test]
fn declaration_views_preserve_the_subject_and_expose_only_the_selected_shape() {
    let project = workspace::Workspace::new();
    let run = |src: &str, expected, message: &str, at: &str| {
        project.write("main.prvb", src);
        let out = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(expected), "{err}");
        assert!(err.contains(message) && err.contains(at), "{err}");
        if expected == 1 {
            assert_eq!(err.matches("error[").count(), 1, "{err}");
        }
    };
    let src = include_str!("../../testkit/tests/source-runs/macro-decl-shape.prvb");
    run(src, 43, "", "");
    run(
        &src.replace("record.fields", "record.variants"),
        1,
        "error[P0203]: `Struct<S>` has no field `variants`",
        "main.prvb:17:32",
    );
    run(
        &src.replace("e.variants", "e.fields"),
        1,
        "error[P0203]: `Enum<S>` has no field `fields`",
        "main.prvb:19:29",
    );
    let reverse = src
        .replace("s.as_struct()", "s.as_enum()")
        .replace("None => match s.as_enum()", "None => match s.as_struct()")
        .replace("record.fields", "record.variants")
        .replace("e.variants", "e.fields")
        .replace(
            "a.arity() == 2usize && b.arity() == 3usize",
            "a.arity() == 3usize && b.arity() == 2usize",
        );
    run(&reverse, 43, "", "");
    run(src, 43, "", "");
}

#[test]
fn assembled_match_proofs_must_cover_every_exit_and_establish_the_actual_relation() {
    let project = workspace::Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-enum-proof.prvb");
    let run = |source: &str, expected, diagnostic: &str, location: &str| {
        project.write("main.prvb", source);
        let out = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(expected), "{err}");
        assert!(err.contains(diagnostic) && err.contains(location), "{err}");
    };
    run(src, 43, "", "");
    run(
        &src.replace("First, Last", "First, Last, Third, Fourth"),
        43,
        "",
        "",
    );
    let proof = "false # (prove!(false <==> $me == $other))";
    for (bad, message, at) in [
        (
            src.replace(proof, "false # (prove!(true <==> $me == $other))"),
            "error[P0312]: cannot prove the function's guarantee",
            "26:5",
        ),
        (
            src.replace("First, Last", "First(u32), Last")
                .replace("Tag::First;", "Tag::First(5u32);"),
            "error[P0312]: cannot prove the function's guarantee",
            "26:5",
        ),
        (
            src.replace(proof, "false"),
            "error[P0272]: expected a written proof for each guarantee on every arm",
            "26:5",
        ),
        (
            src.replace(proof, "false")
                .replace("true # (prove!(true <==> $me == $other))", "true"),
            "error[P0272]: a generated match must return written proof evidence",
            "26:5",
        ),
        (
            src.replace(proof, "false # (_)"),
            "error[P0271]: the template leaves this proof to be found",
            "18:54",
        ),
        (
            src.replace(proof, "false # (true)"),
            "error[P0200]: expected `@(..)`, found `bool`",
            "18:54",
        ),
        (
            src.replace(
                "match &$me { $cases }",
                "let v: bool = match &$me { $cases }; v # (prove!(v <==> $me == $other))",
            ),
            "error[P0272]: a proof arm must return from the generated method",
            "26:5",
        ),
    ] {
        run(&bad, 1, message, &format!("main.prvb:{at}"));
        run(src, 43, "", "");
    }
}

#[test]
fn generated_arm_blocks_keep_local_evidence_and_require_the_enclosing_law() {
    let project = workspace::Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-enum-block-proof.prvb");
    let tail = "r # (prove!(r <==> $me == $other))";
    let run = |source: &str, expected, diagnostic: &str, location: &str| {
        project.write("main.prvb", source);
        let out = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(expected), "{err}");
        assert!(err.contains(diagnostic) && err.contains(location), "{err}");
    };
    run(src, 43, "", "");
    for (bad, message, at) in [
        (
            src.replace(tail, "r # (k)"),
            "error[P0312]: the proof carried by this path no longer establishes the required fact",
            "42:5",
        ),
        (
            src.replace("check($x, $y)", "check($x, $x)"),
            "error[P0312]: cannot prove the function's guarantee",
            "42:5",
        ),
        (
            src.replace(tail, "r # (_)"),
            "error[P0271]: the template leaves this proof to be found",
            "22:38",
        ),
        (
            src.replace(tail, "r").replace("},`;", "} # (k),`;"),
            "error[P0100]: nothing named `k` is in scope",
            "23:34",
        ),
    ] {
        run(&bad, 1, message, &format!("main.prvb:{at}"));
        run(src, 43, "", "");
    }
}

#[test]
fn payload_requirements_follow_the_actual_binding_type_and_borrow() {
    let project = workspace::Workspace::new();
    let src = include_str!("../../testkit/tests/source-runs/macro-payload-witness.prvb");
    let run = |source: &str, expected, diagnostic: &str, location: &str| {
        project.write("main.prvb", source);
        let out = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(expected), "{err}");
        assert!(err.contains(diagnostic) && err.contains(location), "{err}");
        err.into_owned()
    };
    run(src, 43, "", "");
    let separate = src.replace(
        "arms += `$(b.pat) => $g.score(),`;",
        "let body: Expr<u32> = `$g.score()`; arms += `$(b.pat) => $body,`;",
    );
    run(&separate, 43, "", "");
    let missing = src
        .replace("Right(Record)", "Right(u8)")
        .replace("Right(Record { enabled: true })", "Right(2u8)");
    let discarded = missing
        .replace("x.require()", "x.require_with(\"score this payload\")")
        .replace("$g.score()", "0u32");
    let diag = "error[P0271]: field `Right.0` requires `Score`";
    let err = run(&discarded, 1, diag, "main.prvb:26:30");
    assert!(
        err.contains("score this payload") && err.contains("requested here"),
        "{err}"
    );
    for (bad, message, at) in [
        (missing, diag, "26:30"),
        (
            src.replace("?Discard + Score", "Copy + Score"),
            "error[P0271]: field `Right.0` requires `Copy`",
            "26:30",
        ),
        (
            src.replace("let b = v.bind();", "let b = v.bind(); let c = v.bind();")
                .replace("match b.fields", "match c.fields"),
            "error[P0272]: variable variant payload is outside the scope of its declaration",
            "22:5",
        ),
        (
            src.replace("$g.score()", "{ let moved = $g; moved.score() }"),
            "error[P0308]: a value cannot be moved through a shared borrow",
            "22:5",
        ),
    ] {
        run(&bad, 1, message, &format!("main.prvb:{at}"));
        run(src, 43, "", "");
    }
    let generic = src.replace("Impl, Arms","Impl, Generics, Arms")
        .replace("    let mut arms","    let mut gens: Generics = ``; for p in e.generics { gens = `$gens $(p.name): Score,`; }\n    let mut arms")
        .replace("impl Read for S","impl<$gens> Read for S")
        .replace("enum Test {","enum Test<T> {").replace("Right(Record)","Right(T)")
        .replace("let left =", "let left: Test<Record> =");
    run(&generic, 43, "", "");
    run(
        &generic.replace("$(p.name): Score", "$(p.name)"),
        1,
        "error[P0271]: T does not implement Score",
        "main.prvb:27:33",
    );
    run(&generic, 43, "", "");
}

#[test]
fn enum_proof_fold_checks_pair_types_scope_and_each_conjunct() {
    let src = include_str!("../../testkit/tests/source-runs/macro-enum-fold.prvb");
    let project = workspace::Workspace::new();
    let run = |s: &str, expected, diag: &str| {
        project.write("main.prvb", s);
        let out = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(expected), "{err}");
        if expected == 1 {
            assert!(
                err.contains(diag) && err.contains("main.prvb:90:5"),
                "{err}"
            );
        }
    };
    run(src, 43, "");
    let law = "error[P0312]: cannot prove the function's guarantee";
    for (bad, diagnostic) in [
        (
            src.replace("steps = `$steps $step`;", "let _dropped = step;"),
            law,
        ),
        (src.replace("&$left, &$y", "&$left, &$left"), law),
        (
            src.replace("b.fields.get(i)", "b.fields.get(0usize)"),
            "error[P0272]: variable variant payload has a different type here",
        ),
        (
            src.replace("let b = w.bind();", "let b = w.bind(); let c = w.bind();")
                .replace("b.fields.get", "c.fields.get"),
            "error[P0272]: variable variant payload is outside the scope of its declaration",
        ),
    ] {
        run(&bad, 1, diagnostic);
        run(src, 43, "");
    }
}

#[test]
fn explicit_shared_witness_loans_preserve_the_place_requirement() {
    let project = workspace::Workspace::new();
    let src = r#"use std::macros::{Expr, ConstArray, Stmts, Var};
trait Read { fn score(&self) -> u32; }
impl Read for u32 { fn score(&self) -> u32 { self } }
macro fn total(..args: ConstArray<Expr>) -> Expr<u32> {
    let out: Var<u32> = Var::new("out");
    let mut steps: Stmts = ``;
    for a in args {
        let b: Some<|T: Read| -> Expr<T>> = a.require();
        steps += `$out = $out.wrapping_add(Read::score(&$b));`;
    }
    `{let mut $out = 0u32; $steps $out}`
}
fn main() -> u32 { total!(43u32) }
"#;
    let run = |s: &str, expected| {
        project.write("main.prvb", s);
        let out = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(expected), "{err}");
        if expected == 1 {
            assert!(
                err.contains("error[P0272]: an explicit borrow requires a bound place")
                    && err.contains("main.prvb:13:20"),
                "{err}"
            );
        }
    };
    for expr in ["43u32", "42u32.wrapping_add(1u32)"] {
        let invalid = src.replace("total!(43u32)", &format!("total!({expr})"));
        run(&invalid, 1);
        run(&invalid.replace("Read::score(&$b)", "$b.score()"), 43);
        run(
            &src.replace("total!(43u32)", &format!("let n = {expr}; total!(n)")),
            43,
        );
    }
}

#[test]
fn variant_construction_checks_the_descriptor_instantiated_layout_and_law() {
    let src = include_str!("../../testkit/tests/source-runs/macro-enum-duplicate.prvb");
    let project = workspace::Workspace::new();
    let run = |s: &str, expected, message: &str, at: &str| {
        project.write("main.prvb", s);
        let out = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(expected), "{err}");
        assert!(err.contains(message) && err.contains(at), "{err}");
    };
    run(src, 43, "", "");
    for (from, to, diagnostic, at) in [
        (
            "$v($args)",
            "$(v.name)($args)",
            "error[P0209]: `$(v.name)` has type `str`, which is not callable",
            "89:29",
        ),
        (
            "$v($args)",
            "$v($args, false)",
            "error[P0272]: variant `Empty` expects 0 arguments, found 1",
            "96:5",
        ),
        (
            "$v($args)",
            "$v($args, $args)",
            "error[P0272]: variant `One` expects 1 argument, found 2",
            "96:5",
        ),
        (
            "$copy,",
            "false,",
            "error[P0272]: argument 1 of variant `One` has the wrong type",
            "96:5",
        ),
        (
            "args += `$copy,`;",
            "let mut next: Elems = `$copy,`; next += args; args = next;",
            "error[P0312]: the proof carried by this path no longer establishes the required fact",
            "96:5",
        ),
        (
            "$(p.name): Clone",
            "$(p.name)",
            "error[P0271]: T does not implement Clone",
            "99:22",
        ),
    ] {
        run(
            &src.replace(from, to),
            1,
            diagnostic,
            &format!("main.prvb:{at}"),
        );
        run(src, 43, "", "");
    }
    // Rebuild without carrying any of the payload equalities into the
    // arm. Leaving $steps in scope would give prove! the exact fact.
    let implicit = src
        .replace("$steps;", "")
        .replace("args += `$copy,`;", "args += `$p.clone(),`;");
    run(
        &implicit.replace(
            "result # ($law)",
            "let inferred = prove!(result === $me); result # (inferred)",
        ),
        1,
        "error[P0312]: no fact in scope proves what this needs",
        "main.prvb:96:5",
    );
    run(src, 43, "", "");
}

#[test]
fn model_constructors_check_payload_views_and_the_derived_subject() {
    let src = include_str!("../../testkit/tests/source-runs/macro-model-constructor.prvb");
    let run = program_runner();
    run(src, 43, None);
    let append = "models += `model_at(snap!($t)),`;";
    run(
        &src.replace(append, "models += `snap!($t),`;"),
        1,
        Some((
            "error[P0272]: argument 1 of variant `Single` has the wrong type",
            "main.prvb:34:5",
        )),
    );
    run(src, 43, None);
    let reverse = src.replace(
        append,
        "let mut next: Elems = `model_at(snap!($t)),`; next += models; models = next;",
    );
    run(
        &reverse,
        1,
        Some((
            "error[P0272]: argument 1 of variant `Pair` has the wrong type",
            "main.prvb:34:5",
        )),
    );
    let pair = |s: &str| {
        s.replace("u32, bool", "u32, u32")
            .replace("1, false", "1, 2")
    };
    run(
        &pair(&reverse),
        1,
        Some((
            "error[P0200]: the term does not have the expected logical type",
            "main.prvb:34:5",
        )),
    );
    run(&pair(src), 43, None);
    let (head, _) = src.split_once("struct Key").unwrap();
    let unused = format!("{head}fn main() -> u32 {{ 43 }}");
    run(
        &unused.replace("DerivedModel + ", ""),
        1,
        Some((
            "error[P0271]: opening the subject's model requires `DerivedModel`",
            "main.prvb:25:39",
        )),
    );
    run(&unused, 43, None);
    let (decl, _) = src.split_once("fn main").unwrap();
    let manual = format!(
        "{}impl<T> Model for Example<T> {{ type M = bool; logic fn model(_s: Snap<Self>) -> bool {{ true }} }}\nfn main() -> u32 {{ 43 }}",
        decl.replace("derive(Model, inspect)", "derive(inspect)")
    );
    run(
        &manual,
        1,
        Some((
            "error[P0271]: Example does not have the derived model",
            "main.prvb:42:10",
        )),
    );
    run(src, 43, None);
}

#[test]
fn proof_arguments_and_results_keep_their_sites_across_restarts() {
    let src = include_str!("../../testkit/tests/source-runs/macro-logical-method.prvb")
        .replace("h: @(a === b)", "h: @(b === a)")
        .replace("{ h }", "{ symmetry(a, b, h) }")
        + "logic fn symmetry<T>(a: Snap<T>, b: Snap<T>, h: @(b === a)) -> @(a === b) { _ }\n";
    for idle in ["30", "0"] {
        let project = workspace::Workspace::new();
        let run = |source: &str, expected: i32, parts: &[&str]| {
            project.write("main.prvb", source);
            let output = project
                .command(&["run", "--threads", "1", "main.prvb"])
                .env("PROVERB_DAEMON_IDLE", idle)
                .output()
                .unwrap();
            let err = String::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.code(), Some(expected), "{err}");
            assert_eq!(
                err.matches("error[").count(),
                usize::from(expected == 1),
                "{err}"
            );
            for part in parts {
                assert!(err.contains(part), "{part} missing in {err}");
            }
        };
        run(&src, 43, &[]);
        run(
            &src.replace("symmetry(a, b, h)", "symmetry(b, a, h)"),
            1,
            &[
                "error[P0312]: a proof in this definition",
                "main.prvb:9:9",
                "main.prvb:12:10",
                "implementation requested here",
            ],
        );
        run(&src, 43, &[]);
        run(
            &src.replace("symmetry(a, b, h)", "h"),
            1,
            &[
                "error[P0312]: this proof could not be checked against the declared result",
                "main.prvb:9:87",
                "main.prvb:12:10",
                "implementation requested here",
            ],
        );
        run(&src, 43, &[]);
    }
}

#[test]
fn logical_trait_templates_preserve_the_slot_and_check_the_placed_proof() {
    let src = include_str!("../../testkit/tests/source-runs/macro-logical-method.prvb");
    let run = program_runner();
    run(src, 43, None);
    // With a nonempty record, reflexivity cannot replace the given equality.
    run(
        &src.replace("{ h }", "{ let k: @(a === a) = _; k }"),
        1,
        Some((
            "error[P0312]: this proof could not be checked against the declared result",
            "main.prvb:9:110",
        )),
    );
    run(src, 43, None);
    let (definition, _) = src.split_once("#[derive(Law)]").unwrap();
    let unused = format!("{definition}fn main() -> u32 {{ 43 }}\n");
    run(&unused, 43, None);
    for indent in ["    ", "        "] {
        let mismatch = unused.replace(
            &format!("\n{indent}logic fn forward"),
            &format!("\n{indent}fn forward"),
        );
        run(
            &mismatch,
            1,
            Some((
                "error[P0271]: the template does not implement the stated trait",
                "main.prvb:8:6",
            )),
        );
        run(&unused, 43, None);
    }
    run(src, 43, None);
}

#[test]
fn the_selected_logical_method_is_proved_for_the_actual_record() {
    // The two quotations deliberately have identical proof goals. Only the
    // selected site should be blamed when the record stops being empty.
    let src = include_str!("../../testkit/tests/source-runs/macro-selected-law.prvb");
    let run = program_runner();
    run(src, 43, None);
    let field = src.replace("struct Record {}", "struct Record { value: u32 }");
    let failure = "error[P0312]: no fact in scope proves what this needs";
    run(&field, 1, Some((failure, "main.prvb:28:17")));
    run(src, 43, None);
    run(
        &field.replace("if empty", "if !empty"),
        1,
        Some((failure, "main.prvb:20:17")),
    );
    run(&src.replace("if empty", "if !empty"), 43, None);
}

#[test]
fn only_the_whole_record_subject_covers_its_abstract_snapshot() {
    let src = include_str!("../../testkit/tests/source-runs/macro-record-snapshot.prvb");
    let run = program_runner();
    run(src, 43, None);
    // Knowing there is one constructor gives no evidence about its fields.
    run(
        &src.replace("struct Empty {}", "struct Empty { x: u32 }"),
        1,
        Some((
            "error[P0312]: no fact in scope proves what this needs",
            "main.prvb:16:29",
        )),
    );
    run(src, 43, None);
    for invalid in [
        src.replace("Struct", "Decl"),
        src.replace("Struct", "Enum")
            .replace("struct Empty {}", "enum Empty { Unit }"),
        src.replace("S { .. }", "Other { .. }") + "struct Other {}\n",
        src.replace("S { .. }", "S { x, .. }"),
    ] {
        run(
            &invalid,
            1,
            Some((
                "error[P0214]: `_` is not matched by the `match` on `Snap<S>`",
                "main.prvb:15:13",
            )),
        );
        run(src, 43, None);
    }
}

#[test]
fn computed_logical_methods_check_the_spliced_fact_and_the_returned_proof() {
    let src = include_str!("../../testkit/tests/source-runs/macro-computed-law.prvb");
    let run = program_runner();
    run(src, 43, None);
    for (broken, message, site) in [
        (
            src.replace("@(true)", "@(false)"),
            "error[P0312]: no fact in scope proves what this needs",
            "main.prvb:9:5",
        ),
        (
            src.replace("let k: @(a === b) = h", "let k: @(a === a) = _"),
            "error[P0312]: this proof could not be checked against the declared result",
            "main.prvb:13:13",
        ),
        (
            src.replace("let k: @(a === b) = h", "let k = true"),
            "error[P0200]: expected `@(..)`, found `bool`",
            "main.prvb:13:13",
        ),
    ] {
        run(&broken, 1, Some((message, site)));
        run(src, 43, None);
    }
    run(&src.replace("let k: @(a === b) = h", "let k = h"), 43, None);
}

#[test]
fn computed_snapshot_patterns_still_require_a_proof_for_each_subject() {
    let src = include_str!("../../testkit/tests/source-runs/macro-record-snapshot.prvb")
        .replace("Struct, Impl", "Struct, Impl, Stmts")
        .replace("S: DerivedModel", "S: Eq + DerivedModel")
        .replace("    `impl", "    let steps: Stmts = ``;\n    `impl")
        .replace(
            "            match a",
            "            $steps;\n            match a",
        );
    let run = program_runner();
    run(&src, 43, None);
    run(
        &src.replace("struct Empty {}", "struct Empty { value: u32 }"),
        1,
        Some((
            "error[P0312]: no fact in scope proves what this needs",
            "main.prvb:18:29",
        )),
    );
    run(&src, 43, None);
}

#[test]
fn snapshot_field_proofs_use_every_comparison_and_each_fields_evidence() {
    let src = include_str!("../../testkit/tests/source-runs/macro-snapshot-fields.prvb");
    let run = program_runner();
    run(src, 43, None);
    for (broken, message, site) in [
        (
            src.replace("steps = `$steps $step`;", "steps = `$step`;"),
            "error[P0312]: no fact in scope proves what this needs",
            "main.prvb:50:33",
        ),
        (
            src.replace("related($a.$x, $b.$x)", "related($a.$x, $a.$x)"),
            "error[P0312]: no fact in scope proves what this needs",
            "main.prvb:40:5",
        ),
        (
            src.replace("middle: u32", "middle: bool"),
            "error[P0271]: field `middle` requires `Faithful`",
            "main.prvb:59:28",
        ),
    ] {
        run(&broken, 1, Some((message, site)));
        run(src, 43, None);
    }
}

#[test]
fn snapshot_matches_check_both_coverage_and_each_branch_proof() {
    let src = include_str!("../../testkit/tests/source-runs/macro-snapshot-arms.prvb");
    let run = program_runner();
    run(src, 43, None);
    for (broken, message, site) in [
        (
            src.replace("cases = `$cases $arm`;", "cases = `$arm`;"),
            "error[P0272]: generated match does not cover every variant",
            "main.prvb:33:5",
        ),
        (
            src.replace("rhs = `$rhs $no`;", "rhs = `$rhs`;"),
            "error[P0272]: generated match does not cover every variant",
            "main.prvb:33:5",
        ),
        (
            src.replace("let x: @($l === $r)", "let x: @($l === $l)"),
            "error[P0312]: a proof in this definition does not prove the proposition it is passed for",
            "main.prvb:34:9",
        ),
        (
            src.replace("let x: @($l === $r) = _; x", "true"),
            "error[P0272]: the computed expression does not match its hole",
            "main.prvb:33:5",
        ),
    ] {
        run(&broken, 1, Some((message, site)));
        run(src, 43, None);
    }
}

#[test]
fn snapshot_payloads_keep_their_types_and_supply_each_component_proof() {
    let src = include_str!("../../testkit/tests/source-runs/macro-snapshot-payload.prvb");
    let run = program_runner();
    run(src, 43, None);
    for (broken, message) in [
        (
            src.replace("Third(u32, u32)", "Third(u32, bool)"),
            "error[P0272]: variable variant payload has a different type here",
        ),
        (
            src.replace("steps = `$steps $step`;", "steps = `$step`;"),
            "error[P0312]: no fact in scope proves what this needs",
        ),
        (
            src.replace("recover<u32>($x, $y, _)", "recover<u32>($x, $x, _)"),
            "error[P0312]: no fact in scope proves what this needs",
        ),
    ] {
        run(&broken, 1, Some((message, "main.prvb:58:5")));
        run(src, 43, None);
    }
}

#[test]
fn payload_witnesses_check_the_carrier_and_preserve_the_snapshot_view() {
    let src = include_str!("../../testkit/tests/source-runs/macro-snapshot-witness.prvb");
    let run = program_runner();
    run(src, 43, None);
    for (broken, message, site) in [
        (
            src.replace("Third(T, bool)", "Third(T, char)"),
            "error[P0271]: field `Third.1` requires `Faithful`",
            "main.prvb:77:31",
        ),
        (
            src.replace("b.fields.get(i)", "b.fields.get(0usize)"),
            "error[P0272]: variable variant payload has a different type here",
            "main.prvb:66:5",
        ),
        (
            src.replace("steps = `$steps $step`;", "steps = `$step`;"),
            "error[P0312]: no fact in scope proves what this needs",
            "main.prvb:66:5",
        ),
        (
            src.replace("let part: Expr<Prop> = `related($left, $y)`;", "let raw: Some<|T: Faithful + Eq + PartialEq| -> Expr<T>> = x.require(); let part: Expr<Prop> = `related($raw, $y)`;"),
            "error[P0200]: expected `Snap<_>`, found `expression type of raw`",
            "main.prvb:47:133",
        ),
    ] {
        run(&broken, 1, Some((message, site)));
        run(src, 43, None);
    }
    let ordinary = include_str!("../../testkit/tests/source-runs/macro-expression-witness.prvb");
    run(
        &ordinary.replace("Expr<T>", "Expr<Snap<T>>"),
        1,
        Some((
            "error[P0271]: give `require` a static Expr target",
            "main.prvb:13:51",
        )),
    );
    run(ordinary, 43, None);
}

#[test]
fn array_identity_uses_the_declared_element_law_even_at_length_zero() {
    let src = include_str!("../../testkit/tests/source-runs/macro-structural-array.prvb");
    let run = program_runner();
    run(src, 43, None);
    run(
        &src.replace("model(b)", "model(a)"),
        1,
        Some((
            "error[P0312]: a proof in this definition does not prove the proposition it is passed for",
            "main.prvb:6:1",
        )),
    );
    run(src, 43, None);
    let missing = src.replace("flags: [u8; 0]", "flags: [Missing; 0]")
        + "\n#[derive(Model(derive(PartialEquiv, Equiv)), PartialEq, Eq)]\nstruct Missing { value: u32 }\n";
    run(
        &missing,
        1,
        Some((
            "error[P0271]: field `flags` requires `Structural`",
            "main.prvb:5:38",
        )),
    );
    run(
        &missing.replace("PartialEq, Eq)]", "PartialEq, Eq, Structural)]"),
        43,
        None,
    );
    run(
        &src.replace("flags: [u8; 0]", "flags: [Option<bool>; 2]"),
        43,
        None,
    );
    run(src, 43, None);
}

#[test]
fn failed_options_do_not_blame_nested_model_comparisons() {
    let src = include_str!("../../testkit/tests/source-runs/macro-structural-options.prvb");
    let run = program_runner();
    run(src, 43, None);
    let short = src.replacen("[7u32, 43u32]", "[7u32]", 1);
    run(
        &short,
        1,
        Some((
            "error[P0200]: expected `[u32; 2]`, found `[u32; 1]`",
            "main.prvb:24:26",
        )),
    );
    run(src, 43, None);
}

#[test]
fn failed_options_preserve_unrelated_missing_relation_errors() {
    let src = include_str!("../../testkit/tests/source-runs/macro-array-options.prvb");
    let short = src.replace("[1u32, 2u32]", "[1u32]");
    let unrelated = "
#[derive(Model)]
struct Other { n: u32 }
logic fn unrelated(a: <Option<Other> as Model>::M, b: <Option<Other> as Model>::M) -> Prop { a == b }
";
    let project = workspace::Workspace::new();
    let check = |source: &str, wrong_length: bool, missing_relation: bool| {
        project.write("main.prvb", source);
        let output = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        let count = usize::from(wrong_length) + usize::from(missing_relation);
        assert_eq!(
            output.status.code(),
            Some(if count == 0 { 43 } else { 1 }),
            "{err}"
        );
        assert_eq!(err.matches("error[").count(), count, "{err}");
        assert_eq!(
            err.contains("error[P0200]: expected `[u32; 2]`, found `[u32; 1]`"),
            wrong_length,
            "{err}"
        );
        assert_eq!(
            err.contains("error[P0206]: `==` is not defined for `<Option<Other> as Model>::M`"),
            missing_relation,
            "{err}"
        );
    };
    check(src, false, false);
    check(&short, true, false);
    check(&format!("{short}{unrelated}"), true, true);
    check(&format!("{src}{unrelated}"), false, true);
    check(src, false, false);
}

#[test]
fn return_proofs_read_borrowed_payloads_before_release() {
    let src = include_str!("../../testkit/tests/source-runs/borrowed-enum-proof.prvb");
    let run = program_runner();
    run(src, 43, None);
    let swapped = src.replace("Value::B(snap!(y)), ok", "Value::B(snap!(x)), ok");
    run(&swapped, 1, Some(("error[P0312]", "main.prvb:25:17")));
    run(src, 43, None);

    let write = "enum Pair { Both(u32, u32), Empty }
logic fn changed(x: Snap<u32>, h: @(<u32 as Model>::model(x) === 47)) -> @(true) { _ }
fn read(p: &mut Pair) -> (r: u32) gives(@(true)) {
    match &mut p {
        Pair::Both(a, _) => { a = 47u32; a # (changed(snap!(a), _)) },
        Pair::Empty => 0u32 # (prove!(true)),
    }
}
fn main() -> u32 { let mut x = Pair::Both(43u32, 7u32); read(&mut x) }
";
    run(write, 47, None);
    let stale = write.replace("a = 47u32", "a = 43u32");
    run(&stale, 1, Some(("error[P0312]", "main.prvb:5:42")));
    run(write, 47, None);
}

#[test]
fn logical_constructors_check_the_payload_view_and_the_reconstructed_value() {
    let src = include_str!("../../testkit/tests/source-runs/macro-snapshot-constructor.prvb");
    let run = program_runner();
    run(src, 43, None);
    let at = "main.prvb:20:5";
    run(
        &src.replace("snap!($t)", "$t"),
        1,
        Some(("argument 1 of variant `Single` has the wrong type", at)),
    );
    run(
        &src.replace("snap!($t),", "snap!($t), snap!($t),"),
        1,
        Some(("variant `Single` expects 1 argument, found 2", at)),
    );
    let reversed = src.replace(
        "args += `snap!($t),`;",
        "let next: Elems = `snap!($t),`; args = next + args;",
    );
    run(
        &reversed,
        1,
        Some(("argument 1 of variant `Pair` has the wrong type", at)),
    );
    let same_types = |s: &str| {
        s.replace("Pair(u32, bool)", "Pair(u32, u32)")
            .replace("1, false", "1, 5")
    };
    run(&same_types(&reversed), 1, Some(("error[P0312]", at)));
    run(&same_types(src), 43, None);
    run(src, 43, None);

    // A generic proof can require the relation promised for the model.
    // The method being generated cannot supply its own dictionary.
    let projected = format!(
        "use std::logical::{{ModelOf, PartialEquiv}};\n{}",
        src.replace(
            "trait Visit {",
            "trait Visit: Model where ModelOf<Self>: PartialEquiv {"
        )
        .replace(
            "-> @(true) {",
            "-> @(true) where ModelOf<T>: PartialEquiv {"
        )
        .replace(
            "derive(inspect)",
            "derive(Model(derive(PartialEquiv)), inspect)"
        )
    );
    run(&projected, 43, None);
    let site = "main.prvb:19:38";
    let missing = projected.replace(" where ModelOf<Self>: PartialEquiv", "");
    run(&missing, 1, Some(("does not satisfy `PartialEquiv`", site)));
    let circular = projected.replace("seen<T>", "seen<T: Visit>");
    run(&circular, 1, Some(("does not satisfy `Visit`", site)));
    run(&projected, 43, None);
}

#[test]
fn structural_evidence_is_required_before_any_reader_runs() {
    let run = program_runner();
    for (declaration, site) in [
        (
            "struct User { #[attr(Data { n: 2u32 })] id: u64 }",
            "main.prvb:5:22",
        ),
        (
            "macro fn scale<S>(s: Struct<S>, o: Data) -> Impl<S> { `impl S {}` }",
            "main.prvb:5:33",
        ),
    ] {
        let source = format!(
            "use std::logical::{{PartialEquiv, Equiv}};\nuse std::macros::{{Struct, Impl}};\n\
             #[derive(Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal)]\n\
             struct Data {{ n: u32 }}\n{declaration}\nfn main() -> u32 {{ 43u32 }}"
        );
        let fixed = source.replace("Literal)]", "Literal, Structural)]");
        run(&fixed, 43, None);
        run(
            &source,
            1,
            Some(("error[P0271]: Data is not Structural", site)),
        );
        run(&fixed, 43, None);
    }
}

#[test]
fn named_scalar_derives_use_formal_order_and_invalidate_on_value_changes() {
    let run = program_runner();
    let source = r#"use std::macros::{Struct, Impl};
macro fn pick<S>(s: Struct<S>, d: u32, on: bool) -> Impl<S> {
    let result = if on { d } else { 0u32 };
    `impl S { fn chosen() -> u32 { $result } }`
}
#[derive(pick(on = true, d = 43u32))]
struct Item { value: bool }
fn main() -> u32 { Item::chosen() }"#;
    run(source, 43, None);
    run(&source.replace("43u32", "7u32"), 7, None);
    run(&source.replace("true", "false"), 0, None);
    for (args, message) in [
        ("on = true", "option d is not given"),
        (
            "d = 1u32, on = true, d = 2u32",
            "this macro option is given twice",
        ),
        (
            "on = true, d = 1u32, x = false",
            "no scalar parameter named x",
        ),
        (
            "1u32, true",
            "arguments of a macro in a derive list are written key = value",
        ),
    ] {
        run(
            &source.replace("on = true, d = 43u32", args),
            1,
            Some((message, "main.prvb:6:")),
        );
    }
    run(source, 43, None);
}

#[test]
fn blanket_implementation_survives_edits_without_opting_in_to_a_derive() {
    let run = program_runner();
    let src = "trait Count { fn count(&self) -> u32; }\n\
               impl<T> Count for T { fn count(&self) -> u32 { 43u32 } }\n\
               fn read<T>(x: &T) -> u32 { x.count() }\n\
               fn main() -> u32 { let x = true; read(&x) }";
    run(src, 43, None);
    run(&src.replace("43u32", "7u32"), 7, None);
    run(
        &src.replace("impl<T>", "derive impl<T>"),
        1,
        Some(("`derive impl` is no longer supported", "main.prvb:2:1")),
    );
    run(src, 43, None);
}

#[test]
fn blanket_methods_keep_their_trait_identity() {
    let run = program_runner();
    let first = "trait Count { fn count(&self) -> u32; }\nimpl<T> Count for T { fn count(&self) -> u32 { 43u32 } }\n";
    let second = first.replace("Count", "Tally").replace("43u32", "7u32");
    let main = "fn main() -> u32 { true.count() }";
    run(&format!("{first}{main}"), 43, None);
    for src in [
        format!("{first}{second}{main}"),
        format!("{second}{first}{main}"),
    ] {
        run(
            &src,
            1,
            Some((
                "error[P0219]: `bool` has 2 methods named `count`",
                "main.prvb:5:",
            )),
        );
    }
    run(&format!("{second}{main}"), 7, None);
}

#[test]
fn an_earlier_user_derive_supplies_evidence_to_a_template() {
    let src = include_str!("../../testkit/tests/source-runs/macro-pending-options.prvb");
    let src = src
        .replace("fn offset() -> u32", "fn offset(x: &Options) -> u32")
        .replace("$(opts.offset)", "x.weight()")
        .replace("Client::offset()", "Client::offset(&opts)");
    let run = program_runner();
    run(&src, 80, None);
    // Reading the same implementation while computing it would create
    // a cycle. A repaired edit must restore the dependent method.
    let (weight, _) = src.split_once("macro fn attach").unwrap();
    let cycle = weight
        .replace("let v =", "let _v =")
        .replace("weight(&self)", "weight(&self, x: &Options)")
        .replace("            $v", "            x.weight(&x)");
    run(
        &format!("{cycle}fn main() {{}}"),
        1,
        Some((
            "error[P0271]: a declaring macro depends on a generated method",
            "main.prvb:18:13",
        )),
    );
    run(&src, 80, None);
}

#[test]
fn a_fixed_const_parameter_is_rejected_even_without_a_call() {
    program_runner()(
        "use std::macros::Expr; macro fn first<T: Copy, const N: usize>(x: Expr<[T; N]>) -> Expr<usize> { `{ let _v = $x; N }` }\nfn main() -> u32 { 0u32 }",
        1,
        Some((
            "a fixed expression macro cannot have a const parameter",
            "main.prvb:1:",
        )),
    );
}

#[test]
fn placed_overflow_reports_the_call_and_the_template() {
    program_runner()(
        "use std::macros::Expr; macro fn inc(x: Expr<u32>) -> Expr<u32> {\n    `{ let v = $x; v + 1u32 }`\n}\nfn f(n: u32) -> u32 { inc!(n) }\nfn main() -> u32 { f(1u32) }",
        1,
        Some(("template of macro `inc`", "main.prvb:2:5")),
    );
}

#[test]
fn generated_calls_require_an_exact_precondition() {
    let src = include_str!("../../testkit/tests/source-runs/macro-proof-parameter.prvb");
    let source = format!(
        "fn require(x: bool) needs(@(x)) {{}}\n{}",
        src.replace("let q: @(a) = k;", "require(a);")
    );
    let run = program_runner();
    run(&source, 43, None);
    // Ordinary search can derive x || x from x. Placement cannot.
    run(
        "fn require(x: bool) needs(@(x || x)) {}\n         fn check(a: bool, k: @(a)) { require(a); }\n         fn main() -> u32 { check(true, _); 43u32 }",
        43,
        None,
    );
    run(
        &source.replace("needs(@(x))", "needs(@(x || x))"),
        1,
        Some(("error[P0312]", "matching fact in scope")),
    );
}

#[test]
fn generated_arithmetic_cannot_search_for_a_bounds_proof() {
    let src = include_str!("../../testkit/tests/source-runs/macro-proof-parameter.prvb");
    let src = src
        .replace("y: bool", "y: u32")
        .replace("b: bool", "b: u32")
        .replace("true, false", "true, 43u32")
        .replace("if b { 7u32 } else { $(43u32) }", "b + 0u32");
    let run = program_runner();
    run(&src.replace("b + 0u32", "b.wrapping_add(0u32)"), 43, None);
    run(&src, 1, Some(("error[P0312]", "matching fact in scope")));
    run(
        "fn plus(b: u32) -> u32 { b + 0u32 by linear } fn main() -> u32 { plus(43) }",
        43,
        None,
    );
    run(
        &src.replace("b + 0u32", "b + 0u32 by linear"),
        1,
        Some(("error[P0312]", "matching fact in scope")),
    );
}

#[test]
fn generated_local_proof_holes_use_only_matching_facts() {
    let src = include_str!("../../testkit/tests/source-runs/macro-proof-parameter.prvb");
    let run = program_runner();
    let src = src
        .replace("{Struct, Impl}", "{Struct, Impl, Stmts}")
        .replace(
            "trait Choose",
            "fn yes() -> (r: bool) gives(@(r)) { true }\ntrait Choose",
        )
        .replace(
            "`impl Choose",
            "let steps: Stmts = `let x # h = yes(); let q: @(x) = _;`;\n    `impl Choose",
        )
        .replace("let q: @(a) = k;", "$steps;");
    run(&src, 43, None);
    run(
        &src.replace("q: @(x)", "q: @(x || x)"),
        1,
        Some(("error[P0312]", "matching fact in scope")),
    );
}

#[test]
fn generated_logic_calls_require_exact_preconditions() {
    let src = include_str!("../../testkit/tests/source-runs/macro-computed-law.prvb")
        .replace(
            "trait Law",
            "logic fn require(p: Prop) -> Prop needs(@(p)) { p }\ntrait Law",
        )
        .replace("let k:", "let _v = require(a === b); let k:");
    let run = program_runner();
    run(&src, 43, None);
    run(
        &src.replace("needs(@(p))", "needs(@(p || p))"),
        1,
        Some(("error[P0312]", "matching fact in scope")),
    );
}

#[test]
fn item_generators_compute_names_from_all_subject_views() {
    let run = program_runner();
    let src = r#"
use std::macros::{Enum, Items, Name, concat};
fn suffix(name: Name) -> Name { concat(name, "Tag") }
macro fn tags<S>(e: Enum<S>) -> Items {
    let n = suffix(e.name);
    `struct $n { v: u32 }`
}
#[derive(tags)]
enum Color { Red, Blue(u32) }
fn main() -> u32 { ColorTag { v: 43u32 }.v }
"#;
    run(src, 43, None);
    run(&src.replace("Enum", "Decl"), 43, None);
    run(
        &src.replace("suffix(e.name)", "concat(e.name, \"Tag\")"),
        43,
        None,
    );
}

#[test]
fn forwarded_bodies_keep_locals_separate_from_the_copied_signature() {
    let run = program_runner();
    let src = r#"
use std::macros::{Fn, Name};
const ONE: u32 = 1u32;
fn note(_v: u32) {}
fn tick() {}
macro fn wrap(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) {
        let r = $f($(f.arguments));
        tick();
        r
    }`
}
fn identity(r: u32) -> u32 { r }
wrap!("wrapped", identity);
fn main() -> u32 { wrapped(43u32) }
"#;
    run(src, 43, None);
    run(&src.replace("tick();", "note(ONE);"), 43, None);
    run(&src.replace("tick();", "while false { tick(); }"), 43, None);
    run(
        &src.replace("let r = $f", "let r = 3u32; let answer = $f")
            .replace("        r\n", "        answer\n"),
        43,
        None,
    );
}

#[test]
fn declaration_results_run_the_body_before_publishing_any_names() {
    let src = r#"
use std::macros::{Enum, Items, Error, concat};
macro fn tags<S>(e: Enum<S>) -> Result<Items, Error> {
    let mut out: Items = ``;
    for v in e.variants {
        let n = concat(v.name, "Tag");
        out += `struct $n { value: u32 }`;
    }
    Ok(out)
}
#[derive(tags)]
enum Color { Red, Blue(u32) }
fn main() -> u32 {
    let r = RedTag { value: 42u32 };
    BlueTag { value: r.value.wrapping_add(1u32) }.value
}
"#;
    let run = program_runner();
    run(src, 43, None);
    let refused = src
        .split_once("fn main()")
        .unwrap()
        .0
        .replace("Ok(out)", "Err(Error::at(e, \"rejected after iteration\"))");
    run(&refused, 1, Some(("rejected after iteration", "main.prvb")));
    run(src, 43, None);
}

#[test]
fn item_generators_publish_computed_free_functions() {
    let run = program_runner();
    let src = r#"
use std::macros::{Enum, Items, Name, concat};
fn suffix(name: Name) -> Name { concat(name, "Tag") }
macro fn tags<S>(e: Enum<S>) -> Items {
    let n = suffix(e.name);
    `fn $n(value: u32) -> u32 {
        let mut i = value;
        while i < 43u32 { i = i.wrapping_add(1u32); }
        i
    }`
}
#[derive(tags)]
enum Color { Red, Blue(u32) }
fn main() -> u32 { ColorTag(42u32) }
"#;
    run(src, 43, None);
    run(&src.replace("Enum", "Decl"), 43, None);
    run(
        &src.replace("Enum", "Struct")
            .replace("enum Color { Red, Blue(u32) }", "struct Color { v: u32 }"),
        43,
        None,
    );
    let single = src.replace("Items", "Fn");
    run(&single, 43, None);
    let fallible = single
        .replace("Fn, Name", "Fn, Name, Error")
        .replace("-> Fn {", "-> Result<Fn, Error> {")
        .replace("`fn $n", "let out: Fn = `fn $n")
        .replace("}`", "}`; Ok(out)");
    run(&fallible, 43, None);
}

#[test]
fn generated_getters_inherit_the_subject_parameters() {
    let (producer, _) = include_str!("../../testkit/tests/source-runs/macro-getters.prvb")
        .split_once("#[derive(getters)]")
        .unwrap();
    let run = program_runner();
    run(
        &format!(
            "{producer}{}",
            r#"
#[derive(getters)]
struct Pair<T, const N: usize> { first: T, rest: [u32; N] }
fn read<T, const N: usize>(p: &Pair<T, N>) -> &T { &p.get_first() }
fn main() -> u32 {
    let p: Pair<u32, 2> = Pair { first: 40u32, rest: [3u32, 7u32] };
    let r = &p.get_rest();
    read(&p).wrapping_add(r[0usize])
}"#
        ),
        43,
        None,
    );
}

#[test]
fn free_generators_compute_names_with_the_guest_evaluator() {
    let src = r#"use std::macros::{Fn, Name, Struct, concat};
fn prefix(n: Name) -> Name { concat("new_", n) }
macro fn make(n: Name) -> Fn {
    let name = prefix(n);
    `fn $name() -> u32 { 43u32 }`
}
macro fn tag() -> Struct {
    let name = concat("My", "Tag");
    `struct $name {}`
}
make!("answer");
tag!();
fn main() -> u32 { let _tag = MyTag {}; new_answer() }"#;
    let run = program_runner();
    run(src, 43, None);
    run(
        &src.replace("answer", "count").replace("43u32", "42u32"),
        42,
        None,
    );
}

#[test]
fn generated_search_cannot_prove_a_placed_goal() {
    let src = include_str!("../../testkit/tests/source-runs/macro-function-fact.prvb");
    let src = format!("use std::proof::search;\n{src}");
    let run = program_runner();
    run(&src, 43, None);
    let goal = "prove!(x === 43u32 || x === 43u32) by search;";
    run(
        &src.replace("prove!(x === 43u32);", goal),
        1,
        Some(("error[P0312]", "matching fact in scope")),
    );
}

#[test]
fn generated_logic_prove_uses_the_stated_fact() {
    let src = include_str!("../../testkit/tests/source-runs/macro-computed-law.prvb");
    let src = src.replace("let k:", "let proof = prove!(a === b); let k:");
    let run = program_runner();
    run(&src, 43, None);
    run(
        &src.replace("prove!(a === b)", "prove!(a === b || a === b)"),
        1,
        Some(("error[P0312]", "matching fact in scope")),
    );
}

#[test]
fn derived_clone_preserves_the_field_model_without_assuming_snapshot_equality() {
    let src = r#"
pub struct Key { id: u32, display: u32 }
impl Model for Key {
    type M = Nat;
    logic fn model(s: Snap<Key>) -> Nat { <u32 as Model>::model(s.id) }
}
impl Clone for Key {
    fn clone(&self) -> (r: Self) gives(@(r === self)) {
        Key { id: self.id, display: 43u32 }
    }
}
#[derive(Model, Clone)]
struct Pair { first: Key, second: Key }
fn main() -> u32 {
    let p = Pair { first: Key { id: 3, display: 7 }, second: Key { id: 5, display: 8 } };
    let q = p.clone();
    if q.first.id == 3 && q.second.id == 5 && q.first.display == 43 {
        q.second.display
    } else { 1u32 }
}
"#;
    program_runner()(src, 43, None);
}

#[test]
fn generated_logic_prove_in_a_spliced_arm_requires_an_exact_fact() {
    let src = include_str!("../../testkit/tests/source-runs/macro-snapshot-arms.prvb");
    let src = src.replace(
        "let x: @($l === $r) = _; x",
        "let x: @($l === $r) = _; let proof = prove!($l === $r); x",
    );
    let run = program_runner();
    run(&src, 43, None);
    run(
        &src.replace("prove!($l === $r)", "prove!($l === $r || $l === $r)"),
        1,
        Some(("error[P0312]", "matching fact in scope")),
    );
    run(&src, 43, None);
}

#[test]
fn guest_declaration_name_only_items_run_helpers() {
    let source = r#"
use std::macros::{Items, Name, concat};
fn suffix(n: Name) -> Name { concat(n, "Value") }
fn select(n: Name, enabled: bool) -> Items {
    if enabled { return `struct $n { n: u32 }`; }
    `struct Hidden {}`
}
macro fn build(n: Name) -> Items {
    let output = suffix(n);
    select(output, true)
}
build!("Answer");
fn main() -> u32 { AnswerValue { n: 43u32 }.n }
"#;
    program_runner()(source, 43, None);
}

#[test]
fn guest_declaration_enum_variants_follow_a_loop_over_the_subject() {
    let src = r#"
use std::macros::{Enum, Name, Variant, Variants, concat};
fn label(n: Name) -> Name { concat(n, "Tag") }
macro fn tags<S>(e: Enum<S>) -> Enum {
    let name = label(e.name);
    let mut variants: Variants = ``;
    for v in e.variants {
        let unit: Variant = `$(v.name)(u32),`;
        variants += `$unit`;
    }
    `enum $name { $variants }`
}
#[derive(tags)] enum Color { Red, Blue(u32) }
fn main() -> u32 {
    match ColorTag::Blue(43u32) { ColorTag::Red(_) => 0u32, ColorTag::Blue(n) => n }
}
"#;
    let run = program_runner();
    run(src, 43, None);
    run(&src.replace("Blue", "Green"), 43, None);
}

#[test]
fn guest_declaration_preserves_mixed_item_lists() {
    let src = include_str!("../../testkit/tests/source-runs/macro-fragments.prvb");
    program_runner()(src, 43, None);
}

#[test]
fn guest_declaration_rejects_fields_in_variant_lists() {
    let src = r#"
use std::macros::{Field, Variants};
fn bad(slot: Field) -> Variants { `$slot` }
fn main() -> u32 { 43u32 }
"#;
    program_runner()(src, 1, Some(("error[P0200]", "slot")));
}

#[test]
fn generated_logic_explicit_entries_cannot_bypass_exact_preconditions() {
    let src = include_str!("../../testkit/tests/source-runs/macro-computed-law.prvb")
        .replace(
            "trait Law",
            "logic fn require(p: Prop) -> Prop needs(@(p)) { p }\ntrait Law",
        )
        .replace("let k:", "let _v = require(a === b) # (_); let k:");
    let run = program_runner();
    run(&src, 43, None);
    run(
        &src.replace("needs(@(p))", "needs(@(p || p))"),
        1,
        Some(("error[P0312]", "matching fact in scope")),
    );
}

#[test]
fn generated_logic_applications_cannot_search_for_a_premise() {
    let src = include_str!("../../testkit/tests/source-runs/macro-computed-law.prvb").replace(
        "let k:",
        "let id: @((a === b) ==> (a === b)) = |x| x; let _v = id(_); let k:",
    );
    let run = program_runner();
    run(&src, 43, None);
    run(
        &src.replace(
            "((a === b) ==> (a === b))",
            "((a === b || a === b) ==> (a === b || a === b))",
        ),
        1,
        Some(("error[P0312]", "matching fact in scope")),
    );
}

#[test]
fn cloned_variants_transport_model_equality_across_each_payload() {
    let src = r#"
pub struct Key { id: u32, display: u32 }
impl Model for Key {
    type M = Nat;
    logic fn model(s: Snap<Key>) -> Nat { <u32 as Model>::model(s.id) }
}
impl Clone for Key {
    fn clone(&self) -> (r: Self) gives(@(r === self)) {
        Key { id: self.id, display: 43u32 }
    }
}
#[derive(Model, Clone)]
enum Choice<T> { Empty, Single(T), Many(T, bool, T) }
fn main() -> u32 {
    let a = Choice::Many(Key { id: 3, display: 7 }, true, Key { id: 5, display: 8 });
    match a.clone() {
        Choice::Many(x, flag, y) => {
            if flag && x.id == 3 && y.id == 5 && x.display == 43 { y.display } else { 0u32 }
        },
        _ => 1u32,
    }
}
"#;
    let run = program_runner();
    run(src, 43, None);
    run(&src.replace("a.clone()", "a"), 0, None);
}

#[test]
fn generated_runtime_calls_need_exact_ordinary_proof_arguments() {
    let src = include_str!("../../testkit/tests/source-runs/macro-proof-parameter.prvb")
        .replace(
            "trait Choose",
            "logic fn read(p: Prop, h: @(p)) -> Prop { p }\ntrait Choose",
        )
        .replace("let q:", "let _v = read(a, _); let q:");
    let run = program_runner();
    run(&src, 43, None);
    run(
        &src.replace("read(a, _)", "read(a || a, _)"),
        1,
        Some(("error[P0312]", "matching fact in scope")),
    );
}

#[test]
fn generated_local_prove_needs_the_fact_even_with_a_strategy() {
    let src = include_str!("../../testkit/tests/source-runs/macro-proof-parameter.prvb");
    let src = format!(
        "use std::proof::search;\n{}",
        src.replace("let q: @(a) = k;", "let q = prove!(a);")
    );
    let run = program_runner();
    run(&src, 43, None);
    run(
        &src.replace("prove!(a)", "prove!(a || a)"),
        1,
        Some(("error[P0312]", "matching fact in scope")),
    );
    run(
        &src.replace("prove!(a)", "prove!(a || a) by search"),
        1,
        Some(("error[P0272]", "requiring additional evidence")),
    );
}

#[test]
fn guest_declaration_names_unit_variants_without_payload_parentheses() {
    let src = r#"
use std::macros::{Enum, Variant, Variants, concat};
macro fn tags<S>(e: Enum<S>) -> Enum {
    let name = concat(e.name, "Tag");
    let mut variants: Variants = ``;
    for v in e.variants {
        let unit: Variant = `$(v.name),`;
        variants += `$unit`;
    }
    `enum $name { $variants }`
}
#[derive(tags)] enum Event { Idle, Read(u32) }
fn main() -> u32 {
    match EventTag::Read { EventTag::Idle => 0u32, EventTag::Read => 43u32 }
}
"#;
    let run = program_runner();
    run(src, 43, None);
    run(&src.replace("Read", "Write"), 43, None);
    run(
        &src.replace(
            "variants += `$unit`;",
            "let alias: Variants = `$unit`; variants += `$alias`;",
        ),
        43,
        None,
    );
    run(
        &src.replace("$(v.name)", "$(1u32)").replace(
            "match EventTag::Read { EventTag::Idle => 0u32, EventTag::Read => 43u32 }",
            "43u32",
        ),
        1,
        Some(("error[P0200]", "expected `Name`")),
    );
}

#[test]
fn stored_snapshot_elements_require_the_exact_payload_type_and_view() {
    let src = include_str!("../../testkit/tests/source-runs/macro-snapshot-constructor.prvb")
        .replace("a: Snap<T>, b: Snap<T>, h: @(a === b)", "_b: Snap<T>")
        .replace("Enum, Impl", "Enum, Stmts, Impl")
        .replace("let mut args:", "let mut steps: Stmts = ``; let mut args:")
        .replace(
            "args += `snap!($t),`;",
            "let arg: Var<Any> = Var::new(\"arg\"); steps += `let $arg = snap!($t);`; args += `$arg,`;",
        )
        .replace("=> true # (seen<S>(snap!($me), $value, _)),", "=> { $steps; true # (seen<S>($value)) },");
    let run = program_runner();
    run(&src, 43, None);
    run(
        &src.replace(
            "args += `$arg,`;",
            "let mut rev: Elems = `$arg,`; rev += args; args = rev;",
        ),
        1,
        Some((
            "error[P0272]",
            "argument 1 of variant `Pair` has the wrong type",
        )),
    );
    run(
        &src.replace("Expr<Snap<S>>", "Expr<S>").replace(
            "true # (seen<S>($value))",
            "let built = $value; true # (seen<S>(snap!(built)))",
        ),
        1,
        Some(("error[P0272]", "invalid variable type substitution")),
    );
}

#[test]
fn record_snapshots_and_models_use_each_fields_declared_view() {
    let src = include_str!("../../testkit/tests/source-runs/macro-duplicate-record.prvb")
        .replace("trait Duplicate:", r#"use std::logical::ModelOf;
open logic fn project<T: Model>(x: Snap<T>) -> ModelOf<T> { <T as Model>::model(x) }
logic fn same<T: Model>(x: ModelOf<T>) -> @(x === x) { _ }
logic fn identical<T>(x: Snap<T>) -> @(x === x) { _ }
trait Duplicate:"#)
        .replace("S: DerivedModel", "S: DerivedModel + Model")
        .replace("T: Duplicate|", "T: Duplicate + Model|")
        .replace("let mut inits:", "let mut snaps: Inits = ``; let mut models: Inits = ``; let mut inits:")
        .replace("inits +=", "snaps += `$field: snap!($me.$f),`; models += `$field: project(snap!($me.$f)),`; inits +=")
        .replace("let $result =", r#"
            let snapshot: Snap<S> = S { $snaps };
            let view: ModelOf<S> = S { $models };
            let _a: @(snapshot === snap!($me)) = identical<S>(snap!($me));
            let _b: @(view === project(snap!($me))) = same<S>(project(snap!($me)));
            let $result ="#);
    let run = program_runner();
    run(&src, 43, None);
    for (from, to) in [
        ("S { $snaps }", "S { $models }"),
        ("S { $models }", "S { $snaps }"),
        ("S { $inits }", "S { $models }"),
    ] {
        run(
            &src.replace(from, to),
            1,
            Some((
                "error[P0272]",
                "the computed expression does not match its hole",
            )),
        );
    }
}
