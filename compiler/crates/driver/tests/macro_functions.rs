//! An imported generator copies a declaration from another library. Both
//! references must survive aliases, shadowing and a changed contract.
#[path = "common/workspace.rs"]
mod workspace;

use std::fs;
use workspace::Workspace;

fn run(project: &Workspace, expected: i32, failure: Option<(&str, &str)>) {
    let output = project.run(&["run", "app", "--backend", "cranelift", "--threads", "1"]);
    let err = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(expected), "{err}");
    if let Some((code, source)) = failure {
        assert!(
            err.contains(code) && err.replace('\\', "/").contains(source),
            "{err}"
        );
    }
}

fn three_packages() -> Workspace {
    let project = Workspace::new();
    for library in ["values", "tools", "app"] {
        fs::create_dir_all(project.0.join(library).join("src")).unwrap();
    }
    for library in ["values", "tools"] {
        project.write(
            &format!("{library}/Proverb.toml"),
            format!("[package]\nname = \"{library}\"\n"),
        );
    }
    project.write(
        "app/Proverb.toml",
        r#"manifest-version = 1
[package]
name = "app"

[dependencies]
tools = { path = "../tools" }
values = { path = "../values" }
"#,
    );
    project
}

#[test]
fn an_imported_generator_can_refuse_an_argument_then_recover_without_a_stale_sibling() {
    let project = three_packages();
    let generator = r#"use std::macros::{Fn, Name, Error, concat};
pub macro fn choose(name: Name, f: Fn, enabled: bool) -> Result<Fn, Error> {
    let output: Fn = `fn $name $(f.signature) { $f($(f.arguments)) }`;
    if !enabled { return Err(Error::at(f, concat("refused ", f.name))); }
    Ok(output)
}
"#;
    let app = r#"use tools::choose as pick;
use values::answer as original;
fn answer() -> u32 { 1u32 }
pick!("selected", original, true);
fn main() -> u32 { selected() }
"#;
    project.write("tools/src/lib.prvb", generator);
    project.write("values/src/lib.prvb", "pub fn answer() -> u32 { 43u32 }");
    project.write("app/src/main.prvb", app);
    run(&project, 43, None);
    let rejected = app
        .replace("original, true", "original, false")
        .replace("fn main", "fn selected() -> u32 { 9u32 }\nfn main");
    project.write("app/src/main.prvb", &rejected);
    let output = project.run(&["run", "app", "--backend", "cranelift", "--threads", "1"]);
    let err = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{err}");
    assert!(
        err.contains("refused answer") && err.contains("original, false"),
        "{err}"
    );
    assert!(!err.contains("P0101"), "{err}");
    project.write("values/src/lib.prvb", "pub fn answer() -> u32 { 17u32 }");
    project.write("app/src/main.prvb", app);
    run(&project, 17, None);
    // The caller is unchanged. A different guard in the generator
    // changes whether this previously successful invocation is legal.
    project.write(
        "tools/src/lib.prvb",
        generator.replace("!enabled", "enabled"),
    );
    run(&project, 1, Some(("refused answer", "original, true")));
    project.write("tools/src/lib.prvb", generator);
    run(&project, 17, None);
}

#[test]
fn ordered_parameters_track_the_imported_signature_and_the_defining_helper() {
    let project = three_packages();
    let generator = include_str!("../../testkit/tests/source-runs/macro-function-ordered.prvb")
        .split_once("fn write(")
        .unwrap()
        .0
        .replace("macro fn", "pub macro fn");
    let provider = "pub fn pick(x: u32, y: &u32) -> u32 { x }";
    let app = r#"use tools::by_mode as trace;
use values::pick as original;
fn note(_flag: bool) {}
trace!("observed", original);
fn main() -> u32 {
    let v = 1u32;
    observed(43u32, &v)
}
"#;
    project.write("tools/src/lib.prvb", &generator);
    project.write("values/src/lib.prvb", provider);
    project.write("app/src/main.prvb", app);
    run(&project, 43, None);

    // Same mode counts, new order. The old call must fail.
    project.write(
        "values/src/lib.prvb",
        "pub fn pick(x: &u32, y: u32) -> u32 { y }",
    );
    run(&project, 1, Some(("P0202", "observed(43u32, &v)")));
    project.write("app/src/main.prvb", app.replace("43u32, &v", "&v, 17u32"));
    run(&project, 17, None);

    // Neither signature selects RefMut. The generator still has to
    // check it, and the error belongs to tools, not the client.
    project.write(
        "tools/src/lib.prvb",
        generator.replace("note(\"mut\")", "note(false)"),
    );
    run(&project, 1, Some(("P0200", "tools/src/lib.prvb")));
    project.write("tools/src/lib.prvb", generator);
    run(&project, 17, None);
}

#[test]
fn forwarded_imports_recheck_the_caller_after_a_contract_edit() {
    let project = three_packages();
    let generator = r#"use std::macros::{Fn, Name};

fn note(_name: &str) {}

pub macro fn traced(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) { note($(f.name)); $f($(f.arguments)) }`
}
"#;
    let provider = r#"pub fn guarded(x: u32) -> (r: u32)
    needs(@(x === 43u32)) gives(@(r === x)) { x }

pub fn tagged<Marker, T>(x: T) -> T { x }
"#;
    let app = r#"use tools::traced;
use values::guarded as original;
use values::tagged as generic;

fn note(_name: bool) {}
fn guarded(_x: u32) -> u32 { 0u32 }
fn tagged(_x: bool) -> bool { false }

traced!("protected", original);
traced!("tag", generic);

fn check(x: u32) -> (r: u32)
    needs(@(x === 43u32)) gives(@(r === x)) { protected(x) }

fn main() -> u32 { tag<bool, u32>(check(43u32)) }
"#;
    project.write("tools/src/lib.prvb", generator);
    project.write("values/src/lib.prvb", provider);
    project.write("app/src/main.prvb", app);
    run(&project, 43, None);

    project.write(
        "values/src/lib.prvb",
        provider.replace("=== 43u32", "=== 42u32"),
    );
    run(&project, 1, Some(("P0312", "protected(x)")));
    project.write("app/src/main.prvb", app.replace("43u32", "42u32"));
    run(&project, 42, None);

    project.write(
        "tools/src/lib.prvb",
        generator.replace("$(f.name)", "$(f.body)"),
    );
    run(&project, 1, Some(("P0100", "tools/src/lib.prvb")));
    project.write("tools/src/lib.prvb", generator);
    run(&project, 42, None);

    project.write("values/src/lib.prvb", provider);
    project.write("app/src/main.prvb", app);
    run(&project, 43, None);
}

#[test]
fn forwarded_bound_uses_the_current_import_even_when_the_signature_text_is_unchanged() {
    let project = Workspace::new();
    for package in ["api", "provider", "app"] {
        fs::create_dir_all(project.0.join(package).join("src")).unwrap();
        let deps = match package {
            "provider" => "api = { path = \"../api\", public = true }",
            "app" => "api = { path = \"../api\" }\nprovider = { path = \"../provider\" }",
            _ => "",
        };
        project.write(
            &format!("{package}/Proverb.toml"),
            format!(
                "manifest-version = 1\n[package]\nname = \"{package}\"\n\n[dependencies]\n{deps}\n"
            ),
        );
    }
    project.write(
        "api/src/lib.prvb",
        r#"pub trait East { fn read(&self) -> u32; }
pub trait West { fn read(&self) -> u32; }
"#,
    );
    let provider = r#"use api::East as Read;
pub fn score<T: Read>(x: &T) -> u32 { x.read() }
"#;
    let app = r#"use std::macros::{Fn, Name};
use provider::score;
use api::{East, West};

trait Read { fn read(&self) -> u32; }
struct Counter { n: u32 }
impl East for Counter { fn read(&self) -> u32 { self.n } }
impl West for Counter { fn read(&self) -> u32 { 17u32 } }

macro fn forward(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) { $f($(f.arguments)) }`
}
forward!("fresh", score);
fn main() -> u32 {
    let counter = Counter { n: 43u32 };
    fresh(&counter)
}
"#;
    project.write("provider/src/lib.prvb", provider);
    project.write("app/src/main.prvb", app);
    run(&project, 43, None);

    // Both implementations exist. A stale declaration could type check
    // and silently select the wrong method.
    project.write("provider/src/lib.prvb", provider.replace("East", "West"));
    run(&project, 17, None);
    project.write(
        "app/src/main.prvb",
        app.replace(
            "impl West for Counter { fn read(&self) -> u32 { 17u32 } }",
            "",
        ),
    );
    run(&project, 1, Some(("P0225", "fresh(&counter)")));
    project.write("app/src/main.prvb", app);
    run(&project, 17, None);

    project.write("provider/src/lib.prvb", provider);
    run(&project, 43, None);
}

#[test]
fn a_copied_contract_requires_evidence_even_when_the_result_type_is_correct() {
    let project = Workspace::new();
    let src = r#"use std::macros::{Fn, Name};
fn opaque<T: ?Discard + ?Send>(value: T) -> T { value }
macro fn forward(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) { opaque($f($(f.arguments))) }`
}
fn id(x: u32) -> (r: u32) gives(@(r === x)) { x }
forward!("other", id);
"#;
    let check = |code: &str, expected| {
        project.write("main.prvb", code);
        let output = project.run(&["check", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        if expected != 0 {
            assert_eq!(err.matches("error[").count(), 1, "{err}");
            assert!(err.contains("error[P0312]"), "{err}");
            assert!(err.contains("main.prvb:7:1"), "{err}");
            assert!(
                err.contains("the function promises `gives(@(r === x))`"),
                "{err}"
            );
        }
    };
    check(src, 1);
    check(
        &src.replace("opaque($f($(f.arguments)))", "$f($(f.arguments))"),
        0,
    );
    check(&src.replace("(r: u32) gives(@(r === x))", "u32"), 0);
    check(src, 1);
}

#[test]
fn forwarding_uses_a_helper_and_selects_one_of_two_computed_templates() {
    let project = three_packages();
    project.write("values/src/lib.prvb", "pub fn answer() -> u32 { 43u32 }");
    project.write(
        "tools/src/lib.prvb",
        r#"use std::macros::{Name, Fn, concat};
fn label(n: Name) -> Name { concat(n, "_wrapper") }
pub macro fn choose(f: Fn, enabled: bool, name: Name) -> Fn {
    let a = label(name);
    let b = label(f.name);
    let first: Fn = `fn $a $(f.signature) { $f($(f.arguments)) }`;
    let second: Fn = `fn $b $(f.signature) { $f($(f.arguments)) }`;
    if enabled { first } else { second }
}
"#,
    );
    project.write(
        "app/src/main.prvb",
        r#"use tools::choose;
use values::answer;
choose!(answer, true, "selected");
choose!(answer, false, "ignored");
fn main() -> u32 { if selected_wrapper() == 43u32 { answer_wrapper() } else { 0u32 } }
"#,
    );
    run(&project, 43, None);
}

#[test]
fn parameter_query_runs_through_a_helper_and_filters_the_ordered_view() {
    let project = three_packages();
    project.write("values/src/lib.prvb", "");
    project.write("tools/src/lib.prvb", "");
    let src = include_str!("../../testkit/tests/source-runs/macro-function-count.prvb")
        .replace("macro fn count_borrowed", "use std::macros::{Param,ConstArray};\nfn count(ps: ConstArray<Param>) -> usize { ps.filter(|p| p.mode == Mode::Ref).len() }\nmacro fn count_borrowed")
        .replace("f.params.filter(|p| p.mode == Mode::Ref).len()", "count(f.params)");
    project.write("app/src/main.prvb", src);
    run(&project, 43, None);
}

#[test]
fn parameter_count_can_be_computed_with_an_ordinary_for_loop() {
    let project = three_packages();
    project.write("values/src/lib.prvb", "");
    project.write("tools/src/lib.prvb", "");
    let src = include_str!("../../testkit/tests/source-runs/macro-function-count.prvb").replace(
        "let n = f.params.filter(|p| p.mode == Mode::Ref).len();",
        "let mut n = 0usize; for p in f.params { if p.mode == Mode::Ref { n = n.wrapping_add(1usize); } }",
    );
    project.write("app/src/main.prvb", src);
    run(&project, 43, None);
}

#[test]
fn direct_filter_and_fallible_forwarding_examples_run_as_written() {
    let project = three_packages();
    project.write("tools/src/lib.prvb", "");
    project.write("values/src/lib.prvb", "");
    for src in [
        include_str!("../../testkit/tests/source-runs/macro-function-count.prvb"),
        include_str!("../../testkit/tests/source-runs/macro-function-result.prvb"),
    ] {
        project.write("app/src/main.prvb", src);
        run(&project, 43, None);
    }
}
