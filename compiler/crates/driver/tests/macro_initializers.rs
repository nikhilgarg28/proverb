//! Receiver moves in a declaring template follow the importing package's
//! field list across fresh processes using the same cache.
#[path = "common/workspace.rs"]
mod workspace;

use std::fs;
use workspace::Workspace;

fn packages() -> Workspace {
    let project = Workspace::new();
    for package in ["tools", "app"] {
        fs::create_dir_all(project.0.join(package).join("src")).unwrap();
    }
    project.write("tools/Proverb.toml", "[package]\nname = \"tools\"\n");
    project.write(
        "app/Proverb.toml",
        r#"manifest-version = 1
[package]
name = "app"

[dependencies]
tools = { path = "../tools" }
"#,
    );
    project
}

#[test]
fn an_imported_rebuild_tracks_the_subject_and_the_receiver() {
    let project = packages();
    let (source, _) = include_str!("../../testkit/tests/source-runs/macro-initializers.prvb")
        .split_once("#[derive(rebuild)]")
        .unwrap();
    let provider = source.replace("macro fn", "pub macro fn");
    let invalid = provider.replace("self.$f", "self.$s");
    project.write("tools/src/lib.prvb", &provider);
    let check = |expected| {
        let output = project.run(&["run", "app", "--backend", "cranelift", "--threads", "1"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        if expected == 1 {
            assert!(err.contains("error[P0271]"), "{err}");
            assert!(err.contains("tools/src/lib.prvb"), "{err}");
        }
    };
    for (fields, values, result, want) in [
        ("x: u32", "x: 43u32", "p.x", 43),
        (
            "x: u32, y: bool",
            "x: 19u32, y: true",
            "if p.y { p.x } else { 0u32 }",
            19,
        ),
        (
            "x: u32, y: u32",
            "x: 2u32, y: 5u32",
            "if p.x == 2u32 { p.y } else { 0u32 }",
            5,
        ),
        ("y: u32, x: u32", "x: 2u32, y: 5u32", "p.y", 5),
        ("y: u32", "y: 29u32", "p.y", 29),
    ] {
        project.write(
            "app/src/main.prvb",
            format!(
                "use tools::rebuild;\n#[derive(rebuild)] struct Row {{ {fields} }}\n\
                 fn main() -> u32 {{ let p = Row {{ {values} }}.rebuilt(); {result} }}\n"
            ),
        );
        check(want);
    }
    project.write("tools/src/lib.prvb", invalid);
    check(1);
    project.write("tools/src/lib.prvb", provider);
    check(29);
}

#[test]
fn an_imported_constructor_builds_private_records_in_their_own_module() {
    let project = packages();
    let src = include_str!("../../testkit/tests/source-runs/macro-duplicate-record.prvb");
    let (head, rest) = src.split_once("struct Part").unwrap();
    let (part, rest) = rest.split_once("derive Duplicate using").unwrap();
    let (producer, caller) = rest.split_once("#[derive(Duplicate)]").unwrap();
    let provider = format!(
        "{}derive Duplicate using{producer}",
        head.replace("trait Duplicate", "pub trait Duplicate")
    );
    let client = format!("use tools::Duplicate;\nstruct Part{part}#[derive(Duplicate)]{caller}");
    project.write("tools/src/lib.prvb", &provider);
    project.write("app/src/main.prvb", &client);
    let run = |expected| {
        let output = project.run(&["run", "app", "--threads", "1"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(expected), "{err}");
        if expected == 1 {
            assert!(err.contains("error[P0312]"), "{err}");
            assert!(err.contains("tools/src/lib.prvb"), "{err}");
            assert!(err.contains("app/src/main.prvb"), "{err}");
            assert!(!err.contains("error[P0907]"), "{err}");
        }
    };
    run(43);
    project.write(
        "tools/src/lib.prvb",
        provider
            .replace(" && $a.$f === $b.$f", "")
            .replace(" && $result.$f === $me.$f", ""),
    );
    run(1);
    project.write("tools/src/lib.prvb", provider);
    run(43);
}
