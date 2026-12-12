//! Replay the manifest-backed successors to historic source-organization cases.

use super::{Scratch, check, package, proverb, run, write};
use proverb_testkit::package_fixture::{materialize, pending, reconcile};
use serde_json::Value;
use std::{collections::BTreeMap, fs, path::Path, process::Command};

#[test]
fn migrated_package_examples_keep_their_verdict_and_rejection_reason() {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-packages");
    let pending = pending(&corpus).unwrap_or_else(|e| panic!("{e}"));
    let scratch = Scratch::new();
    let mut observed = BTreeMap::new();
    for (topic, stage) in [
        ("logical-unfolding", "check"),
        ("rust-spellings", "check"),
        ("type-numeric", "typecheck"),
    ] {
        for entry in fs::read_dir(corpus.join(topic)).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_none_or(|extension| extension != "json") {
                continue;
            }
            let case: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
            let files = case["files"].as_object().unwrap();
            if !files.keys().any(|file| file.ends_with("/Proverb.toml")) {
                continue;
            }
            let name = format!("{topic}/{}", path.file_name().unwrap().to_string_lossy());
            let directory = scratch.0.join(topic).join(path.file_stem().unwrap());
            observed.insert(name, replay(&case, &directory, stage));
        }
    }
    assert!(
        observed.len() >= 18,
        "only replayed {} migrated package cases",
        observed.len()
    );
    let wrong = reconcile(&pending, &observed);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Build one case at `directory` with `stage` and say whether the compiler
/// gave the case's verdict, and if not what it did.
fn replay(case: &Value, directory: &Path, stage: &str) -> Result<(), String> {
    fs::create_dir_all(directory.parent().unwrap()).unwrap();
    let files = serde_json::from_value(case["files"].clone()).unwrap();
    let entry = materialize(directory, case["entry"].as_str().unwrap(), &files).unwrap();
    let expected = &case["error"];
    let mut command = Command::new(env!("CARGO_BIN_EXE_proverb"));
    command.current_dir(entry);
    if expected["stage"] == "syntax" {
        command
            .args(["parse", "--json"])
            .arg(directory.join(expected["path"].as_str().unwrap()));
    } else {
        command.args([stage, "--json", "--threads", "1"]);
    }
    let output = run(&mut command);
    let diagnostics = String::from_utf8_lossy(&output.stdout);
    if !expected.is_object() {
        return if output.status.success() {
            Ok(())
        } else {
            Err(format!(
                "rejected: {diagnostics}\n{}",
                String::from_utf8_lossy(&output.stderr)
            ))
        };
    }
    if output.status.success() {
        return Err("accepted, and the case expects a rejection".into());
    }
    let reason = expected["contains"].as_str().unwrap();
    let file = expected["path"].as_str().unwrap();
    let diagnostics: Vec<Value> = diagnostics
        .lines()
        .map(|line| serde_json::from_str(line).expect(line))
        .collect();
    match diagnostics.as_slice() {
        [diagnostic]
            if diagnostic["file"].as_str().unwrap().ends_with(file)
                && diagnostic.to_string().contains(reason) =>
        {
            Ok(())
        }
        [diagnostic] => Err(format!("rejected for another reason: {diagnostic}")),
        _ => Err(format!(
            "{} diagnostics: {diagnostics:?}",
            diagnostics.len()
        )),
    }
}

#[test]
fn historical_file_privacy_cases_use_module_boundaries_in_manifest_builds() {
    let scratch = Scratch::new();
    let app = &scratch.0;
    package(app, "app", "", "mod owner; mod sibling;");
    write(
        app,
        "src/owner.prvb",
        "pub(crate) struct Point { x: u32 }\n\
         impl Point { fn get(&self) -> u32 { self.x } }\n\
         fn helper() -> u32 { 1u32 }\nmod child;\n",
    );
    write(
        app,
        "src/owner/child.prvb",
        "fn probe(p: &super::Point) -> u32 { assert(p.get() == p.x); super::helper() }",
    );
    write(
        app,
        "src/sibling.prvb",
        "fn helper() -> u32 { 2u32 }\nfn probe() -> u32 { helper() }",
    );
    check(
        "descendant and same-named helpers",
        "Proverb",
        &proverb(app, &[]),
        None,
    );
    for (label, source) in [
        (
            "private construction",
            "fn probe() -> super::owner::Point { super::owner::Point { x: 3u32 } }",
        ),
        (
            "private method",
            "fn probe(p: &super::owner::Point) -> u32 { p.get() }",
        ),
    ] {
        write(app, "src/sibling.prvb", source);
        check(label, "Proverb", &proverb(app, &[]), Some("P0204"));
    }

    write(app, "src/sibling.prvb", "");
    write(
        app,
        "src/lib.prvb",
        "struct Hidden {} pub fn leak() -> Hidden { Hidden {} }",
    );
    check(
        "private type in public signature",
        "Proverb",
        &proverb(app, &[]),
        Some("P0105"),
    );
}
