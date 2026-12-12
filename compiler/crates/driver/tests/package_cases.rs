//! Every decided package case (`litmus-packages/`) built as its verdict
//! asks, and compared with `litmus-packages/pending.txt`: a case the
//! compiler does not pass yet is listed there until its rule is built.
//!
//! A case is built with `proverb check --offline` in its entry package (a
//! parser rejection with `proverb parse` of the file it names). It meets
//! its verdict when an accepted case checks, and when a rejected case
//! fails with exactly one diagnostic, in the file it names, containing its
//! reason. Open cases have no verdict; a case with an `unparsed` source
//! waits on its grammar and is checked for syntax by `cargo xtask check`;
//! a case without a `Proverb.toml` is written for a package layout the
//! compiler does not read, and is not replayed.

use proverb_testkit::package_fixture::{materialize, pending, reconcile};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn corpus() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-packages")
}

/// Every case, as `<topic>/<case>.json` with its contents, sorted.
fn cases() -> Vec<(String, Value)> {
    let mut out = Vec::new();
    for topic in fs::read_dir(corpus()).unwrap() {
        let topic = topic.unwrap().path();
        if !topic.is_dir() {
            continue;
        }
        for case in fs::read_dir(&topic).unwrap() {
            let path = case.unwrap().path();
            if path.extension().is_none_or(|e| e != "json") {
                continue;
            }
            let name = format!(
                "{}/{}",
                topic.file_name().unwrap().to_string_lossy(),
                path.file_name().unwrap().to_string_lossy()
            );
            let case = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
            out.push((name, case));
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

fn decided(name: &str) -> bool {
    name.ends_with(".accept.json") || name.ends_with(".reject.json")
}

fn unparsed(case: &Value) -> bool {
    case["unparsed"].as_object().is_some_and(|u| !u.is_empty())
}

fn manifest(case: &Value) -> bool {
    case["files"]
        .as_object()
        .unwrap()
        .keys()
        .any(|f| f.ends_with("/Proverb.toml"))
}

#[test]
fn package_cases_meet_their_verdict_or_await_their_build() {
    let pending = pending(&corpus()).unwrap_or_else(|e| panic!("{e}"));
    let replayed: Vec<(String, Value)> = cases()
        .into_iter()
        .filter(|(name, case)| decided(name) && !unparsed(case) && manifest(case))
        .collect();
    assert!(
        replayed.len() >= 500,
        "only {} package cases replayed",
        replayed.len()
    );
    let scratch = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("package-cases");
    let _ = fs::remove_dir_all(&scratch);
    let results = proverb_resolve::in_parallel(replayed.len(), 0, |i| {
        let (name, case) = &replayed[i];
        replay(case, &scratch.join(name.trim_end_matches(".json")))
    });
    let observed: BTreeMap<String, Result<(), String>> = replayed
        .into_iter()
        .map(|(name, _)| name)
        .zip(results)
        .collect();
    let mut wrong = reconcile(&pending, &observed);
    // a listed case this test does not replay cannot be checked: it waits
    // on its grammar or its layout, which other lists already say
    for name in pending.keys() {
        if !observed.contains_key(name) {
            wrong.push(format!(
                "{name}: listed in litmus-packages/pending.txt but not replayed (unparsed or without a Proverb.toml)"
            ));
        }
    }
    let _ = fs::remove_dir_all(&scratch);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Build one case at `directory` and say whether the compiler gave the
/// case's verdict, and if not what it did.
fn replay(case: &Value, directory: &Path) -> Result<(), String> {
    fs::create_dir_all(directory.parent().unwrap()).unwrap();
    let files = serde_json::from_value(case["files"].clone()).unwrap();
    let entry = materialize(directory, case["entry"].as_str().unwrap(), &files)
        .map_err(|e| format!("cannot be written: {e}"))?;
    let expected = &case["error"];
    let mut command = Command::new(env!("CARGO_BIN_EXE_proverb"));
    command.current_dir(entry);
    if expected["stage"] == "syntax" {
        command
            .args(["parse", "--json"])
            .arg(directory.join(expected["path"].as_str().unwrap()));
    } else {
        command.args(["check", "--json", "--offline", "--threads", "1"]);
    }
    let output = command
        .output()
        .unwrap_or_else(|e| panic!("could not run {command:?}: {e}"));
    let diagnostics = String::from_utf8_lossy(&output.stdout);
    if !expected.is_object() {
        return if output.status.success() {
            Ok(())
        } else {
            Err(format!(
                "rejected: {}{}",
                diagnostics.trim(),
                String::from_utf8_lossy(&output.stderr).trim()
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
        .filter_map(|line| serde_json::from_str(line).ok())
        .collect();
    match diagnostics.as_slice() {
        [diagnostic]
            if diagnostic["file"]
                .as_str()
                .is_some_and(|f| f.ends_with(file))
                && diagnostic.to_string().contains(reason) =>
        {
            Ok(())
        }
        [diagnostic] => Err(format!("rejected for another reason: {diagnostic}")),
        _ => Err(format!(
            "{} diagnostics: {}{}",
            diagnostics.len(),
            String::from_utf8_lossy(&output.stdout).trim(),
            String::from_utf8_lossy(&output.stderr).trim()
        )),
    }
}
