//! Replay the manifest-backed successors to historic source-organization cases.

use super::{Scratch, check, package, proverb, run, write};
use proverb_testkit::package_fixture::materialize;
use serde_json::Value;
use std::{fs, path::Path, process::Command};

#[test]
fn migrated_package_examples_keep_their_verdict_and_rejection_reason() {
    let repository = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let scratch = Scratch::new();
    let mut count = 0;
    for (topic, stage) in [
        ("configuration-signatures", "typecheck"),
        ("logical-unfolding", "check"),
        ("rust-spellings", "check"),
        ("type-numeric", "typecheck"),
    ] {
        for entry in fs::read_dir(repository.join("litmus-packages").join(topic)).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_none_or(|extension| extension != "json") {
                continue;
            }
            let case: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
            let files = case["files"].as_object().unwrap();
            if !files.keys().any(|file| file.ends_with("/Proverb.toml")) {
                continue;
            }
            count += 1;
            let directory = scratch.0.join(topic).join(path.file_stem().unwrap());
            fs::create_dir_all(directory.parent().unwrap()).unwrap();
            let files = serde_json::from_value(case["files"].clone()).unwrap();
            let entry = materialize(&directory, case["entry"].as_str().unwrap(), &files).unwrap();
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
            // This import example also adds two opaque call results.
            // Pin the missing overflow proof, then check the import with
            // the callee's result specified in the scratch package.
            if path.ends_with("rust-spellings/use-keyword.accept.json") {
                assert_eq!(output.status.code(), Some(1), "{diagnostics}");
                let d: Value = serde_json::from_str(&diagnostics).unwrap();
                assert_eq!(d["code"], "P0312");
                assert_eq!(d["primary"]["line"], 4);
                assert!(d["file"].as_str().unwrap().ends_with("app/src/lib.prvb"));
                assert!(d["message"].as_str().unwrap().contains("pow2(32)"));
                let math = "app/src/math.prvb";
                let contract = "-> (r: u32) gives(@(r === 1))";
                let fixed = files[math].replacen("-> u32", contract, 1);
                fs::write(directory.join(math), fixed).unwrap();
                let bounded = run(&mut command);
                assert!(
                    bounded.status.success(),
                    "{}",
                    String::from_utf8_lossy(&bounded.stdout)
                );
            } else if expected.is_object() {
                assert!(!output.status.success(), "{} passed", path.display());
                let reason = expected["contains"].as_str().unwrap();
                let file = expected["path"].as_str().unwrap();
                let diagnostics: Vec<Value> = diagnostics
                    .lines()
                    .map(|line| serde_json::from_str(line).expect(line))
                    .collect();
                assert_eq!(diagnostics.len(), 1, "{}: {diagnostics:?}", path.display());
                let diagnostic = &diagnostics[0];
                assert!(
                    diagnostic["file"].as_str().unwrap().ends_with(file)
                        && diagnostic.to_string().contains(reason),
                    "{}: {diagnostic}",
                    path.display()
                );
            } else {
                assert!(
                    output.status.success(),
                    "{}: {diagnostics}\n{}",
                    path.display(),
                    String::from_utf8_lossy(&output.stderr)
                );
            }
        }
    }
    assert!(count >= 18, "only replayed {count} migrated package cases");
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
