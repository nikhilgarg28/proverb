//! The examples of RFC 0070, each a one-file package under
//! `litmus-packages/inductive-propositions/`, through the core and erasure.
use proverb_testkit::litmus;
use std::path::PathBuf;

/// Accepted by the language and stopped by the compiler, which cannot yet
/// find a proof left out of a logic function's signature.
const GAPS: [&str; 1] = ["or-right-knows-left-failed.accept.json"];

#[test]
fn the_rfc_examples_check_as_it_says() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../litmus-packages/inductive-propositions");
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    paths.sort();
    assert!(paths.len() >= 34, "missing examples");
    let wrong = proverb_resolve::in_parallel(paths.len(), 0, |i| {
        let name = paths[i].file_name().unwrap().to_str().unwrap();
        let text = std::fs::read_to_string(&paths[i]).unwrap();
        let case: serde_json::Value = serde_json::from_str(&text).unwrap();
        let files = case["files"].as_object().unwrap();
        assert_eq!(files.len(), 1, "{name}: one file");
        let source = files["app/main.prvb"].as_str().unwrap();
        let report = litmus::erased(source);
        let found: Vec<String> = report.all().map(|e| e.message.clone()).collect();
        let as_said = match case["error"]["contains"].as_str() {
            Some(error) => found.iter().any(|m| m.contains(error)),
            None => found.is_empty() != GAPS.contains(&name),
        };
        (!as_said).then(|| format!("{name}: {found:?}"))
    });
    let wrong: Vec<_> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
