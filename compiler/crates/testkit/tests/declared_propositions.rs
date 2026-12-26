//! The examples of RFC 0070 and RFC 0131, each a one-file package under
//! `litmus-packages/`, through the core and erasure.
use proverb_testkit::litmus;
use std::path::PathBuf;

#[test]
fn the_rfc_examples_check_as_it_says() {
    examples_check_as_they_say("inductive-propositions", 35);
}

#[test]
fn a_let_that_takes_a_proof_apart_checks_as_its_examples_say() {
    examples_check_as_they_say("let-takes-a-proof", 4);
}

fn examples_check_as_they_say(topic: &str, at_least: usize) {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../litmus-packages")
        .join(topic);
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    paths.sort();
    assert!(paths.len() >= at_least, "missing examples");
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
            None => found.is_empty(),
        };
        (!as_said).then(|| format!("{name}: {found:?}"))
    });
    let wrong: Vec<_> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
