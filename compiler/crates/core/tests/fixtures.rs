//! The core checker against the litmus programs exported from the Lean model.

use proverb_core::{Fixture, check_program};
use std::fs;
use std::path::PathBuf;

fn fixtures() -> Vec<(String, Fixture)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-core");
    let mut out = Vec::new();
    for entry in fs::read_dir(&dir).expect("litmus-core/ exists") {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|e| e == "json") {
            let text = fs::read_to_string(&path).unwrap();
            let fixture =
                Fixture::from_json(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            out.push((
                path.file_name().unwrap().to_string_lossy().to_string(),
                fixture,
            ));
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

#[test]
fn every_fixture_gets_the_required_verdict() {
    let all = fixtures();
    assert!(
        all.len() >= 49,
        "expected the exported litmus programs, found {}",
        all.len()
    );
    let mut wrong = Vec::new();
    for (file, f) in &all {
        let ours = check_program(&f.program);
        if ours.is_ok() != (f.expect == "accept") {
            wrong.push(format!("{file}: expected {}, got {ours:?}", f.expect));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn the_model_and_the_compiler_agree_on_every_fixture() {
    for (file, f) in fixtures() {
        let ours = check_program(&f.program).is_ok();
        assert_eq!(
            ours,
            f.lean.verdict == "accept",
            "{file}: the Lean model says {}",
            f.lean.verdict
        );
    }
}

#[test]
fn the_file_name_states_the_expected_verdict() {
    for (file, f) in fixtures() {
        assert!(
            file.ends_with(&format!(".{}.json", f.expect)),
            "{file} holds a program expected to {}",
            f.expect
        );
    }
}

#[test]
fn a_fixture_survives_a_round_trip() {
    for (file, f) in fixtures() {
        let text = serde_json::to_string(&f.program).unwrap();
        let back: proverb_core::Program = serde_json::from_str(&text).unwrap();
        assert_eq!(back, f.program, "{file}");
    }
}
