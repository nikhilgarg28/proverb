use super::{Fixture, Program};
use std::path::PathBuf;

fn corpus() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-chapter13")
}

fn read(path: &std::path::Path) -> serde_json::Value {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// Every program the model exports reads into these types and writes back
/// to the same JSON, so no field of the form is lost or renamed.
#[test]
fn the_exported_corpus_reads_and_writes_back_unchanged() {
    let prelude_json = read(&corpus().join("prelude.json"));
    let prelude: Program = serde_json::from_value(prelude_json.clone()).expect("the prelude reads");
    assert_eq!(serde_json::to_value(&prelude).unwrap(), prelude_json);
    assert!(prelude.steps.iter().any(|(name, _)| name == "Deed::create"));
    let mut count = 0;
    let mut paths: Vec<_> = std::fs::read_dir(corpus())
        .expect("the corpus directory")
        .map(|e| e.unwrap().path())
        .filter(|p| p.file_name().is_some_and(|n| n != "prelude.json"))
        .collect();
    paths.sort();
    for path in paths {
        let json = read(&path);
        let fixture: Fixture = serde_json::from_value(json.clone())
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        assert_eq!(
            serde_json::to_value(&fixture).unwrap(),
            json,
            "{}",
            path.display()
        );
        let kind = if fixture.accept { "accept" } else { "reject" };
        assert!(path.to_string_lossy().ends_with(&format!(".{kind}.json")));
        assert_eq!(
            fixture.accept,
            fixture.error.is_none(),
            "{}",
            path.display()
        );
        let whole = fixture.program.after(&prelude);
        assert!(
            whole.bodies.len() + whole.step_defs.len() > 0,
            "{}",
            path.display()
        );
        count += 1;
    }
    assert_eq!(count, 122);
}
