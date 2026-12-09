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
    assert!(
        prelude
            .trusted
            .iter()
            .any(|(name, _)| name == "Deed::create")
    );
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
            whole.bodies.len() + whole.erased_fns.len() > 0,
            "{}",
            path.display()
        );
        count += 1;
    }
    assert_eq!(count, 304);
}

/// The compiler's chapter 13 checker gives every program of the corpus the
/// model's verdict, and rejects with the model's message.
#[test]
fn the_checker_agrees_with_the_model_on_every_program() {
    let prelude: Program = serde_json::from_value(read(&corpus().join("prelude.json"))).unwrap();
    let mut paths: Vec<_> = std::fs::read_dir(corpus())
        .expect("the corpus directory")
        .map(|e| e.unwrap().path())
        .filter(|p| p.file_name().is_some_and(|n| n != "prelude.json"))
        .collect();
    paths.sort();
    let mut disagreements = vec![];
    for path in &paths {
        let fixture: Fixture = serde_json::from_value(read(path)).unwrap();
        let verdict = super::check::check_program(&fixture.program.after(&prelude));
        if verdict.as_ref().err() != fixture.error.as_ref() {
            disagreements.push(format!(
                "{}: model {:?}, compiler {:?}",
                fixture.name, fixture.error, verdict
            ));
        }
    }
    assert!(
        disagreements.is_empty(),
        "{} of {} disagree:\n{}",
        disagreements.len(),
        paths.len(),
        disagreements.join("\n")
    );
}

/// An integer constant covers both 128-bit types and reads back from its
/// decimal form.
#[test]
fn an_integer_covers_u128_and_i128() {
    use super::Integer;
    let max: Integer = u128::MAX.to_string().parse().unwrap();
    assert_eq!(max.to_u128(), Some(u128::MAX));
    assert_eq!(max.to_i128(), None);
    assert!(max.fits(128, false) && !max.fits(128, true));
    let min: Integer = i128::MIN.to_string().parse().unwrap();
    assert_eq!(min.to_i128(), Some(i128::MIN));
    assert!(min.fits(128, true) && !min.fits(128, false));
    assert_eq!(min.bits(128), 1u128 << 127);
    assert_eq!(Integer::from(-1i128).bits(8), 0xff);
    assert!(
        "-170141183460469231731687303715884105729"
            .parse::<Integer>()
            .is_err()
    );
    assert!(
        "340282366920938463463374607431768211456"
            .parse::<Integer>()
            .is_err()
    );
    assert_eq!(Integer::from(0i128), "-0".parse().unwrap());
    let json = serde_json::to_string(&max).unwrap();
    assert_eq!(serde_json::from_str::<Integer>(&json).unwrap(), max);
}
