//! Regression gate for switching the default checker. The separate
//! testkit mark snapshot records the quality of each legacy diagnostic.
//! This tracks acceptance only. The migration is incomplete until the
//! difference list below is empty. A rejection for an unsupported feature
//! still needs a separate diagnostic check.
use proverb_testkit::litmus;
use std::process::Command;

#[test]
fn chapter13_rejection_difference_from_legacy() {
    let paths = litmus::rejected();
    assert!(paths.len() >= 100, "missing rejection corpus");
    let outcomes = proverb_resolve::in_parallel(paths.len(), 2, |i| {
        let path = &paths[i];
        let text = std::fs::read_to_string(path).unwrap();
        let name = litmus::name(path);
        if litmus::file_starts(&text).len() > 1 {
            // --loose would collapse the file and visibility boundaries.
            // These cases currently all stop in the common frontend. Fail
            // explicitly if one starts requiring a later package stage.
            return litmus::report(&text)
                .front_end
                .is_empty()
                .then(|| format!("{name} reached elaboration, exercise with package inputs"));
        }
        let run = |flags: &[&str]| {
            Command::new(env!("CARGO_BIN_EXE_proverb"))
                .args(["check", "--loose", "--threads", "1"])
                .args(flags)
                .arg(path)
                .output()
                .unwrap()
        };
        let new = run(&["--chapter13"]);
        if new.status.code() == Some(1) {
            return None;
        }
        if new.status.success() {
            // The old mark snapshot already reports shared acceptances.
            // A new one on either side must still fail a regression gate.
            if run(&[]).status.success() && litmus::report(&text).all().next().is_none() {
                eprintln!("both paths accept {name}");
                return None;
            }
            return Some(name);
        }
        Some(format!(
            "{name} exited with {}: {}",
            new.status,
            String::from_utf8_lossy(&new.stderr)
        ))
    });
    let differences: Vec<_> = outcomes.into_iter().flatten().collect();
    // The source-level opacity boundary is missing. Keep the four known
    // regressions visible and remove entries as the boundary is implemented.
    // The normative fixtures remain rejects, including in the legacy tests.
    let remaining = [
        "unfold-term/no-equation-without-unfold.reject.prvb",
        "unfold-term/no-silent-open.reject.prvb",
        "unfold-term/open-through-callee.reject.prvb",
        "unfold-term/signature-one-layer.reject.prvb",
    ];
    for name in &differences {
        eprintln!("Chapter 13 newly accepts {name}");
    }
    assert!(
        differences.iter().all(|s| remaining.contains(&s.as_str())),
        "unexpected rejection differences: {differences:?}"
    );
}

/// Closing ordinary source definitions must preserve written openings,
/// equations obtained through holes and restatements in signatures.
#[test]
fn chapter13_accepts_explicit_unfolding() {
    let mut count = 0;
    for entry in std::fs::read_dir(litmus::root().join("unfold-term")).unwrap() {
        let path = entry.unwrap().path();
        if !path.to_string_lossy().ends_with(".accept.prvb") {
            continue;
        }
        let result = Command::new(env!("CARGO_BIN_EXE_proverb"))
            .args(["check", "--chapter13", "--loose", "--threads", "1"])
            .arg(&path)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}: {}",
            path.display(),
            String::from_utf8_lossy(&result.stderr)
        );
        count += 1;
    }
    assert!(count >= 7, "missing unfolding controls");
}
