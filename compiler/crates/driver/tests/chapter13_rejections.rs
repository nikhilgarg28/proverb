//! Source acceptance and selected diagnostic locations, independent of
//! any other compiler. The positive gap list is a migration checklist.
use proverb_testkit::litmus;
use std::path::Path;
use std::process::{Command, Output};

fn check(path: &Path, flags: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_proverb"))
        .args(["check", "--loose", "--threads", "1"])
        .args(flags)
        .arg(path)
        .output()
        .unwrap()
}

/// At these sites a general rejection, or even the right code on a
/// different statement, is a regression. Use the same marks as testkit.
fn check_marks(name: &str, text: &str, output: &[u8]) -> Option<String> {
    if !matches!(
        name,
        "core-case-consume/linear-payload-not-dropped.reject.prvb"
            | "core-semantics/linear-double-move.reject.prvb"
            | "core-semantics/plain-join-read.reject.prvb"
            | "fn-accessor/alias-of-local-returned.reject.prvb"
            | "type-numeric/accessor-dependent-parent.reject.prvb"
            | "type-numeric/accessor-forward.reject.prvb"
            | "type-numeric/accessor-replacement.reject.prvb"
            | "type-numeric/tuple-accessor.reject.prvb"
            | "types-param/generic-discards-param.reject.prvb"
            | "types-param/param-used-twice.reject.prvb"
            | "unfold-term/open-through-callee.reject.prvb"
            | "values-alias/alias-left-moved-out.reject.prvb"
            | "values-local/read-before-assigned.reject.prvb"
    ) {
        return None;
    }
    let output = String::from_utf8_lossy(output);
    let diagnostics: Vec<serde_json::Value> = output
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    let marks = litmus::marks(text);
    assert!(!marks.is_empty(), "{name} has no diagnostic marks");
    for (code, line) in marks {
        if !diagnostics
            .iter()
            .any(|d| d["severity"] == "error" && d["code"] == code && d["primary"]["line"] == line)
        {
            return Some(format!(
                "{name} expected {code} on line {line}, got {output}"
            ));
        }
    }
    None
}

#[test]
fn chapter13_rejects_negative_inputs() {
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
        let new = check(path, &["--chapter13", "--json"]);
        // The later match decision consumes the scrutinee in every
        // arm. See issues/chapter13-migration-expectations.md and the
        // negative control for using it afterwards.
        if name == "core-case-consume/generic-enum-matched.reject.prvb" {
            return (!new.status.success()).then(|| format!("{name} should consume every arm"));
        }
        if new.status.code() == Some(1) {
            return check_marks(&name, &text, &new.stdout);
        }
        Some(format!(
            "{name} exited with {}: {}",
            new.status,
            String::from_utf8_lossy(&new.stderr)
        ))
    });
    let differences: Vec<_> = outcomes.into_iter().flatten().collect();
    assert!(
        differences.is_empty(),
        "unexpected source results: {differences:?}"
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

/// Every single-file positive must compile or match its tracked gap.
/// Require removal of resolved entries, so another failure cannot replace
/// an improvement undetected. Keep multi-file packages out of loose mode.
#[test]
fn chapter13_single_file_acceptances() {
    let paths: Vec<_> = litmus::accepted()
        .into_iter()
        .filter(|path| litmus::file_starts(&std::fs::read_to_string(path).unwrap()).len() == 1)
        .collect();
    assert!(paths.len() >= 231, "missing single-file positives");
    let results = proverb_resolve::in_parallel(paths.len(), 2, |i| {
        let path = &paths[i];
        let out = check(path, &["--chapter13"]);
        if out.status.success() {
            return None;
        }
        let name = litmus::name(path);
        let message = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{name}: {message}");
        if matches!(
            name.as_str(),
            "gen-instance/same-key-meets-bound.accept.prvb"
                | "life-lend/captured-model.accept.prvb"
        ) {
            assert!(message.contains("UsingExpr"), "{name}: {message}");
        }
        let code = message
            .lines()
            .find_map(|l| l.strip_prefix("error[")?.split_once(']'))
            .unwrap_or_else(|| panic!("{name}: {message}"))
            .0;
        Some(format!("{name} {code}"))
    });
    let mut gaps: Vec<_> = results.into_iter().flatten().collect();
    gaps.sort();
    assert_eq!(
        gaps.join("\n"),
        include_str!("chapter13_positive_gaps.txt").trim_end()
    );
}
