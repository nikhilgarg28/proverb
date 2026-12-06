//! The evaluator against the Lean model's interpreter: every exported litmus
//! program, and the random programs when an export of them is present.

use proverb_core::{Fixture, FuzzCase, Program};
use proverb_eval::{Limits, run_main};
use std::fs;
use std::path::PathBuf;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

/// The model's outcome and ours agree, a stuck run in kind only: the model's
/// reasons for undefined behaviour are its own.
fn agree(ours: &str, lean: &str) -> bool {
    ours == lean || (ours.starts_with("stuck") && lean.starts_with("stuck"))
}

/// What the evaluator does not run: macro code needs none of it, and the
/// evaluator says so rather than guess.
fn outside(ours: &str) -> bool {
    ours.starts_with("stuck: outside this model")
}

/// The evaluator runs checked core and relies on the checker for what the
/// model finds stuck at run time: a rejected program the model finds stuck
/// is outside its contract.
fn unchecked(verdict: &str, lean: &str) -> bool {
    verdict != "accept" && lean.starts_with("stuck")
}

/// A rejected program may hold a literal outside every integer type, which
/// the model's mathematical integers keep and the evaluator refuses.
fn refused_literal(ours: &str, verdict: &str) -> bool {
    verdict != "accept" && ours.starts_with("stuck: the integer literal")
}

/// Run on a thread with a stack deep enough for the call depth budget.
fn run(p: Program) -> String {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || run_main(&p, Limits::default()).outcome.show())
        .unwrap()
        .join()
        .unwrap()
}

#[test]
fn every_litmus_program_runs_as_in_the_model() {
    let dir = root().join("litmus-core");
    let mut wrong = Vec::new();
    let mut n = 0;
    let mut skipped = 0;
    let mut paths: Vec<_> = fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    paths.sort();
    for path in paths {
        if path.extension().is_none_or(|e| e != "json") {
            continue;
        }
        let f = Fixture::from_json(&fs::read_to_string(&path).unwrap()).unwrap();
        // The evaluator runs checked core. A rejected program runs too where
        // nothing resolves a generic entry, which needs a checked program.
        if f.lean.verdict != "accept" && !f.program.generics.is_empty() {
            continue;
        }
        let ours = run(f.program);
        if outside(&ours) || unchecked(&f.lean.verdict, &f.lean.outcome) {
            skipped += 1;
            continue;
        }
        n += 1;
        if !agree(&ours, &f.lean.outcome) && !refused_literal(&ours, &f.lean.verdict) {
            wrong.push(format!(
                "{}: ours {ours:?}, the model {:?}",
                path.file_name().unwrap().to_string_lossy(),
                f.lean.outcome
            ));
        }
    }
    eprintln!("{n} compared, {skipped} outside the evaluator's contract");
    assert!(n >= 500, "found {n} fixtures");
    assert!(
        wrong.is_empty(),
        "{} of {n}:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
}

#[test]
fn random_programs_run_as_in_the_model() {
    let path = root().join("compiler/target/fuzz-core.jsonl");
    let Ok(text) = fs::read_to_string(&path) else {
        eprintln!("no {}; run `cargo xtask fuzz` to export", path.display());
        return;
    };
    let mut wrong = Vec::new();
    let mut n = 0;
    let cases: Vec<FuzzCase> = text
        .lines()
        .map(|l| FuzzCase::from_json(l).unwrap())
        .collect();
    let results = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            cases
                .into_iter()
                .filter_map(|c| {
                    let want = c.outcome?;
                    if c.verdict != "accept" && !c.program.generics.is_empty() {
                        return None;
                    }
                    let ours = run_main(&c.program, Limits::default()).outcome.show();
                    Some((c.seed, ours, want, c.verdict))
                })
                .collect::<Vec<_>>()
        })
        .unwrap()
        .join()
        .unwrap();
    for (seed, ours, want, verdict) in results {
        n += 1;
        if !agree(&ours, &want) && !refused_literal(&ours, &verdict) {
            wrong.push(format!("seed {seed}: ours {ours:?}, the model {want:?}"));
        }
    }
    eprintln!("{n} random programs with outcomes");
    assert!(
        wrong.is_empty(),
        "{} of {n}:\n{}",
        wrong.len(),
        wrong
            .iter()
            .take(30)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
}
