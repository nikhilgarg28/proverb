//! `proverb run --chapter13` on the source programs of
//! `testkit/tests/source-runs/`: each program the chapter 13 path covers
//! runs, on each backend, with the exit status and output of the old path.
//! A program the old path does not cover states its exit status instead,
//! on a line `//~ exit N`.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn proverb(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_proverb"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn source_programs_run_the_same_through_chapter_13() {
    let sources = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testkit/tests/source-runs");
    let scratch = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("chapter13-runs");
    let _ = std::fs::remove_dir_all(&scratch);
    let mut paths: Vec<PathBuf> = std::fs::read_dir(&sources)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "prvb"))
        .collect();
    paths.sort();
    // The programs are independent: several at a time, each with its own
    // directory. Every disagreement is collected, so one run reports all.
    let outcomes = proverb_resolve::in_parallel(paths.len(), 0, |i| run_one(&paths[i], &scratch));
    let ran = outcomes.iter().filter(|o| o.is_some()).count();
    let failures: Vec<String> = outcomes.into_iter().flatten().flatten().collect();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    assert!(ran >= 4, "only {ran} programs ran");
}

/// Runs one program on each backend and profile. `None` if the chapter 13
/// path does not cover it yet; otherwise every way it disagrees.
fn run_one(path: &Path, scratch: &Path) -> Option<Vec<String>> {
    let text = std::fs::read_to_string(path).unwrap();
    // Pending programs wait on a stage before erasure; a `main` that
    // returns another type is for the differential runner only.
    if text.contains("//~ pending")
        || !(text.contains("fn main() -> u32") || text.contains("fn main() {"))
    {
        return None;
    }
    let name = path.file_stem().unwrap().to_string_lossy().to_string();
    let dir = scratch.join(&name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.prvb"), &text).unwrap();
    // A stated exit status is the expectation; otherwise the old path's
    // status and output are, and only then is the old path run.
    let expected = text
        .lines()
        .find_map(|l| l.trim().strip_prefix("//~ exit "))
        .map(|n| n.trim().parse::<i32>().unwrap());
    let mut failures = Vec::new();
    let mut compiled = None;
    // Dev builds go through shared bodies, release builds specialize.
    for (backend, profile) in [
        ("c", "dev"),
        ("cranelift", "dev"),
        ("c", "release"),
        ("cranelift", "release"),
    ] {
        let new = proverb(
            &dir,
            &[
                "run",
                "--profile",
                profile,
                "--chapter13",
                "--loose",
                "--backend",
                backend,
                ".",
            ],
        );
        let stderr = String::from_utf8_lossy(&new.stderr);
        let at = format!("{name} ({backend} {profile})");
        if new.status.code().is_none() {
            failures.push(format!("{at}: {stderr}"));
            continue;
        }
        if let Some(code) = expected {
            if new.status.code() != Some(code) {
                failures.push(format!(
                    "{at}: exit {:?}, expected {code}\n{stderr}",
                    new.status.code()
                ));
            }
        } else {
            let old = proverb(
                &dir,
                &[
                    "run",
                    "--profile",
                    profile,
                    "--loose",
                    "--backend",
                    backend,
                    ".",
                ],
            );
            if (old.status.code(), &old.stdout) != (new.status.code(), &new.stdout) {
                failures.push(format!(
                    "{at}: the old path and the chapter 13 path differ: old {:?} {:?}, chapter 13 {:?} {:?}\n{stderr}",
                    old.status.code(),
                    String::from_utf8_lossy(&old.stdout),
                    new.status.code(),
                    String::from_utf8_lossy(&new.stdout),
                ));
            }
        }
        if stderr.contains("error") {
            failures.push(format!("{at}: {stderr}"));
        }
        if (backend, profile) == ("c", "release") {
            compiled = Some(new);
        }
    }
    // The compiler's own evaluator (`proverb-eval`) runs what a release
    // build compiles, and ends as the compiled program does.
    if let Some(compiled) = compiled {
        let evaluated = proverb(
            &dir,
            &[
                "run",
                "--profile",
                "release",
                "--chapter13",
                "--loose",
                "--evaluate",
                ".",
            ],
        );
        // The evaluator runs only code erased for its exact types; a
        // program that needs a form shared between types (a trait value's
        // table, say) is refused, which is its stated limit and no
        // disagreement (`TreeRun`: shared forms are refused).
        let refused = String::from_utf8_lossy(&evaluated.stderr).contains("which this run refuses");
        if !refused
            && (compiled.status.code(), &compiled.stdout)
                != (evaluated.status.code(), &evaluated.stdout)
        {
            failures.push(format!(
                "{name}: the compiled program and the compiler's evaluator differ: compiled {:?} {:?}, evaluated {:?} {:?}\n{}",
                compiled.status.code(),
                String::from_utf8_lossy(&compiled.stdout),
                evaluated.status.code(),
                String::from_utf8_lossy(&evaluated.stdout),
                String::from_utf8_lossy(&evaluated.stderr)
            ));
        }
    }
    Some(failures)
}
