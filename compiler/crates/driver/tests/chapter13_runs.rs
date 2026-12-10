//! `proverb run --chapter13` on the source programs of
//! `testkit/tests/source-runs/`: each program the chapter 13 path covers
//! runs, on each backend, with the exit status and output of the old path.
//! A program the old path does not cover states its exit status instead,
//! on a line `//~ exit N`.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// The toolchain's standard library for these runs, built once.
fn sysroot() -> PathBuf {
    PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("chapter13-sysroot")
}

fn proverb(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_proverb"))
        .env("PROVERB_SYSROOT", sysroot())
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
    let built = proverb(Path::new(env!("CARGO_MANIFEST_DIR")), &["std", "build"]);
    assert!(
        built.status.success(),
        "proverb std build failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let mut paths: Vec<PathBuf> = std::fs::read_dir(&sources)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "prvb"))
        .collect();
    paths.sort();
    let mut ran = 0;
    for path in paths {
        let text = std::fs::read_to_string(&path).unwrap();
        // Pending programs wait on a stage before erasure; a `main` that
        // returns another type is for the differential runner only.
        if text.contains("//~ pending")
            || !(text.contains("fn main() -> u32") || text.contains("fn main() {"))
        {
            continue;
        }
        let name = path.file_stem().unwrap().to_string_lossy().to_string();
        let dir = scratch.join(&name);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("main.prvb"), &text).unwrap();
        let mut compiled = None;
        // Dev builds go through shared bodies, release builds specialize.
        for (backend, profile) in [
            ("c", "dev"),
            ("cranelift", "dev"),
            ("c", "release"),
            ("cranelift", "release"),
        ] {
            let expected = text
                .lines()
                .find_map(|l| l.trim().strip_prefix("//~ exit "))
                .map(|n| n.trim().parse::<i32>().unwrap());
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
            assert!(
                new.status.code().is_some(),
                "{name} ({backend} {profile}): {}",
                String::from_utf8_lossy(&new.stderr)
            );
            if let Some(code) = expected {
                assert_eq!(
                    Some(code),
                    new.status.code(),
                    "{name} ({backend} {profile}): {}",
                    String::from_utf8_lossy(&new.stderr)
                );
            } else {
                assert_eq!(
                    (old.status.code(), &old.stdout),
                    (new.status.code(), &new.stdout),
                    "{name} ({backend} {profile}): the old path and the chapter 13 path differ\n{}",
                    String::from_utf8_lossy(&new.stderr)
                );
            }
            assert!(
                !String::from_utf8_lossy(&new.stderr).contains("error"),
                "{name} ({backend} {profile}): {}",
                String::from_utf8_lossy(&new.stderr)
            );
            if (backend, profile) == ("c", "release") {
                compiled = Some(new);
            }
        }
        // The compiler's own evaluator (`proverb-eval`) runs what a release
        // build compiles, and ends as the compiled program does.
        let compiled = compiled.unwrap();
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
        assert_eq!(
            (compiled.status.code(), &compiled.stdout),
            (evaluated.status.code(), &evaluated.stdout),
            "{name}: the compiled program and the compiler's evaluator differ\n{}",
            String::from_utf8_lossy(&evaluated.stderr)
        );
        ran += 1;
    }
    assert!(ran >= 4, "only {ran} programs ran");
}
