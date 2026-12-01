//! The core checkers against the litmus programs exported from the Lean model.

use proverb_core::syntax::{FnDecl, Stmt};
use proverb_core::{Fixture, check_program, check_program_on, reference};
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
        let by_the_reference = reference::check_program(&f.program);
        if by_the_reference.is_ok() != (f.expect == "accept") {
            wrong.push(format!(
                "{file}: expected {}, the reference says {by_the_reference:?}",
                f.expect
            ));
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

/// A program of `n` copies of an accepted function, named `f0`, `f1`, ...
fn many(n: usize) -> proverb_core::Program {
    let (_, fixture) = fixtures()
        .into_iter()
        .find(|(file, _)| file == "plain-values.accept.json")
        .expect("the plain-values program is exported");
    let mut prog = fixture.program;
    let main = prog.fns.iter().find(|f| f.name == "main").unwrap().clone();
    for i in 0..n {
        prog.fns.push(FnDecl {
            lresults: Vec::new(),
            ret_mode: proverb_core::Mode::Val,
            name: format!("f{i}"),
            ..main.clone()
        });
    }
    prog
}

#[test]
fn the_verdict_does_not_depend_on_the_number_of_threads() {
    let prog = many(3000);
    for threads in [1, 2, 3, 8, 0] {
        assert_eq!(
            check_program_on(&prog, threads),
            Ok(()),
            "{threads} threads"
        );
    }
}

#[test]
fn the_error_is_that_of_the_first_rejected_function_on_any_number_of_threads() {
    let mut prog = many(3000);
    // From f100 on, every body reaches its end without returning. Threads
    // then reject different functions at about the same moment, and the
    // one that rejects f100 is seldom the first to report.
    for f in prog.fns.iter_mut() {
        let late = f
            .name
            .strip_prefix('f')
            .and_then(|i| i.parse::<usize>().ok())
            .is_some_and(|i| i >= 100);
        if late {
            f.body = Some(Stmt::Block(vec![Stmt::Skip; 8]));
        }
    }
    let want = reference::check_program(&prog);
    assert!(
        want.as_ref().is_err_and(|e| e.starts_with("f100: ")),
        "{want:?}"
    );
    for threads in [1, 2, 3, 8, 0] {
        for _ in 0..20 {
            assert_eq!(check_program_on(&prog, threads), want, "{threads} threads");
        }
    }
}
