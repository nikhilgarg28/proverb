//! Every stage gives the same output on one thread as on many
//! (`design/performance.md`: the item is the unit of parallel work, and the
//! result does not depend on how items are scheduled).
//!
//! The litmus programs run through type checking and elaboration, and the
//! core programs of `litmus-chapter13/` through erasure and C generation, once
//! on one thread and once on `MANY` threads; the outputs must be equal byte
//! for byte. Each run on many threads is repeated, since a scheduling
//! difference shows up only on some runs.

use std::fs;
use std::path::PathBuf;

use proverb_core::chapter13 as core;
use proverb_erase::chapter13::{Checked13, erase};
use proverb_resolve::{PackageSource, parse_all, resolve_beside};
use proverb_syntax::render_text;
use proverb_target::Target;
use proverb_testkit::{litmus, test_options};
use proverb_types::{check_beside_prefix, check_with_prefix};

const MANY: usize = 8;
const RUNS: usize = 3;

/// Every litmus program, accepted, rejected and open.
fn programs() -> Vec<PathBuf> {
    let mut out = Vec::new();
    for topic in fs::read_dir(litmus::root()).unwrap() {
        let topic = topic.unwrap().path();
        if !topic.is_dir() {
            continue;
        }
        for file in fs::read_dir(&topic).unwrap() {
            let file = file.unwrap().path();
            if file.extension().is_some_and(|e| e == "prvb") {
                out.push(file);
            }
        }
    }
    out.sort();
    out
}

/// What type checking and elaboration make of a program on `threads`
/// threads: every diagnostic as rendered, each file's local types, and the
/// elaborated core as JSON. The library's bodies are checked like the
/// driver does, not again for each program: the test below covers them.
fn front(text: &str, threads: usize) -> String {
    let target = Target::host();
    let prefix = proverb_sysroot::prefix(target);
    let sources = PackageSource::from_example(text);
    let parsed = parse_all(&sources, threads);
    let resolved = resolve_beside(&prefix.resolved, sources, parsed, threads);
    let checked = check_beside_prefix(&prefix.types, &resolved, threads, true, target);
    let mut out = resolved.render();
    for (i, types) in checked.files.iter().enumerate() {
        let f = &resolved.world.files[i];
        let source = f.source();
        for d in &types.diags {
            out.push_str(&render_text(&source, d));
        }
        for (span, name, ty) in &types.locals {
            out.push_str(&format!(
                "{}:{}..{} {name}: {ty}\n",
                f.path, span.start, span.end
            ));
        }
    }
    if resolved.errors() + checked.errors() > 0 {
        return out;
    }
    let library = proverb_sysroot::ensure(target, &mut |w| eprintln!("{w}")).unwrap();
    let mut st = library.new_store();
    match proverb_elab::from_source::chapter13_program_parallel(
        &mut st,
        &resolved,
        checked,
        &library.env,
        library.base(),
        threads,
        None,
    ) {
        Ok((program, _)) => {
            // The shared library is identical across runs. Compare all
            // client declarations, including unsolved proof obligations.
            let client = program.declarations_after(&library.program).unwrap();
            out.push_str(
                &core::terms::with_store(&mut st, || serde_json::to_string(&client)).unwrap(),
            );
        }
        Err(stop) => out.push_str(&format!("{stop:?}")),
    }
    out
}

/// Every diagnostic and local type of the standard library's own bodies.
fn library_bodies(threads: usize) -> String {
    let target = Target::host();
    let prefix = proverb_sysroot::prefix(target);
    let sources = PackageSource::from_example("fn main() {}\n");
    let parsed = parse_all(&sources, threads);
    let resolved = resolve_beside(&prefix.resolved, sources, parsed, threads);
    let checked = check_with_prefix(&prefix.types, &resolved, threads, true, target);
    let mut out = String::new();
    for (i, types) in checked.files.iter().enumerate() {
        let f = &resolved.world.files[i];
        let source = f.source();
        for d in &types.diags {
            out.push_str(&render_text(&source, d));
        }
        for (span, name, ty) in &types.locals {
            out.push_str(&format!(
                "{}:{}..{} {name}: {ty}\n",
                f.path, span.start, span.end
            ));
        }
    }
    out
}

#[test]
fn the_library_bodies_check_the_same_on_any_thread_count() {
    let one = library_bodies(1);
    assert!(
        one.contains(": "),
        "no local types of the library were recorded"
    );
    for _ in 0..RUNS {
        assert!(
            library_bodies(MANY) == one,
            "the library's bodies differ on {MANY} threads"
        );
    }
}

#[test]
fn type_checking_and_elaboration_do_not_depend_on_the_thread_count() {
    let programs = programs();
    assert!(programs.len() >= 300, "only {} programs", programs.len());
    // the programs are independent: several at a time
    let differ = proverb_resolve::in_parallel(programs.len(), 0, |i| {
        let text = fs::read_to_string(&programs[i]).unwrap();
        let one = front(&text, 1);
        (0..RUNS)
            .any(|_| front(&text, MANY) != one)
            .then(|| litmus::name(&programs[i]))
    });
    let differ: Vec<_> = differ.into_iter().flatten().collect();
    assert!(
        differ.is_empty(),
        "output on {MANY} threads differs from one thread: {differ:#?}"
    );
}

/// Exercise C emission even for functions with no host entry point.
/// IR determinism is checked independently in erase/tests/chapter13.rs.
fn emit(ir: &proverb_erase::Program, threads: usize) -> Result<String, String> {
    let mut options = test_options();
    options.threads = threads;
    proverb_backend_c::emit(ir, &options).map_err(|e| e.to_string())
}

#[test]
fn code_generation_does_not_depend_on_the_thread_count() {
    let mut prelude = core::prelude().clone();
    prelude.freeze();
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-chapter13");
    let mut emitted = 0;
    for file in fs::read_dir(dir).unwrap() {
        let path = file.unwrap().path();
        if !path.to_string_lossy().ends_with(".accept.json") {
            continue;
        }
        let mut st = core::new_store();
        let text = fs::read_to_string(&path).unwrap();
        let fixture: core::Fixture =
            core::terms::with_store(&mut st, || core::terms::from_json(&text)).unwrap();
        let program = fixture.whole(&mut st, &prelude);
        let checked = Checked13::new(&mut st, &program)
            .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        let Ok(ir) = erase(&checked, checked.target(), 1) else {
            continue;
        };
        let one = emit(&ir, 1);
        emitted += usize::from(one.is_ok());
        for _ in 0..RUNS {
            assert_eq!(emit(&ir, MANY), one, "{}", path.display());
        }
    }
    assert!(emitted >= 50, "only {emitted} C programs emitted");
}
