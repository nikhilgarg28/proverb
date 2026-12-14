//! Every stage gives the same output on one thread as on many
//! (`design/performance.md`: the item is the unit of parallel work, and the
//! result does not depend on how items are scheduled).
//!
//! The litmus programs run through type checking and elaboration, and the
//! core programs of `litmus-core/` through erasure and C generation, once
//! on one thread and once on `MANY` threads; the outputs must be equal byte
//! for byte. Each run on many threads is repeated, since a scheduling
//! difference shows up only on some runs.

use std::fs;
use std::path::PathBuf;

use proverb_elab::elaborate;
use proverb_resolve::{PackageSource, resolve};
use proverb_syntax::{Source, render_text};
use proverb_testkit::{fixtures, litmus, test_options};
use proverb_types::check_with_locals;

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
/// elaborated core as JSON.
fn front(text: &str, threads: usize) -> String {
    let resolved = resolve(PackageSource::from_example(text));
    let checked = check_with_locals(&resolved, threads);
    let mut out = String::new();
    for (i, types) in checked.files.iter().enumerate() {
        let f = &resolved.world.files[i];
        let source = Source::new(&f.path, &f.text);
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
    let elaborated = elaborate(&resolved, &checked, threads);
    for (file, d) in &elaborated.diags {
        let f = &resolved.world.files[file.0 as usize];
        out.push_str(&render_text(&Source::new(&f.path, &f.text), d));
    }
    out.push_str(&serde_json::to_string(&elaborated.program).unwrap());
    out
}

#[test]
fn type_checking_and_elaboration_do_not_depend_on_the_thread_count() {
    let mut differ = vec![];
    let programs = programs();
    assert!(programs.len() >= 300, "only {} programs", programs.len());
    for path in &programs {
        let text = fs::read_to_string(path).unwrap();
        let one = front(&text, 1);
        for _ in 0..RUNS {
            if front(&text, MANY) != one {
                differ.push(litmus::name(path));
                break;
            }
        }
    }
    assert!(
        differ.is_empty(),
        "output on {MANY} threads differs from one thread: {differ:#?}"
    );
}

/// Erasure's runtime IR as JSON, and the C generated from it, on `threads`
/// threads; `None` where the program is rejected or cannot be lowered.
fn back(program: &proverb_core::Program, threads: usize) -> Option<String> {
    let checked = proverb_erase::Checked::new(program).ok()?;
    let ir = proverb_erase::erase(&checked, threads).ok()?;
    let mut out = serde_json::to_string(&ir).unwrap();
    let mut options = test_options();
    options.threads = threads;
    if let Ok(c) = proverb_backend_c::emit(&ir, &options) {
        out.push_str(&c);
    }
    Some(out)
}

#[test]
fn erasure_and_code_generation_do_not_depend_on_the_thread_count() {
    let mut differ = vec![];
    let mut lowered = 0;
    for (path, fixture) in fixtures() {
        let Some(one) = back(&fixture.program, 1) else {
            continue;
        };
        lowered += 1;
        for _ in 0..RUNS {
            if back(&fixture.program, MANY).as_ref() != Some(&one) {
                differ.push(path.display().to_string());
                break;
            }
        }
    }
    assert!(lowered >= 50, "only {lowered} core programs were lowered");
    assert!(
        differ.is_empty(),
        "output on {MANY} threads differs from one thread: {differ:#?}"
    );
}
