//! `using` blocks (`ops.using`) and `?` with try blocks (`ops.try`)
//! through the chapter 13 pipeline, against the standard library checked
//! once: each program of `tests/using/` and each accepted litmus program
//! of `litmus/ops-try/` elaborates and the core checker accepts it; each
//! rejected one that marks an elaboration error (`P03xx`) stops there
//! with that code, or the core checker rejects it.

use proverb_core::chapter13 as c;
use proverb_elab::from_source::{chapter13_program_after, std_env, std_library};
use proverb_elab::from_typed::FactSearch;
use proverb_resolve::{PackageSource, resolve};
use proverb_types::check_with_locals;

#[test]
fn scoped_blocks_check_through_core() {
    let resolved = resolve(PackageSource::from_example("fn main() {}"));
    let checked = check_with_locals(&resolved, 1);
    let st = &mut c::new_store();
    let library = std_library(st, &resolved, &checked, 64).expect("the covered library checks");
    let kernel = c::kernel::LibraryKernel::admit(st, &library).unwrap();
    let view = std_env(st, &resolved, &checked, 64).expect("the covered library elaborates");
    let files = |dir: &str| {
        let mut paths: Vec<_> = std::fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        paths.sort();
        paths
    };
    let mut paths = files(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/using"));
    let litmus = files(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../litmus/ops-try"
    ));
    let (rejects, accepts): (Vec<_>, Vec<_>) = litmus
        .into_iter()
        .partition(|p| p.to_string_lossy().ends_with(".reject.prvb"));
    paths.extend(accepts);
    let mut failures = Vec::new();
    for path in &rejects {
        let text = std::fs::read_to_string(path).unwrap();
        // the elaboration error the program marks, if any
        let Some(code) = text
            .split("//~ error[P")
            .nth(1)
            .and_then(|r| r.get(..4))
            .filter(|c| c.starts_with('3'))
            .and_then(|c| c.parse::<u16>().ok())
        else {
            continue;
        };
        let resolved = resolve(PackageSource::from_example(&text));
        let checked = check_with_locals(&resolved, 1);
        let name = path.file_name().unwrap().to_string_lossy();
        match chapter13_program_after(st, &resolved, &checked, &view, &library) {
            Err(s) => match &s.diagnostic {
                Some((d, _)) if d.code == code => {}
                _ => failures.push(format!("{name}: stops, but not with P0{code}: {}", s.why)),
            },
            Ok((p, _)) => {
                if c::check::check_program_over(st, &p, Some(&FactSearch), &kernel).is_ok() {
                    failures.push(format!("{name}: accepted"));
                }
            }
        }
    }
    for path in &paths {
        let text = std::fs::read_to_string(path).unwrap();
        let resolved = resolve(PackageSource::from_example(&text));
        let checked = check_with_locals(&resolved, 1);
        let name = path.file_name().unwrap().to_string_lossy();
        if resolved.errors() + checked.errors() > 0 {
            failures.push(format!(
                "{name}: {}{}",
                resolved.render(),
                checked.render(&resolved)
            ));
            continue;
        }
        match chapter13_program_after(st, &resolved, &checked, &view, &library) {
            Err(s) => failures.push(format!("{name}: elaboration stops: {}", s.why)),
            Ok((p, _)) => {
                if let Err(e) = c::check::check_program_over(st, &p, Some(&FactSearch), &kernel) {
                    failures.push(format!("{name}: {e}"));
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(paths.len() >= 2 && !rejects.is_empty());
}
