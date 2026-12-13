//! `using` blocks through the chapter 13 pipeline (`ops.using`): each
//! program of `tests/using/` elaborates, against the standard library
//! checked once, and the core checker accepts it.

use proverb_core::chapter13 as c;
use proverb_elab::from_source::{chapter13_program_after, std_env, std_library};
use proverb_elab::from_typed::FactSearch;
use proverb_resolve::{PackageSource, resolve};
use proverb_types::check_with_locals;

#[test]
fn using_blocks_check_through_core() {
    let resolved = resolve(PackageSource::from_example("fn main() {}"));
    let checked = check_with_locals(&resolved, 1);
    let st = &mut c::new_store();
    let library = std_library(st, &resolved, &checked, 64).expect("the covered library checks");
    let kernel = c::kernel::LibraryKernel::admit(st, &library).unwrap();
    let view = std_env(st, &resolved, &checked, 64).expect("the covered library elaborates");
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/using");
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    paths.sort();
    let mut failures = Vec::new();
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
    assert!(paths.len() >= 2);
}
