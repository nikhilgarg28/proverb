use proverb_core::chapter13 as c;
use proverb_elab::from_source::{chapter13_program_after, std_library};
use proverb_elab::from_typed::FactSearch;
use proverb_resolve::{PackageSource, resolve};
use proverb_types::check_with_locals;
use std::sync::atomic::Ordering::Relaxed;

#[test]
fn scratch_some() {
    let resolved = resolve(PackageSource::from_example("fn main() {}"));
    let checked = check_with_locals(&resolved, 1);
    let mut st = c::new_store();
    let (library, view, _) = std_library(&mut st, &resolved, &checked, 0).unwrap();
    let kernel = c::kernel::LibraryKernel::admit(&mut st, &library).unwrap();
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../testkit/tests/source-runs/");
    let mut files: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "prvb")).collect();
    files.sort();
    let (mut seen, mut differ) = (0, 0);
    for path in files {
        let text = std::fs::read_to_string(&path).unwrap();
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let hidden = text.contains("Some<") || text.contains("Any<");
        let resolved = resolve(PackageSource::from_example(&text));
        if resolved.errors() != 0 { println!("{name}: resolve"); continue; }
        let checked = check_with_locals(&resolved, 1);
        if checked.errors() != 0 { println!("{name}: types"); continue; }
        let mut out = vec![];
        for only_scope in [false, true] {
            c::lower::SCRATCH_ONLY_SCOPE.store(only_scope, Relaxed);
            c::lower::SCRATCH_SCOPE.store(0, Relaxed);
            c::lower::SCRATCH_VALUE.store(0, Relaxed);
            let got = match chapter13_program_after(&mut st, &resolved, &checked, &view, &library) {
                Err(s) => format!("elab: {}", s.why),
                Ok((mut client, _)) => match c::check::check_and_fill(&mut st, &mut client, &FactSearch, Some(&kernel), 1) {
                    Err(e) => format!("fill: {e}"),
                    Ok(_) => c::check::check_program_over(&mut st, &client, None, &kernel).map_or_else(|e| format!("replay: {e}"), |_| "ok".into()),
                },
            };
            out.push((got, c::lower::SCRATCH_SCOPE.load(Relaxed), c::lower::SCRATCH_VALUE.load(Relaxed)));
        }
        seen += 1;
        let bad = out[0].0 != out[1].0;
        if bad { differ += 1; }
        if bad || hidden || out[0].2 > 0 || out[0].0 != "ok" { println!("{name}: {out:?}"); }
    }
    println!("{seen} programs, {differ} differ");
}
