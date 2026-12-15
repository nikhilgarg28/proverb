//! The standard library is checked once, as [`std_library`] makes it, and a
//! program is checked against it: only the program's own bodies are
//! checked (`core.syntax.decls`). That gives each program the verdict, and
//! its own bodies the proofs, that checking the whole program gives.

use proverb_core::chapter13 as c;
use proverb_elab::from_source::{chapter13_program, chapter13_program_after, std_library};
use proverb_elab::from_typed::FactSearch;
use proverb_resolve::{PackageSource, resolve};
use proverb_types::check_with_locals;
use std::collections::BTreeSet;

/// Source runs with impls at std types and std trait bounds. Checking a
/// whole program re-checks every std body, so this keeps to two.
const PROGRAMS: &[&str] = &["size-int-impls.prvb", "where-bound-call.prvb"];

/// The verdict, and the bodies of the program's own functions with every
/// proof written in.
fn own_bodies(
    st: &mut proverb_store::terms::Store,
    p: &c::Program,
    fills: &c::Fills,
    own: &BTreeSet<String>,
) -> Vec<(String, c::Stmt)> {
    let mut out: Vec<_> = p
        .clone()
        .filled(st, fills)
        .bodies
        .into_iter()
        .filter(|(n, _)| own.contains(n))
        .collect();
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

#[test]
fn a_program_checked_against_the_library_is_checked_as_a_whole() {
    let resolved = resolve(PackageSource::from_example("fn main() {}"));
    let checked = check_with_locals(&resolved, 1);
    // one store: the bodies of both programs compare by their ids
    let st = &mut c::new_store();
    let (library, view) = std_library(st, &resolved, &checked).expect("the covered library checks");
    let kernel = c::kernel::LibraryKernel::admit(st, &library).unwrap();
    let in_library: BTreeSet<&str> = library.fns.iter().map(|(n, _)| n.as_str()).collect();
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../testkit/tests/source-runs/");
    for name in PROGRAMS {
        let text = std::fs::read_to_string(format!("{dir}{name}")).expect("the program reads");
        let resolved = resolve(PackageSource::from_example(&text));
        let checked = check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{name} type checks");
        let whole = chapter13_program(st, &resolved, &checked, 64)
            .map(|(p, _)| p.after(c::prelude()))
            .map_err(|s| s.why);
        let after = chapter13_program_after(st, &resolved, &checked, &view, &library)
            .map(|(p, _)| p)
            .map_err(|s| s.why);
        let (whole, after) = match (whole, after) {
            (Ok(w), Ok(a)) => (w, a),
            (Err(_), Err(_)) => continue,
            (w, a) => panic!("{name}: elaboration differs: {:?} / {:?}", w.err(), a.err()),
        };
        let own: BTreeSet<String> = after
            .fns
            .iter()
            .map(|(n, _)| n.clone())
            .filter(|n| !in_library.contains(n.as_str()))
            .collect();
        let w = c::check::check_program_with(st, &whole, Some(&FactSearch));
        let a = c::check::check_program_over(st, &after, Some(&FactSearch), &kernel);
        match (w, a) {
            (Ok(wf), Ok(af)) => assert_eq!(
                own_bodies(st, &whole, &wf, &own),
                own_bodies(st, &after, &af, &own),
                "{name}: the program's own bodies differ"
            ),
            (Err(w), Err(a)) => assert_eq!(w.to_string(), a.to_string(), "{name}"),
            (w, a) => panic!("{name}: verdicts differ: {:?} / {:?}", w.err(), a.err()),
        }
    }
}

#[test]
fn an_unsolved_library_proof_identifies_its_source() {
    let mut packages = PackageSource::from_example(
        "// file: app/main.prvb\nfn main() {}\n// file: std/broken.prvb\nfn broken() { prove!(false); }",
    );
    packages
        .iter_mut()
        .find(|p| p.name == "std")
        .unwrap()
        .standard = true;
    let resolved = resolve(packages);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let error = std_library(&mut c::new_store(), &resolved, &checked)
        .expect_err("accepted an unprovable library assertion");
    assert!(
        error.contains("broken.prvb:1:") && error.contains("prove!(false)"),
        "{error}"
    );
}
