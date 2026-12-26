//! The standard library is checked once, as [`std_library`] makes it, and a
//! program is checked against it: only the program's own bodies are
//! checked (`core.syntax.decls`). That gives each program the verdict, and
//! its own bodies the proofs, that checking the whole program gives.

use proverb_core::chapter13 as c;
use proverb_elab::from_source::{
    chapter13_program, chapter13_program_after, chapter13_program_parallel, std_library,
};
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
    let (library, view, _) =
        std_library(st, &resolved, &checked, 0).expect("the covered library checks");
    let kernel = c::kernel::LibraryKernel::admit(st, &library).unwrap();
    let in_library: BTreeSet<&str> = library.fns.iter().map(|(n, _)| n.as_str()).collect();
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../testkit/tests/source-runs/");
    for name in PROGRAMS {
        let text = std::fs::read_to_string(format!("{dir}{name}")).expect("the program reads");
        let resolved = resolve(PackageSource::from_example(&text));
        let checked = check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{name} type checks");
        let whole = chapter13_program(st, &resolved, &checked)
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
    logic_definitions_do_not_depend_on_the_number_of_workers(st, &library, &view);
}

/// Logic definitions and contracts that leave proofs to the search are the
/// same on one worker and on several, as is the error of the first that has
/// no proof. Called with the library made above, which is slow to make.
fn logic_definitions_do_not_depend_on_the_number_of_workers(
    st: &mut proverb_store::terms::Store,
    library: &c::Program,
    view: &proverb_elab::from_typed::Env,
) {
    for (bound, holds) in [(2, true), (0, false)] {
        let text = format!(
            "logic fn below(n: Nat) -> Nat needs(@(0 < n)) {{ n - 1 }}
            logic fn first(n: Nat) -> Nat {{ below(n + 1) }}
            logic fn second(n: Nat) -> Nat {{ below(n + 2) + first(n) }}
            logic fn third(n: Nat) -> Nat {{ below(second(n) + 3) }}
            logic fn small(n: Nat) -> @(n < n + {bound}) {{ _ }}
            logic fn also(n: Nat) -> @(n + 1 < n + {bound}) {{ _ }}
            #[decreases(e)]
            logic fn power(b: Nat, e: Nat) -> Nat {{
                if decide!(e === 0) {{ 1 }} else {{ b * power(b, e - 1) }}
            }}
            logic fn root(n: Nat) -> Nat {{ below(power(n, 2) + 1) }}
            fn one(x: u32) -> u32 needs(@(below(x + 1) < 10)) {{ x }}
            fn two(x: u32) -> u32 needs(@(below(x + 2) < 10)) {{ x }}
            fn main() {{}}"
        );
        let resolved = resolve(PackageSource::from_example(&text));
        let mut on = |workers: usize| {
            let checked = check_with_locals(&resolved, 1);
            assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
            let made = chapter13_program_parallel(
                st,
                &resolved,
                checked,
                view,
                library,
                workers.into(),
                None,
            );
            made.map(|(p, _)| p).map_err(|stop| stop.why)
        };
        let one = on(1);
        assert_eq!(one.is_ok(), holds, "{:?}", one.err());
        for workers in [2, 4] {
            assert!(on(workers) == one, "{workers} workers differ");
        }
    }
}

#[test]
fn an_unsolved_library_proof_identifies_its_source() {
    // The real foundation names types of the real std, which this one is not.
    let mut packages = PackageSource::from_example(
        "// file: app/main.prvb\nfn main() {}\n// file: std/broken.prvb\nfn broken() { prove!(false); }\n// file: foundation/lib.prvb\n",
    );
    for p in packages.iter_mut().filter(|p| p.name != "app") {
        p.standard = true;
    }
    let resolved = resolve(packages);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let error = std_library(&mut c::new_store(), &resolved, &checked, 0)
        .err()
        .expect("accepted an unprovable library assertion");
    assert!(
        error.contains("broken.prvb:1:") && error.contains("prove!(false)"),
        "{error}"
    );
}

/// Replay the whole filled library once, then validate only extensions of
/// that exact prefix. No search results or checker sessions cross stores.
#[test]
fn filled_library_and_source_clients_replay_without_search() {
    let resolved = resolve(PackageSource::from_example("fn main() {}"));
    let checked = check_with_locals(&resolved, 1);
    let mut source = c::new_store();
    let (library, view, _) = std_library(&mut source, &resolved, &checked, 0).unwrap();
    let kernel = c::kernel::LibraryKernel::admit(&mut source, &library).unwrap();

    let mut fresh = c::new_store();
    let mut replay = library.clone();
    replay.ids(&mut c::ids::Moved::new(&source, &mut fresh));
    c::check::check_program(&mut fresh, &replay).expect("filled std without search");
    let prefix = c::kernel::LibraryKernel::admit(&mut fresh, &replay).unwrap();

    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../testkit/tests/source-runs/");
    for name in [
        "branch-facts.prvb",
        "contract-holes.prvb",
        "logic-holes.prvb",
        "loop-exits.prvb",
        "matches-facts.prvb",
        "proof-application.prvb",
        "where-bound-call.prvb",
        "size-int-impls.prvb",
    ] {
        let text = std::fs::read_to_string(format!("{dir}{name}")).unwrap();
        let resolved = resolve(PackageSource::from_example(&text));
        assert_eq!(resolved.errors(), 0, "{name}: {}", resolved.render());
        let checked = check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{name}: {}", checked.render(&resolved));
        let (mut client, _) =
            chapter13_program_after(&mut source, &resolved, &checked, &view, &library)
                .unwrap_or_else(|s| panic!("{name}: {}", s.why));
        if name == "branch-facts.prvb" {
            // Guard against a vacuous replay if search is enabled by default.
            assert!(c::check::check_program_over(&mut source, &client, None, &kernel).is_err());
        }
        c::check::check_and_fill(&mut source, &mut client, &FactSearch, Some(&kernel), 2)
            .unwrap_or_else(|e| panic!("{name} filling: {e}"));
        client.ids(&mut c::ids::Moved::new(&source, &mut fresh));
        c::check::check_program_over(&mut fresh, &client, None, &prefix)
            .unwrap_or_else(|e| panic!("{name} replay: {e}"));
    }
}
