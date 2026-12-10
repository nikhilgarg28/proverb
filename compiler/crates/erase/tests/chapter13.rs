//! Erasure of the chapter 13 corpus (`litmus-chapter13/`): every program
//! the checker accepts erases, and the IR it erases to passes the IR
//! verifier the backends rely on.

use proverb_core::chapter13::{Fixture, Program};
use proverb_erase::chapter13::{Checked13, erase};
use std::path::PathBuf;

fn corpus() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-chapter13")
}

fn read<T: serde::de::DeserializeOwned>(path: &std::path::Path) -> T {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

fn programs() -> Vec<(String, Program)> {
    let prelude: Program = read(&corpus().join("prelude.json"));
    let mut paths: Vec<_> = std::fs::read_dir(corpus())
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.to_string_lossy().ends_with(".accept.json"))
        .collect();
    paths.sort();
    paths
        .iter()
        .map(|p| {
            let f: Fixture = read(p);
            (f.name.clone(), f.whole(&prelude))
        })
        .collect()
}

#[test]
fn every_accepted_program_erases_to_verified_ir() {
    let programs = programs();
    assert!(programs.len() >= 50, "only {} programs", programs.len());
    let mut failures = vec![];
    // Trait values are checked but not yet compiled (RFC 0022; erasure with
    // member tables is a later step of that build): erasure refuses each
    // such program by name, and this counts them so none is missed when it
    // lands.
    let mut trait_values = 0;
    for (name, program) in &programs {
        let checked = Checked13::new(program).unwrap_or_else(|e| panic!("{name}: {e}"));
        match erase(&checked, 1) {
            Ok(ir) => {
                if let Err(e) = proverb_codegen::verify(&ir, 1) {
                    failures.push(format!("{name}: verifier: {e}"));
                }
            }
            Err(e)
                if name.starts_with("trait values, ")
                    && e.to_string()
                        .ends_with("does not support a trait value yet") =>
            {
                trait_values += 1
            }
            Err(e) => failures.push(format!("{name}: {e}")),
        }
    }
    assert_eq!(trait_values, 11, "trait value programs erasure refuses");
    assert!(
        failures.is_empty(),
        "{} of {} fail:\n{}",
        failures.len(),
        programs.len(),
        failures.join("\n")
    );
}

#[test]
fn erasure_does_not_depend_on_the_thread_count() {
    for (name, program) in programs() {
        let checked = Checked13::new(&program).unwrap();
        let one = erase(&checked, 1).map(|p| serde_json::to_string(&p).unwrap());
        for _ in 0..3 {
            let many = erase(&checked, 8).map(|p| serde_json::to_string(&p).unwrap());
            assert_eq!(one.as_ref().ok(), many.as_ref().ok(), "{name}");
        }
    }
}
