//! Erasure of the chapter 13 corpus (`litmus-chapter13/`): every program
//! the checker accepts erases, and the IR it erases to passes the IR
//! verifier the backends rely on.

use proverb_core::chapter13::{self as c, Fixture, Program};
use proverb_erase::chapter13::{Checked13, erase};
use proverb_store::terms::Store;
use std::path::PathBuf;

fn corpus() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-chapter13")
}

fn read<T: serde::de::DeserializeOwned>(st: &mut Store, path: &std::path::Path) -> T {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    c::terms::with_store(st, || serde_json::from_str(&text))
        .unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The corpus's accepted programs, their terms in one store.
fn programs() -> (Store, Vec<(String, Program)>) {
    let mut st = c::new_store();
    let st = &mut st;
    let prelude: Program = read(st, &corpus().join("prelude.json"));
    let mut paths: Vec<_> = std::fs::read_dir(corpus())
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.to_string_lossy().ends_with(".accept.json"))
        .collect();
    paths.sort();
    let programs = paths
        .iter()
        .map(|p| {
            let f: Fixture = read(st, p);
            (f.name.clone(), f.whole(st, &prelude))
        })
        .collect();
    (std::mem::replace(st, c::new_store()), programs)
}

#[test]
fn every_accepted_program_erases_to_verified_ir() {
    let (mut st, programs) = programs();
    assert!(programs.len() >= 50, "only {} programs", programs.len());
    let mut failures = vec![];
    // Trait values are checked but not yet compiled (RFC 0022; erasure with
    // member tables is a later step of that build): erasure refuses each
    // such program by name, and this counts them so none is missed when it
    // lands.
    let mut trait_values = 0;
    for (name, program) in &programs {
        let checked = Checked13::new(&mut st, program).unwrap_or_else(|e| panic!("{name}: {e}"));
        match erase(&checked, proverb_target::Target::LITTLE_64, 1) {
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
    let (mut st, programs) = programs();
    for (name, program) in programs {
        let checked = Checked13::new(&mut st, &program).unwrap();
        let one = erase(&checked, proverb_target::Target::LITTLE_64, 1)
            .map(|p| serde_json::to_string(&p).unwrap());
        for _ in 0..3 {
            let many = erase(&checked, proverb_target::Target::LITTLE_64, 8)
                .map(|p| serde_json::to_string(&p).unwrap());
            assert_eq!(one.as_ref().ok(), many.as_ref().ok(), "{name}");
        }
    }
}

/// For a 32-bit target, sizes, offsets, indexes and type records are 32-bit
/// `usize`s: every accepted program that has no pointer-sized integer of its
/// own (its Core says those are 64-bit) erases, shared bodies included, to
/// IR the verifier accepts, and the type records hold `u32`s.
#[test]
fn programs_erase_for_a_32_bit_target() {
    use proverb_erase::chapter13::{Specialization, erase_with};
    use proverb_target::{Endian, PointerWidth, Target};
    let target = Target {
        pointer_width: PointerWidth::W32,
        endian: Endian::Little,
    };
    let mut failures = vec![];
    let mut erased = 0;
    let mut records = 0;
    let (mut st, programs) = programs();
    for (name, program) in programs {
        if c::terms::with_store(&mut st, || serde_json::to_string(&program))
            .unwrap()
            .contains("\"size\":true")
        {
            continue;
        }
        let checked = Checked13::new(&mut st, &program).unwrap();
        for policy in [
            Specialization::AlwaysSpecialize,
            Specialization::AlwaysShare,
        ] {
            // what does not erase at 64 bits yet is the 64-bit tests' to list
            if erase_with(&checked, Target::LITTLE_64, policy, 1).is_err() {
                continue;
            }
            match erase_with(&checked, target, policy, 1) {
                Ok(ir) => {
                    erased += 1;
                    assert_eq!(ir.pointer_bits(), 32);
                    if let Err(e) = proverb_codegen::verify(&ir, 1) {
                        failures.push(format!("{name}: verifier: {e}"));
                    }
                    for s in ir.structs.iter().filter(|s| s.name.starts_with("record")) {
                        records += 1;
                        for f in s
                            .fields
                            .iter()
                            .filter(|f| f.name == "size" || f.name == "align")
                        {
                            if ir.types[f.ty.0] != proverb_erase::Type::U32 {
                                failures
                                    .push(format!("{name}: record field {} is not u32", f.name));
                            }
                        }
                    }
                }
                Err(e) => failures.push(format!("{name}: {e}")),
            }
        }
    }
    assert!(erased >= 50, "only {erased} erased");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    eprintln!("{erased} erased, {records} type records");
}
