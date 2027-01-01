//! Erasure of the chapter 13 corpus (`litmus-chapter13/`): every program
//! the checker accepts erases, but for those that a rule refuses to build
//! (`not-built.tsv`), and the IR it erases to passes the IR verifier the
//! backends rely on.

use proverb_core::chapter13::{self as c, Fixture, Program};
use proverb_erase::chapter13::{Checked13, erase};
use proverb_store::terms::Store;
use std::collections::BTreeMap;
use std::path::PathBuf;

fn corpus() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-chapter13")
}

fn read<T: serde::de::DeserializeOwned>(st: &mut Store, path: &std::path::Path) -> T {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    c::terms::with_store(st, || c::terms::from_json(&text))
        .unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// Keep only the prelude across fixtures. Each case owns a child store,
/// so temporary terms and the expanded program leave with that iteration.
fn programs() -> impl ExactSizeIterator<Item = (Store, String, Program)> {
    programs_of(".accept.json")
}

fn programs_of(kind: &str) -> impl ExactSizeIterator<Item = (Store, String, Program)> + use<> {
    let mut prelude = c::prelude().clone();
    prelude.freeze();
    let mut paths: Vec<_> = std::fs::read_dir(corpus())
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.to_string_lossy().ends_with(kind))
        .collect();
    paths.sort();
    paths.into_iter().map(move |path| {
        let mut st = c::new_store();
        let f: Fixture = read(&mut st, &path);
        let name = f.name.clone();
        let program = f.whole(&mut st, &prelude);
        (st, name, program)
    })
}

#[derive(Debug, Default)]
struct Coverage {
    missing: Vec<String>,
    refused: Vec<String>,
    eligible: usize,
    units: usize,
}

#[derive(PartialEq)]
enum Selection {
    NoEntry,
    Missing(String),
    Aot,
    Native {
        units: BTreeMap<String, proverb_codegen::Unit>,
        data: BTreeMap<String, proverb_codegen::ImageDefinition>,
    },
}

/// Exercise the publication boundary on the same accepted programs as
/// batch erasure. Ineligible closures stay on the AOT path. Once a closure
/// qualifies, every selected body must materialize, even on an untaken path.
fn verify_units(ir: proverb_erase::Program, totals: &mut Coverage) -> Result<Selection, String> {
    use proverb_codegen::{Options, PreparationError, Prepared, UnitRequest, VerifiedProgram};

    let verified = VerifiedProgram::new(ir, 1)?;
    let interface = verified.interface();
    let Some(main) = interface
        .program()
        .functions
        .iter()
        .position(|f| f.name == "main" && f.params.is_empty() && f.body.is_some())
    else {
        return Ok(Selection::NoEntry);
    };
    let options = Options::model_memory();
    let input = match Prepared::for_roots(interface, &options, &[main]) {
        Ok(input) => input,
        Err(PreparationError::MissingBinding(name)) => {
            return Ok(Selection::Missing(name));
        }
        Err(e) => return Err(e.to_string()),
    };
    let mut data = BTreeMap::new();
    let selected = UnitRequest::selected_with_data(&verified, &input, |name, d| {
        assert!(data.insert(name, d.definition()).is_none());
        Some(())
    });
    let catalog = proverb_codegen::UnitCatalog::select(&verified, &input, |symbol, _| {
        assert!(data.contains_key(&symbol));
        Some(())
    });
    assert_eq!(selected.is_some(), catalog.is_some());
    let Some(requests) = selected else {
        return Ok(Selection::Aot);
    };
    let catalog = catalog.unwrap();
    assert_eq!(
        catalog.uses_slot_stack(),
        requests.iter().any(UnitRequest::uses_slot_stack)
    );
    assert_eq!(requests.len(), input.emitted_functions().count());
    let mut units = BTreeMap::new();
    for request in &requests {
        let name = &request.function().name;
        let lazy = catalog.request(&request.symbol()).unwrap();
        assert!(std::ptr::eq(lazy.function(), request.function()));
        assert!(!lazy.is_materialized());
        let plan = request
            .plan()
            .ok_or_else(|| format!("cannot localize {name}"))?;
        let unit = plan.unit();
        let p = unit.program();
        assert_eq!(p.functions[0].name, *name);
        assert!((p.functions.iter().skip(1)).all(|f| f.body.is_none() && f.statements.is_empty()));
        unit.verify(1).map_err(|e| format!("{name}: {e}"))?;
        assert!(units.insert(request.symbol(), unit).is_none());
    }
    totals.eligible += 1;
    totals.units += requests.len();
    Ok(Selection::Native { units, data })
}

#[test]
fn every_accepted_program_erases_to_verified_ir() {
    let cases = programs();
    let count = cases.len();
    assert!(count >= 50, "only {count} programs");
    let mut failures = vec![];
    let mut coverage: [Coverage; 3] = std::array::from_fn(|_| Coverage::default());
    use proverb_erase::chapter13::{Erasure, Specialization};
    for (mut st, name, program) in cases {
        let checked = Checked13::new(&mut st, &program).unwrap_or_else(|e| panic!("{name}: {e}"));
        for (totals, policy) in coverage.iter_mut().zip([
            Specialization::AlwaysSpecialize,
            Specialization::AlwaysShare,
            Specialization::Threshold(3),
        ]) {
            let result = (|| -> Result<(), String> {
                let plan =
                    Erasure::new(&checked, checked.target(), policy).map_err(|e| e.to_string())?;
                let ir = match plan.collect(1) {
                    Err(e) if e.refusal().is_some() => {
                        totals.refused.push(format!("{e}\t{name}"));
                        return Ok(());
                    }
                    ir => ir.map_err(|e| e.to_string())?,
                };
                let eager = verify_units(ir, totals)?;
                if let Selection::Missing(binding) = &eager {
                    totals.missing.push(format!("{binding}\t{name}"));
                }
                if let Some(root) = plan.root("main") {
                    let projected = root.collect(2).map_err(|e| e.to_string())?;
                    let demand = verify_units(projected, &mut Coverage::default())?;
                    if eager != demand {
                        let why = match (&eager, &demand) {
                            (
                                Selection::Native { units: a, .. },
                                Selection::Native { units: b, .. },
                            ) if a == b => "initializer layout, content or import differs",
                            (Selection::Native { .. }, Selection::Native { .. }) => "units differ",
                            _ => "entry, binding or eligibility differs",
                        };
                        return Err(why.into());
                    }
                } else if eager != Selection::NoEntry {
                    return Err("missing main request".into());
                }
                Ok(())
            })();
            if let Err(e) = result {
                failures.push(format!("{name} ({policy:?}): {e}"));
            }
        }
    }

    assert!(
        failures.is_empty(),
        "{} failures across {} programs:\n{}",
        failures.len(),
        count,
        failures.join("\n")
    );
    // Lower bounds keep a narrower eligibility check from silently
    // passing by qualifying fewer closures. New cases may add coverage.
    // A change from one missing host binding to another, or a new
    // omission offset by a recovery, must be reviewed in every policy.
    let expected: Vec<_> = include_str!("missing-bindings.tsv").lines().collect();
    let refused: Vec<_> = include_str!("not-built.tsv").lines().collect();
    for (totals, (closures, units)) in coverage
        .iter_mut()
        .zip([(290, 422), (290, 512), (290, 462)])
    {
        totals.missing.sort();
        assert_eq!(totals.missing, expected);
        totals.refused.sort();
        assert_eq!(totals.refused, refused);
        assert!(
            totals.eligible >= closures && totals.units >= units && totals.units >= totals.eligible,
            "{totals:?}"
        );
    }
}

/// A by-value argument whose operand is a `move` of a whole place erases to
/// `Arg::Moved`; other by-value arguments stay `Arg::Value`.
#[test]
fn whole_place_moves_keep_their_move_in_call_arguments() {
    use proverb_erase::chapter13::{Specialization, erase_with};
    let mut moved = 0;
    let mut values = 0;
    for (mut st, _name, program) in programs() {
        let checked = Checked13::new(&mut st, &program).unwrap();
        let Ok(ir) = erase_with(
            &checked,
            checked.target(),
            Specialization::AlwaysSpecialize,
            1,
        ) else {
            continue;
        };
        for f in &ir.functions {
            for s in &f.statements {
                let args = match s {
                    proverb_erase::Stmt::Assign(_, proverb_erase::Value::Call(_, args))
                    | proverb_erase::Stmt::Assign(_, proverb_erase::Value::CallPtr(_, args)) => {
                        args
                    }
                    _ => continue,
                };
                for a in args {
                    match a {
                        proverb_erase::Arg::Moved(_) => moved += 1,
                        proverb_erase::Arg::Value(_) => values += 1,
                        _ => {}
                    }
                }
            }
        }
    }
    assert!(moved > 0, "no call argument erased as a whole-place move");
    assert!(values > 0, "no call argument erased as a plain value");
}

/// The accepted programs that erasure cannot lower yet are kept apart, so that
/// a new gap elsewhere is seen. One that erases belongs with the others: the
/// model says which are apart (`InstanceLitmus`, `lowered`).
#[test]
fn programs_that_are_only_checked_do_not_erase() {
    use proverb_erase::chapter13::{Specialization, erase_with};
    let mut count = 0;
    for (mut st, name, program) in programs_of(".check.json") {
        let checked = Checked13::new(&mut st, &program).unwrap_or_else(|e| panic!("{name}: {e}"));
        let erases = [
            Specialization::AlwaysSpecialize,
            Specialization::AlwaysShare,
            Specialization::Threshold(3),
        ]
        .into_iter()
        .all(|policy| erase_with(&checked, proverb_target::Target::LITTLE_64, policy, 1).is_ok());
        assert!(!erases, "{name} erases now");
        count += 1;
    }
    assert!(count > 0);
}

#[test]
fn erasure_does_not_depend_on_the_thread_count() {
    for (mut st, name, program) in programs() {
        let checked = Checked13::new(&mut st, &program).unwrap();
        let one = erase(&checked, checked.target(), 1).map(|p| serde_json::to_string(&p).unwrap());
        for _ in 0..3 {
            let many =
                erase(&checked, checked.target(), 8).map(|p| serde_json::to_string(&p).unwrap());
            assert_eq!(one, many, "{name}");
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
    let target = Target::new(PointerWidth::W32, Endian::Little);
    let mut failures = vec![];
    let mut erased = 0;
    let mut records = 0;
    for (mut st, name, program) in programs() {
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
                // `not-built.tsv`
                Err(e) if e.refusal().is_some() => {}
                Err(e) => failures.push(format!("{name}: {e}")),
            }
        }
    }
    assert!(erased >= 50, "only {erased} erased");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    eprintln!("{erased} erased, {records} type records");
}

#[test]
fn live_edits_recheck_and_relower_only_the_changed_leaf() {
    use proverb_codegen::VerifiedProgram;
    use proverb_erase::chapter13::{LiveSession, Specialization::*, erase_with};
    use proverb_target::{PointerWidth, Target};
    use std::sync::Arc;
    let mut st = c::new_store();
    let mut fixture: Fixture = read(
        &mut st,
        &corpus().join("generic-runs-a-generic-enum-with-no-payload-gives-the-default.accept.json"),
    );
    let p = &mut fixture.program;
    p.pointer_width = Some(64);
    let sig = p.fns.iter().find(|(n, _)| n == "main").unwrap().1.clone();
    let main = p.bodies.names().position(|n| n == "main").unwrap();
    p.fns.push(("alternate".into(), sig.clone()));
    p.bodies
        .push(("alternate".into(), p.bodies.read(main).clone()));
    p.fns.push(("leaf".into(), sig));
    p.bodies.push(("leaf".into(), p.bodies.read(main).clone()));
    p.bodies.replace(
        main,
        &serde_json::from_value(serde_json::json!({
            "var": {"x":"r","ty":{"int":{"width":64,"signed":true,"size":false}},"rest":{
                "assign":{"p":{"loc":{"x":"r"}},"r":{"call":{
                    "f":{"callee":{"fn":{"g":"leaf"}},"types":[],"indices":[]},
                    "args":[],"binds":[],"apart":[],"largs":[]
                }},"rest":{"ret":{"o":{"copy":{"p":{"loc":{"x":"r"}}}},"gives":[]}}}
            }}
        }))
        .unwrap(),
    );
    let mut p = fixture.program.complete_after(&mut st, c::prelude());
    let leaf = p.bodies.names().position(|name| name == "leaf").unwrap();
    let mut session = LiveSession::default();
    let target = Target::LITTLE_64;
    let cold = session
        .update(&mut st, &p, target, AlwaysSpecialize, 2)
        .unwrap();
    assert_eq!(cold.retained_instances, 0);
    let total = cold.lowered_instances;
    assert_eq!(cold.linked_instances, total);
    let first = VerifiedProgram::for_revision(&cold, None, 2).unwrap();
    let opts = proverb_codegen::Options::default();
    let root = |ir: &proverb_erase::Program, name: &str| {
        ir.functions.iter().position(|f| f.name == name).unwrap()
    };
    let roots = [root(cold.ir(), "main")];
    assert!(
        !proverb_codegen::Prepared::for_roots(first.interface(), &opts, &roots)
            .unwrap()
            .reused_selection()
    );
    let catalog = |v: &VerifiedProgram| {
        let input = proverb_codegen::Prepared::for_roots(v.interface(), &opts, &roots).unwrap();
        proverb_codegen::UnitCatalog::select(v, &input, |_, _| Some(())).unwrap()
    };
    let old_catalog = catalog(&first);
    assert!(!old_catalog.reused_directory());
    let symbol = |name| {
        blake3::Hash::from(cold.ir().function_symbol(root(cold.ir(), name)))
            .to_hex()
            .to_string()
    };
    let leaf_symbol = symbol("leaf");
    assert!(old_catalog.contains(&leaf_symbol));
    assert!(old_catalog.request(&symbol("alternate")).is_none());
    let pinned = cold.ir().clone();
    let warm = session
        .update(&mut st, &p, target, AlwaysSpecialize, 1)
        .unwrap();
    assert!(Arc::ptr_eq(warm.ir(), &pinned));
    assert_eq!(warm.linked_instances, 0);
    let judgments = p.bodies.len() + p.erased_fns.len();
    assert_eq!(warm.retained_checks, judgments);
    assert_eq!(
        (warm.retained_instances, warm.lowered_instances),
        (total, 0)
    );
    let second = VerifiedProgram::for_revision(&warm, Some(&first), 2).unwrap();
    assert!(std::ptr::eq(
        first.interface().program(),
        second.interface().program()
    ));

    // Core keys bodies by name. Moving them without changing their
    // contents skips erasure altogether, so the retained directory still
    // points to the old slots when the next edit arrives.
    let main = p.bodies.names().position(|n| n == "main").unwrap();
    p.bodies.swap(main, leaf);
    let leaf = main;
    let moved = session
        .update(&mut st, &p, target, AlwaysSpecialize, 2)
        .unwrap();
    assert_eq!(moved.lowered_instances, 0);
    assert!(Arc::ptr_eq(moved.ir(), &pinned));

    // Change a constant while preserving both the call graph and the ABI.
    let mut edited = c::terms::with_store(&mut st, || {
        serde_json::to_value(&*p.bodies.read(leaf)).unwrap()
    });
    let literal = &mut edited["var"]["rest"]["assign"]["rest"]["var"]["rest"]["assign"]["r"]["call"]
        ["args"][1]["val"]["o"]["const"]["c"]["int"]["value"];
    assert_eq!(*literal, "1");
    *literal = "2".into();
    let edited = c::terms::with_store(&mut st, || serde_json::from_value(edited).unwrap());
    p.bodies.replace(leaf, &edited);
    let updated = session
        .update(&mut st, &p, target, AlwaysSpecialize, 3)
        .unwrap();
    assert_eq!(
        (updated.retained_instances, updated.lowered_instances),
        (total - 1, 1)
    );
    assert_eq!(updated.retained_checks, judgments - 1);
    assert_ne!(updated.ir(), &pinned);
    assert_eq!(updated.linked_instances, 1);
    let base = Arc::downgrade(&pinned);
    let changed = &updated.patch_since(&base).unwrap().functions;
    assert_eq!(changed.len(), 1);
    assert_eq!(updated.ir().functions[changed[0]].name, "leaf");
    let identical_copy = Arc::new((*pinned).clone());
    assert!(
        updated
            .patch_since(&Arc::downgrade(&identical_copy))
            .is_none()
    );
    updated
        .ir()
        .matches(&erase_with(updated.checked(), target, AlwaysSpecialize, 1).unwrap())
        .unwrap();
    let current = VerifiedProgram::for_revision(&updated, Some(&first), 2).unwrap();
    assert_ne!(current.interface().program(), first.interface().program());
    assert!(
        proverb_codegen::Prepared::for_roots(current.interface(), &opts, &roots)
            .unwrap()
            .reused_selection()
    );
    let patched_catalog = catalog(&current);
    assert!(patched_catalog.reused_directory());
    assert_eq!(patched_catalog.qualification_counts().1, 1);
    // Both catalogs can resolve their first request after the patch.
    let digest = |image: &proverb_codegen::UnitCatalog| {
        image
            .request(&leaf_symbol)
            .unwrap()
            .plan()
            .unwrap()
            .fingerprint()
    };
    let before = digest(&old_catalog);
    assert_ne!(before, digest(&patched_catalog));
    assert_eq!(digest(&old_catalog), before);
    drop((old_catalog, patched_catalog));
    // The case fact is checked but erased, so what calls the function stays.
    let specialized = updated.ir().clone();
    let generic = p.bodies.names().position(|n| n == "get_or").unwrap();
    let rename_fact = |body: &mut c::Stmt, name: &str| {
        let c::Stmt::Case { h, .. } = body else {
            panic!("expected the generic case")
        };
        *h = name.into();
    };
    p.bodies
        .edit(generic, |body| rename_fact(body, "fresh_fact"));
    let proof = session
        .update(&mut st, &p, target, AlwaysSpecialize, 1)
        .unwrap();
    assert_eq!(proof.retained_checks, judgments - 1);
    assert_eq!(proof.lowered_instances, 1);
    assert_eq!(proof.linked_instances, 0);
    assert!(proof.patch_since(&base).is_none());
    let patch = proof.patch_since(&Arc::downgrade(&specialized)).unwrap();
    assert!(patch.functions.is_empty());
    assert!(patch.statics.is_empty());
    assert!(Arc::ptr_eq(proof.ir(), &specialized));
    let last = proof.ir().clone();

    let mut bad = p.clone();
    bad.bodies.replace(
        leaf,
        &c::Stmt::Ret {
            o: c::Operand::Const {
                c: c::Const::Bool { value: false },
            },
            gives: vec![],
        },
    );
    assert!(
        session
            .update(&mut st, &bad, target, AlwaysSpecialize, 2)
            .is_err()
    );
    let restored = session
        .update(&mut st, &p, target, AlwaysSpecialize, 2)
        .unwrap();
    assert!(Arc::ptr_eq(&last, restored.ir()));
    let narrow = Target {
        pointer_width: PointerWidth::W32,
        ..target
    };
    let mut packed = target;
    packed.scalar_align.u128 = 8;
    for (other, why) in [(narrow, "pointer width"), (packed, "alignment of scalars")] {
        let error = session
            .update(&mut st, &p, other, AlwaysSpecialize, 1)
            .err()
            .unwrap();
        assert!(error.to_string().contains(why), "{error}");
    }
    let recovered = session
        .update(&mut st, &p, target, AlwaysSpecialize, 2)
        .unwrap();
    assert_eq!(recovered.retained_instances, 0);
    assert_eq!(recovered.ir(), &last);

    let shared = session.update(&mut st, &p, target, AlwaysShare, 2).unwrap();
    assert_eq!(shared.retained_instances, 0);
    shared
        .ir()
        .matches(&erase_with(shared.checked(), target, AlwaysShare, 1).unwrap())
        .unwrap();
    let original_shared = shared.ir().clone();
    p.bodies
        .edit(generic, |body| rename_fact(body, "another_fact"));
    let renamed = session.update(&mut st, &p, target, AlwaysShare, 2).unwrap();
    assert_eq!(renamed.lowered_instances, 1);
    assert_eq!(renamed.linked_instances, 0);
    assert!(Arc::ptr_eq(renamed.ir(), &original_shared));
    renamed
        .ir()
        .matches(&erase_with(renamed.checked(), target, AlwaysShare, 1).unwrap())
        .unwrap();

    let before = VerifiedProgram::for_revision(&renamed, None, 2).unwrap();
    let roots = [root(renamed.ir(), "main")];
    let old = proverb_codegen::Prepared::for_roots(before.interface(), &opts, &roots).unwrap();
    let leaf_id = root(renamed.ir(), "leaf");
    let alternate_id = root(renamed.ir(), "alternate");

    // Same number and types of imports, different target. Even the
    // local call operand is unchanged. Its old global number is wrong.
    let main = p.bodies.names().position(|n| n == "main").unwrap();
    let mut call = serde_json::to_value(&*p.bodies.read(main)).unwrap();
    let g = &mut call["var"]["rest"]["assign"]["r"]["call"]["f"]["callee"]["fn"]["g"];
    assert_eq!(*g, "leaf");
    *g = "alternate".into();
    p.bodies
        .replace(main, &serde_json::from_value(call).unwrap());
    let redirected = session.update(&mut st, &p, target, AlwaysShare, 2).unwrap();
    assert_eq!(redirected.lowered_instances, 1);
    assert_eq!(redirected.linked_instances, 1);
    assert_ne!(redirected.ir(), &original_shared);
    redirected
        .ir()
        .matches(&erase_with(redirected.checked(), target, AlwaysShare, 1).unwrap())
        .unwrap();

    let after = VerifiedProgram::for_revision(&redirected, Some(&before), 2).unwrap();
    let new = proverb_codegen::Prepared::for_roots(after.interface(), &opts, &roots).unwrap();
    assert!(!new.reused_selection());
    assert!(new.emits(alternate_id) && !new.emits(leaf_id));
    assert!(old.emits(leaf_id) && !old.emits(alternate_id));

    let redirected_ir = redirected.ir().clone();
    // After retargeting, only alternate's ABI is a dependency of main.
    // The unchanged generic and its adapter survive both edits and reverts.
    for (name, work) in [("leaf", 1), ("alternate", 2)] {
        for c_abi in [true, false] {
            p.fns.iter_mut().find(|(n, _)| n == name).unwrap().1.c_abi = c_abi;
            let abi = session.update(&mut st, &p, target, AlwaysShare, 3).unwrap();
            assert_eq!(abi.lowered_instances, work, "{name} c_abi={c_abi}");
            assert!(abi.retained_instances >= 2);
            assert_eq!(abi.linked_instances, work);
            abi.ir()
                .matches(&erase_with(abi.checked(), target, AlwaysShare, 1).unwrap())
                .unwrap();
        }
    }
    let restored = session.update(&mut st, &p, target, AlwaysShare, 2).unwrap();
    assert_eq!(restored.ir(), &redirected_ir);
    let redirected_base = Arc::downgrade(restored.ir());
    // Replacing the root call by a generic import changes the order a clean
    // build discovers instances in. The numbers stay.
    let alternate = p.bodies.names().position(|n| n == "alternate").unwrap();
    p.bodies.replace(main, &p.bodies.read(alternate).clone());
    let generic_call = session.update(&mut st, &p, target, AlwaysShare, 2).unwrap();
    assert_eq!(generic_call.lowered_instances, 1);
    assert!(generic_call.patch_since(&redirected_base).is_some());
    assert_eq!(generic_call.linked_instances, 1);
    generic_call
        .ir()
        .matches(&erase_with(generic_call.checked(), target, AlwaysShare, 1).unwrap())
        .unwrap();

    // An unchanged signature list and body count need not mean that
    // the same functions are defined. Swap which function is bodyless.
    for absent in ["leaf", "alternate", "leaf"] {
        let mut partial = p.clone();
        partial.bodies.retain(|row| row.name() != absent);
        let live = session
            .update(&mut st, &partial, target, AlwaysShare, 3)
            .unwrap();
        live.ir()
            .matches(&erase_with(live.checked(), target, AlwaysShare, 1).unwrap())
            .unwrap();
        assert!(live.ir().functions[root(live.ir(), absent)].body.is_none());
    }

    // A changed declaration order can change the linked function numbers.
    // Do not carry those numbers or a prior interface into the new revision.
    // The two instances kept are the glue that drops nothing and what computes
    // the layouts of enums, which stand for no declaration and read none.
    let mut reordered = p.clone();
    reordered.fns.make_mut().reverse();
    let reordered = session
        .update(&mut st, &reordered, target, AlwaysShare, 2)
        .unwrap();
    assert_eq!(reordered.retained_checks, 0);
    assert_eq!(reordered.retained_instances, 2);
    assert!(!Arc::ptr_eq(reordered.ir(), &original_shared));
    reordered
        .ir()
        .matches(&erase_with(reordered.checked(), target, AlwaysShare, 1).unwrap())
        .unwrap();
}

struct NoFacts;
impl c::check::Search for NoFacts {
    fn solve(
        &self,
        _: c::check::SearchContext<'_, '_>,
        _: &mut Store,
        _: &[(String, c::LogicalTy)],
        _: &c::LogicalTy,
    ) -> Option<c::Tm> {
        panic!("unexpected proof search")
    }
}

/// Lowering ends a path at a call of the `abort` intrinsic. The caller still
/// depends on that signature: the callee can become an ordinary function.
#[test]
fn live_callers_of_abort_depend_on_its_signature() {
    use proverb_erase::chapter13::{LiveSession, Specialization::*, erase_with};
    let mut st = c::new_store();
    let mut fixture: Fixture = read(
        &mut st,
        &corpus().join("kernel-proofs-an-abort-that-borrows-abort.accept.json"),
    );
    fixture.program.pointer_width = Some(64);
    let mut p = fixture.program.after(c::prelude());
    let target = proverb_target::Target::LITTLE_64;
    let abort = p.fns.iter().position(|(n, _)| n == "abort").unwrap();
    let mut session = LiveSession::default();
    for intrinsic in [Some(c::Intrinsic::Abort), None, Some(c::Intrinsic::Abort)] {
        p.fns.make_mut()[abort].1.intrinsic = intrinsic;
        let live = session
            .update(&mut st, &p, target, AlwaysSpecialize, 1)
            .unwrap();
        live.ir()
            .matches(&erase_with(live.checked(), target, AlwaysSpecialize, 1).unwrap())
            .unwrap_or_else(|e| panic!("{intrinsic:?}: {e}"));
    }
}

/// Functions that are added, removed, renamed or moved, against a clean
/// check and erasure of the same list. A result is kept only where the
/// function and all that it calls stand where they stood.
#[test]
fn live_function_lists_match_clean_erasure() {
    use proverb_codegen::VerifiedProgram;
    use proverb_erase::chapter13::{LiveSession, Specialization::*, erase_with};
    use proverb_target::Target;
    let mut st = c::new_store();
    let mut fixture: Fixture = read(
        &mut st,
        &corpus().join("generic-runs-a-generic-enum-with-no-payload-gives-the-default.accept.json"),
    );
    let p = &mut fixture.program;
    p.pointer_width = Some(64);
    let sig = p.fns.iter().find(|(n, _)| n == "main").unwrap().1.clone();
    let body = p.bodies.find("main").unwrap().read().clone();
    p.fns.retain(|(n, _)| n != "main");
    p.bodies.retain(|row| row.name() != "main");
    let base = fixture.program.complete_after(&mut st, c::prelude());
    let call = |callee: &str| -> c::Stmt {
        serde_json::from_value(serde_json::json!({
            "var": {"x":"r","ty":{"int":{"width":64,"signed":true,"size":false}},"rest":{
                "assign":{"p":{"loc":{"x":"r"}},"r":{"call":{
                    "f":{"callee":{"fn":{"g":callee}},"types":[],"indices":[]},
                    "args":[],"binds":[],"apart":[],"largs":[]
                }},"rest":{"ret":{"o":{"copy":{"p":{"loc":{"x":"r"}}}},"gives":[]}}}
            }}
        }))
        .unwrap()
    };
    let target = Target::LITTLE_64;
    let mut session = LiveSession::default();
    // Each function with the one it calls.
    type List = &'static [(&'static str, &'static str)];
    // How many functions are checked again, for a revision that has a
    // successful one before it.
    let lists: [(List, Option<usize>); 11] = [
        (&[("main", "leaf"), ("other", ""), ("leaf", "")], None),
        (
            &[
                ("main", "leaf"),
                ("other", ""),
                ("leaf", ""),
                ("new", "leaf"),
            ],
            Some(1),
        ),
        (&[("main", "leaf"), ("other", ""), ("leaf", "")], Some(0)),
        // `leaf` takes the place of `other`, so its caller reads it anew
        (&[("main", "leaf"), ("leaf", "")], Some(2)),
        (
            &[("main", "leaf"), ("leaf", ""), ("other", "main")],
            Some(1),
        ),
        // two functions change places, and `main` called one of them
        (
            &[("main", "leaf"), ("other", "main"), ("leaf", "")],
            Some(3),
        ),
        // the callee is gone, under another name
        (&[("main", "leaf"), ("other", "main"), ("leaves", "")], None),
        (
            &[("main", "leaves"), ("other", "main"), ("leaves", "")],
            Some(2),
        ),
        (
            &[("other", ""), ("main", "leaves"), ("leaves", "")],
            Some(2),
        ),
        (&[("other", "")], Some(0)),
        (
            &[("a", "b"), ("b", "c"), ("c", ""), ("other", "a")],
            Some(4),
        ),
    ];
    // The native code each function is made from, by way of the plans kept
    // from the revision before.
    let digests = |v: &VerifiedProgram, list: List| {
        let ir = v.interface().program();
        let root = |name: &str| ir.functions.iter().position(|f| f.name == name).unwrap();
        let roots: Vec<_> = list.iter().map(|(name, _)| root(name)).collect();
        let options = proverb_codegen::Options::default();
        let input = proverb_codegen::Prepared::for_roots(v.interface(), &options, &roots).unwrap();
        let catalog = proverb_codegen::UnitCatalog::select(v, &input, |_, _| Some(())).unwrap();
        let digest = |i: &usize| {
            let symbol = blake3::Hash::from(ir.function_symbol(*i)).to_hex();
            let unit = catalog.request(&symbol).unwrap();
            unit.plan().unwrap().fingerprint()
        };
        roots.iter().map(digest).collect::<Vec<_>>()
    };
    let mut verified: Option<VerifiedProgram> = None;
    for (step, (list, expected)) in lists.into_iter().enumerate() {
        let mut p = base.clone();
        for (name, callee) in list {
            p.fns.push(((*name).into(), sig.clone()));
            let body = match *callee {
                "" => body.clone(),
                callee => call(callee),
            };
            p.bodies.push(((*name).into(), body));
        }
        let fresh = c::check::check_program(&mut st, &p);
        assert_eq!(fresh.is_ok(), step != 6, "{step}: {fresh:?}");
        let clean = fresh.is_ok().then(|| {
            let checked = Checked13::new(&mut st, &p).unwrap();
            erase_with(&checked, target, AlwaysSpecialize, 1).unwrap()
        });
        let live = session.update(&mut st, &p, target, AlwaysSpecialize, 2);
        let Some(clean) = clean else {
            // Erasure prefixes the message with the function's name.
            let (live, fresh) = (live.err().unwrap(), fresh.unwrap_err());
            assert_eq!(live.to_string(), format!("main: {fresh}"));
            continue;
        };
        let live = live.unwrap();
        live.ir()
            .matches(&clean)
            .unwrap_or_else(|e| panic!("{step}: {e}"));
        let next = VerifiedProgram::for_revision(&live, verified.as_ref(), 1).unwrap();
        let reference = VerifiedProgram::new(clean, 1).unwrap();
        assert_eq!(digests(&next, list), digests(&reference, list), "{step}");
        verified = Some(next);
        if let Some(expected) = expected {
            let all = p.bodies.len() + p.erased_fns.len();
            assert_eq!(all - live.retained_checks, expected, "{step}");
            assert_eq!(live.lowered_instances, expected, "{step}");
            // One slot more for each function that is gone.
            let gone = live.linked_instances - expected;
            assert!(gone <= 3, "{step}: {gone}");
        }
    }
}

#[test]
fn live_threshold_crossings_match_clean_erasure() {
    use proverb_erase::chapter13::{
        LiveSession, Specialization::Threshold, erase_with, statement_count,
    };
    use proverb_target::Target;

    let mut st = c::new_store();
    let fixture: Fixture = read(
        &mut st,
        &corpus().join("generic-runs-a-generic-enum-with-no-payload-gives-the-default.accept.json"),
    );
    let mut p = fixture.whole(&mut st, c::prelude());
    let generic = p.bodies.names().position(|name| name == "get_or").unwrap();
    let short = p.bodies.read(generic).clone();
    let policy = Threshold(statement_count(&short));
    let long = c::Stmt::Var {
        x: "scratch".into(),
        ty: c::Ty::Bool,
        rest: Box::new(short.clone()),
    };
    let target = Target::LITTLE_64;
    let mut session = LiveSession::default();
    for (body, shared) in [(&short, false), (&long, true), (&short, false)] {
        p.bodies.replace(generic, &body.clone());
        let live = session.update(&mut st, &p, target, policy, 3).unwrap();
        let clean = erase_with(live.checked(), target, policy, 1).unwrap();
        assert_eq!(
            clean.functions.iter().any(|f| f.name == "get_or<shared>"),
            shared
        );
        live.ir().matches(&clean).unwrap();
    }
}

#[test]
fn proof_edits_preserve_ir_but_row_and_abi_changes_relink() {
    use proverb_erase::chapter13::{LiveSession, Specialization::AlwaysSpecialize, erase_with};
    use proverb_target::Target;
    use std::sync::Arc;

    let mut st = c::new_store();
    let text = include_str!(
        "../../../../litmus-chapter13/holes-a-current-value-is-the-local-s-content.accept.json"
    );
    let source: Fixture = c::terms::with_store(&mut st, || serde_json::from_str(text).unwrap());
    let mut session = LiveSession::with_search(NoFacts, None);
    let mut previous = None;
    let target = Target::LITTLE_64;
    for (prop, c_abi) in [
        (Some("True"), false),
        (Some("True"), true), // Invalid edit must not replace the previous image.
        (Some("False"), false),
        (None, false),
        (None, true),
    ] {
        let mut input = source.program.clone().after(c::prelude());
        let (_, sig) = input.fns.iter_mut().find(|(n, _)| n == "main").unwrap();
        sig.c_abi = c_abi;
        if let Some(prop) = prop {
            sig.needs.push(c::NeedsParam {
                name: "h".into(),
                ty: c::LogicalTy::Ty {
                    r#type: c::tree::id(&mut st, &c::tree::c(prop, &[])),
                },
            });
        }
        let mut clean = input.clone();
        let fresh = Checked13::filling_after(&mut st, &mut clean, &NoFacts, None);
        if c_abi && prop.is_some() {
            assert_eq!(fresh.err().unwrap().rule, c::check::Rule::CheckForeign);
            let before = input.clone();
            assert!(
                session
                    .update_and_fill(&mut st, &mut input, target, AlwaysSpecialize, 2)
                    .is_err()
            );
            assert_eq!(input, before);
            continue;
        }
        let fresh = fresh.unwrap();
        let reference = erase_with(&fresh, target, AlwaysSpecialize, 1).unwrap();
        let live = session
            .update_and_fill(&mut st, &mut input, target, AlwaysSpecialize, 2)
            .unwrap();
        assert_eq!(live.retained_checks, 0);
        assert_eq!(live.checked().program(), &clean);
        live.ir().matches(&reference).unwrap();
        let current = Arc::downgrade(live.ir());
        if let Some(ir) = &previous {
            assert_eq!(current.ptr_eq(ir), prop.is_some());
            assert_eq!(live.lowered_instances == 0, prop.is_some());
            assert_eq!(live.linked_instances == 0, prop.is_some());
            // The changed function is written over the old one.
            let patch = live.patch_since(ir).unwrap();
            assert_eq!(patch.functions.len(), usize::from(prop.is_none()));
        }
        previous = Some(current);
    }
}

#[test]
fn changed_equations_require_fresh_proofs_but_can_keep_the_same_ir() {
    use c::tree::{c as constant, lower_closed};
    use proverb_core::proof_kernel::Definition;
    use proverb_erase::chapter13::{LiveSession, Specialization::AlwaysSpecialize, erase_with};
    use proverb_target::Target;
    use std::sync::Arc;

    let mut st = c::new_store();
    let text = include_str!(
        "../../../../litmus-chapter13/holes-a-current-value-is-the-local-s-content.accept.json"
    )
    .replace("Bool.true", "expected");
    let source: Fixture = c::terms::with_store(&mut st, || serde_json::from_str(&text).unwrap());
    let term = |name| lower_closed(&constant(name, &[])).unwrap();
    let mut p = source.program;
    for name in ["alias", "expected"] {
        p.definitions.push(Definition {
            level_params: 0,
            name: name.into(),
            r#type: term("Bool"),
            value: term("Bool.true"),
            opaque_body: false,
        });
    }
    let mut session = LiveSession::with_search(NoFacts, None);
    let mut previous = None;
    let target = Target::LITTLE_64;
    // The false equation is well typed, but breaks the local equality
    // proof. Recover the preceding successful revision without losing it.
    for (value, retained) in [
        ("Bool.true", 0),
        ("alias", 0),
        ("Bool.false", 0),
        ("alias", 1),
        ("Bool.true", 0),
    ] {
        p.definitions[1].value = term(value);
        let mut input = p.clone().after(c::prelude());
        let mut clean = input.clone();
        let fresh = Checked13::filling_after(&mut st, &mut clean, &NoFacts, None);
        if value == "Bool.false" {
            assert!(fresh.is_err());
            let before = input.clone();
            assert!(
                session
                    .update_and_fill(&mut st, &mut input, target, AlwaysSpecialize, 2)
                    .is_err()
            );
            assert_eq!(input, before);
            continue;
        }
        let reference = erase_with(&fresh.unwrap(), target, AlwaysSpecialize, 1).unwrap();
        let live = session
            .update_and_fill(&mut st, &mut input, target, AlwaysSpecialize, 2)
            .unwrap();
        assert_eq!(live.retained_checks, retained);
        assert_eq!(live.checked().program(), &clean);
        live.ir().matches(&reference).unwrap();
        if let Some(ir) = &previous {
            assert!(Arc::ptr_eq(ir, live.ir()));
            assert_eq!((live.lowered_instances, live.linked_instances), (0, 0));
        }
        previous = Some(live.ir().clone());
    }
}

/// Both declarations use hole 0 with different answers. Move their slots,
/// then remove the obligation from one of them and compare to clean checks.
#[test]
fn live_fills_are_local_to_a_declaration_and_its_unfilled_body() {
    use proverb_erase::chapter13::{LiveSession, Specialization::AlwaysSpecialize};
    use proverb_target::Target;
    use std::sync::Arc;

    let mut st = c::new_store();
    let text = include_str!(
        "../../../../litmus-chapter13/holes-a-current-value-is-the-local-s-content.accept.json"
    );
    let mut source: Fixture = c::terms::with_store(&mut st, || serde_json::from_str(text).unwrap());
    let other: Fixture = c::terms::with_store(&mut st, || {
        serde_json::from_str(
            &text
                .replace("Bool.true", "Bool.false")
                .replace(r#""value":true"#, r#""value":false"#),
        )
        .unwrap()
    });
    let p = &mut source.program;
    let sig = p.fns.iter().find(|(n, _)| n == "main").unwrap().1.clone();
    p.fns.push(("other".into(), sig));
    p.bodies
        .push(("other".into(), other.program.bodies.read(0).clone()));
    let mut base = c::prelude().clone();
    base.freeze();
    let library = c::kernel::LibraryKernel::admit(&mut st, &base).unwrap();
    let mut st = Store::over_sealed(Arc::new(st));
    let mut session = LiveSession::with_search(NoFacts, Some(&library));
    let mut previous = None;
    let mut revision = p.clone().after(&base);
    let offset = base.bodies.len();
    for (i, expected_reuse) in [0, 2, 1, 2].into_iter().enumerate() {
        let mut control = revision.clone();
        let fresh =
            Checked13::filling_after(&mut st, &mut control, &NoFacts, Some(&library)).unwrap();
        let target = Target::LITTLE_64;
        let reference =
            proverb_erase::chapter13::erase_with(&fresh, target, AlwaysSpecialize, 1).unwrap();
        let mut input = revision.clone();
        let live = session
            .update_and_fill(&mut st, &mut input, target, AlwaysSpecialize, 2)
            .unwrap();
        assert_eq!(live.retained_checks, expected_reuse);
        assert_eq!(live.checked().program(), &control);
        live.ir().matches(&reference).unwrap();
        if expected_reuse == 2 {
            assert!(Arc::ptr_eq(previous.as_ref().unwrap(), live.ir()));
        }
        previous = Some(live.ir().clone());
        match i {
            0 => revision.bodies.make_mut().swap(offset, offset + 1),
            1 => {
                // Replace the hole with its checked term in the input.
                revision.bodies.set(offset, control.bodies.shared(offset));
                let mut bad = revision.clone();
                bad.bodies.replace(
                    offset + 1,
                    &c::Stmt::Ret {
                        o: c::Operand::Const { c: c::Const::Unit },
                        gives: vec![],
                    },
                );
                let original = bad.clone();
                assert!(
                    session
                        .update_and_fill(&mut st, &mut bad, target, AlwaysSpecialize, 2)
                        .is_err()
                );
                assert_eq!(bad, original);
            }
            _ => {}
        }
    }

    // A diagnostic policy can stop a request between admission and
    // lowering. The following no-op is relative to the abandoned program,
    // so its IR cannot come from the revision before that edit.
    revision
        .bodies
        .replace(offset + 1, &other.program.bodies.read(0).clone());
    let mut dropped = revision.clone();
    let admission = session.check_and_fill(&mut st, &mut dropped, 2).unwrap();
    assert_eq!(admission.retained_checks, 1);
    drop(admission);
    let target = Target::LITTLE_64;
    let live = session
        .update_and_fill(&mut st, &mut revision, target, AlwaysSpecialize, 1)
        .unwrap();
    assert_eq!(live.retained_checks, 2);
    assert_eq!(live.retained_instances, 0);
    assert_ne!(live.ir(), previous.as_ref().unwrap());
    live.ir()
        .matches(
            &proverb_erase::chapter13::erase_with(live.checked(), target, AlwaysSpecialize, 1)
                .unwrap(),
        )
        .unwrap();
}

#[test]
fn an_instance_keeps_its_number_when_its_first_caller_changes() {
    use proverb_erase::chapter13::{LiveSession, Specialization::*, erase_with};
    use proverb_target::Target;
    use std::sync::Arc;

    let mut st = c::new_store();
    let fixture: Fixture = read(
        &mut st,
        &corpus().join("generic-runs-a-generic-enum-with-no-payload-gives-the-default.accept.json"),
    );
    let base = fixture.whole(&mut st, c::prelude());
    let sig = base
        .fns
        .iter()
        .find(|(n, _)| n == "main")
        .unwrap()
        .1
        .clone();
    let main = base.bodies.names().position(|n| n == "main").unwrap();
    let call = base.bodies.read(main).clone();
    let constant = c::Stmt::Ret {
        o: c::Operand::Const {
            c: c::Const::Int {
                size: false,
                value: "1".parse().unwrap(),
                width: 64,
                signed: true,
            },
        },
        gives: vec![],
    };
    let target = Target::LITTLE_64;
    for policy in [AlwaysSpecialize, AlwaysShare, Threshold(3)] {
        let mut session = LiveSession::default();
        let mut p = base.clone();
        let later = p.bodies.len();
        p.fns.push(("later".into(), sig.clone()));
        p.bodies.push(("later".into(), constant.clone()));
        let cold = session.update(&mut st, &p, target, policy, 1).unwrap();
        let pinned = cold.ir().clone();
        let mut previous = pinned.clone();
        for (pos, body) in [
            (later, &call),
            (later, &constant),
            (later, &call),
            // The other caller still needs the same instance. A clean build
            // meets it later now, but here it keeps its number.
            (main, &constant),
            (main, &call),
            (later, &constant),
        ] {
            p.bodies.replace(pos, &body.clone());
            let rev = session.update(&mut st, &p, target, policy, 3).unwrap();
            assert_eq!(rev.lowered_instances, 1);
            assert!(rev.patch_since(&Arc::downgrade(&previous)).is_some());
            assert_eq!(rev.linked_instances, 1);
            rev.ir()
                .matches(&erase_with(rev.checked(), target, policy, 1).unwrap())
                .unwrap();
            previous = rev.ir().clone();
        }
        assert_eq!(pinned, previous);
    }
}

#[test]
fn static_redirects_relocate_even_when_local_operands_match() {
    use proverb_erase::chapter13::{LiveSession, Specialization::AlwaysSpecialize, erase_with};
    use proverb_target::Target;
    use std::sync::Arc;

    let mut st = c::new_store();
    let fixture: Fixture = read(
        &mut st,
        &corpus().join("statics-a-string-literal-s-static-held-shared.accept.json"),
    );
    let mut p = fixture.whole(&mut st, c::prelude());
    let mut other = p
        .statics
        .iter()
        .find(|d| d.name == "%str0")
        .unwrap()
        .clone();
    other.name = "%str1".into();
    other.init = c::Datum::str("world");
    p.statics.push(other);
    let main = p.bodies.names().position(|n| n == "main").unwrap();
    let target = Target::LITTLE_64;
    let mut session = LiveSession::default();
    let cold = session
        .update(&mut st, &p, target, AlwaysSpecialize, 1)
        .unwrap();
    let pinned = cold.ir().clone();
    let mut previous = pinned.clone();
    for name in ["%str1", "%str0"] {
        p.bodies.edit(main, |body| {
            let c::Stmt::Hold {
                p: c::Place::Stat { x },
                ..
            } = body
            else {
                unreachable!()
            };
            *x = name.into();
        });
        let rev = session
            .update(&mut st, &p, target, AlwaysSpecialize, 2)
            .unwrap();
        let patch = rev.patch_since(&Arc::downgrade(&previous)).unwrap();
        assert_eq!(patch.functions.len(), 1);
        assert!(patch.statics.is_empty());
        assert_ne!(rev.ir(), &previous);
        rev.ir()
            .matches(&erase_with(rev.checked(), target, AlwaysSpecialize, 1).unwrap())
            .unwrap();
        previous = rev.ir().clone();
    }
    assert_eq!(pinned, previous);
}

#[test]
fn live_static_edits_recheck_readers_and_refresh_linked_data() {
    use proverb_erase::chapter13::{LiveSession, Specialization::AlwaysSpecialize, erase_with};
    use proverb_target::Target;
    use std::sync::Arc;

    let mut st = c::new_store();
    let fixture: Fixture = read(
        &mut st,
        &corpus().join("statics-a-static-s-value-is-its-initializer.accept.json"),
    );
    let mut p = fixture.whole(&mut st, c::prelude());
    let limit = p.statics.iter().position(|d| d.name == "LIMIT").unwrap();
    let mut other = p.statics[limit].clone();
    other.name = "OTHER".into();
    let extra = p.statics.len();
    p.statics.push(other);
    let set = |p: &mut Program, index: usize, n: &str| {
        let c::Datum::Const {
            c: c::Const::Int { value, .. },
        } = &mut p.statics.make_mut()[index].init
        else {
            unreachable!()
        };
        *value = n.parse().unwrap();
    };
    let target = Target::LITTLE_64;
    let mut session = LiveSession::default();
    let cold = session
        .update(&mut st, &p, target, AlwaysSpecialize, 3)
        .unwrap();
    let pinned = cold.ir().clone();
    let total = cold.lowered_instances;
    let checks = p.bodies.len() + p.erased_fns.len();
    set(&mut p, extra, "9");
    let unused = session
        .update(&mut st, &p, target, AlwaysSpecialize, 1)
        .unwrap();
    assert_eq!(unused.retained_checks, checks);
    assert_eq!(
        (unused.retained_instances, unused.lowered_instances),
        (total, 0)
    );
    assert_ne!(unused.ir(), &pinned);
    let patch = unused.patch_since(&Arc::downgrade(&pinned)).unwrap();
    assert!(patch.functions.is_empty());
    assert_eq!(patch.statics.len(), 1);
    assert_eq!(unused.ir().statics[patch.statics[0]].name, "OTHER");
    unused
        .ir()
        .matches(&erase_with(unused.checked(), target, AlwaysSpecialize, 1).unwrap())
        .unwrap();
    let accepted = unused.ir().clone();

    // main promises the value 5. A stale judgment here would admit 6.
    set(&mut p, limit, "6");
    let clean = Checked13::new(&mut st, &p).err().expect("invalid proof");
    let rejected = session
        .update(&mut st, &p, target, AlwaysSpecialize, 2)
        .err()
        .expect("invalid proof");
    assert_eq!(rejected, clean);
    set(&mut p, limit, "5");
    let restored = session
        .update(&mut st, &p, target, AlwaysSpecialize, 1)
        .unwrap();
    assert_eq!(restored.retained_checks, checks);
    assert!(Arc::ptr_eq(restored.ir(), &accepted));

    // Reordering identical types invalidates positional reads. LIMIT
    // must still invalidate the promise after moving to OTHER's slot.
    p.statics.make_mut().swap(limit, extra);
    let reordered = session
        .update(&mut st, &p, target, AlwaysSpecialize, 2)
        .unwrap();
    reordered
        .ir()
        .matches(&erase_with(reordered.checked(), target, AlwaysSpecialize, 1).unwrap())
        .unwrap();
    let (limit, extra) = (extra, limit);
    set(&mut p, limit, "6");
    let clean = Checked13::new(&mut st, &p).err().expect("invalid proof");
    assert_eq!(
        session
            .update(&mut st, &p, target, AlwaysSpecialize, 1)
            .err(),
        Some(clean)
    );
    set(&mut p, limit, "5");

    // Remove the postcondition and its proof, keeping the same static read.
    let main = p.fns.iter().position(|(n, _)| n == "main").unwrap();
    p.fns.make_mut()[main].1.gives.clear();
    let main = p.bodies.names().position(|n| n == "main").unwrap();
    p.bodies.edit(main, |body| {
        let c::Stmt::Ret { gives, .. } = body else {
            unreachable!()
        };
        gives.clear();
    });
    let before = session
        .update(&mut st, &p, target, AlwaysSpecialize, 1)
        .unwrap();
    // No other reader owns this revision. Refresh the data without
    // rebuilding the arena, but break weak publication cache references.
    let mut publication = proverb_codegen::DirectPublication::default();
    publication.publish(&before, 1).unwrap();
    let previous = Arc::downgrade(before.ir());
    let storage = before.ir().types.as_ptr();
    drop(before);
    set(&mut p, extra, "10");
    set(&mut p, limit, "7");
    let changed = session
        .update(&mut st, &p, target, AlwaysSpecialize, 3)
        .unwrap();
    assert!(previous.upgrade().is_none());
    assert_eq!(storage, changed.ir().types.as_ptr());
    let (verified, unchanged) = publication.publish(&changed, 2).unwrap();
    assert!(!unchanged);
    assert_eq!(verified.retained_checks, changed.ir().functions.len());
    assert_eq!(
        verified.verified.interface().program(),
        changed.ir().as_ref()
    );
    proverb_codegen::verify(changed.ir(), 1).unwrap();
    assert_eq!(changed.retained_checks, checks - 1);
    assert_eq!(changed.lowered_instances, 0);
    changed
        .ir()
        .matches(&erase_with(changed.checked(), target, AlwaysSpecialize, 1).unwrap())
        .unwrap();
}

#[test]
fn fixed_projections_use_the_same_shared_abi_as_their_bound_type() {
    use proverb_erase::chapter13::{Specialization, erase_with};
    for case in [
        "trait-members-a-call-where-the-implementation-gives-the-type-the-bound-fixes",
        "trait-members-an-associated-type-a-supertrait-s-bound-fixes",
    ] {
        let mut st = c::new_store();
        let fixture: Fixture = read(&mut st, &corpus().join(format!("{case}.accept.json")));
        let program = fixture.whole(&mut st, c::prelude());
        let checked = Checked13::new(&mut st, &program).unwrap();
        let ir = erase_with(
            &checked,
            proverb_target::Target::LITTLE_64,
            Specialization::AlwaysShare,
            1,
        )
        .unwrap();
        proverb_codegen::verify(&ir, 1).unwrap();
        let body = ir
            .functions
            .iter()
            .find(|f| f.name == "fixed<shared>")
            .unwrap();
        let arg = body.params.last().unwrap();
        assert_eq!(
            ir.types[body.locals[arg.local.0].ty.0],
            proverb_erase::Type::Bool
        );
        assert_eq!(ir.types[body.result.0], proverb_erase::Type::Bool);
    }
}

/// A trait value whose payload is Phantom (RFC 0080 D132) is its witnesses
/// alone: hiding takes no runtime value and opening gives none.
#[test]
fn phantom_trait_values_erase_without_a_payload() {
    use proverb_erase::chapter13::{Specialization, erase_with};
    for (case, function, params) in [
        (
            "a-phantom-trait-value-opened-and-its-payload-moved-out",
            "reveal",
            1,
        ),
        ("a-linear-phantom-value-hidden-in-a-trait-value", "hide", 0),
    ] {
        let mut st = c::new_store();
        let file = corpus().join(format!("trait-values-{case}.accept.json"));
        let fixture: Fixture = read(&mut st, &file);
        let program = fixture.whole(&mut st, c::prelude());
        let checked = Checked13::new(&mut st, &program).unwrap();
        for policy in [
            Specialization::AlwaysSpecialize,
            Specialization::AlwaysShare,
        ] {
            let ir = erase_with(&checked, proverb_target::Target::LITTLE_64, policy, 1).unwrap();
            proverb_codegen::verify(&ir, 1).unwrap();
            let f = ir.functions.iter().find(|f| f.name == function).unwrap();
            assert_eq!(f.params.len(), params, "{case}");
            let package = ir
                .structs
                .iter()
                .find(|s| s.name.starts_with("Any<"))
                .unwrap_or_else(|| panic!("{case}: no package"));
            assert!(package.has_erased_fields, "{case}: the payload is a field");
            if function == "reveal" {
                assert!(f.statements.iter().any(|s| matches!(
                    s,
                    proverb_erase::Stmt::Return(proverb_erase::Operand::Unit)
                )));
            }
        }
    }
}

#[test]
fn opened_witnesses_reuse_static_data_when_hidden_again() {
    use proverb_erase::chapter13::{DataRef, Erasure, Specialization};
    for (case, widths) in [
        ("an-opened-type-hidden-again-under-its-own-bound", &[8][..]),
        ("a-trait-value-inside-another-both-opened", &[8, 64][..]),
    ] {
        let mut st = c::new_store();
        let file = corpus().join(format!("trait-values-{case}.accept.json"));
        let fixture: Fixture = read(&mut st, &file);
        let p = fixture.whole(&mut st, c::prelude());
        let checked = Checked13::new(&mut st, &p).unwrap();
        let plan = Erasure::new(
            &checked,
            proverb_target::Target::LITTLE_64,
            Specialization::AlwaysShare,
        )
        .unwrap();
        let main = plan.root("main").unwrap().lower().unwrap();
        let mut records = vec![];
        let mut tables = vec![];
        for import in main.data() {
            match import {
                DataRef::Record(c::Ty::Int { width, .. }) => records.push(*width),
                DataRef::Members(bound, c::Ty::Int { width, .. }, _)
                    if bound.r#trait == "Named" =>
                {
                    tables.push(*width)
                }
                _ => panic!("unexpected witness"),
            }
        }
        records.sort_unstable();
        tables.sort_unstable();
        assert_eq!(records, widths, "{case}");
        assert_eq!(tables, widths, "{case}");
        for r in main.data_requests() {
            r.lower().unwrap();
        }
        assert_eq!(plan.collect(1).unwrap(), plan.collect(4).unwrap());
    }
}

#[test]
fn changing_the_shared_call_graph_retains_unrelated_instances() {
    use proverb_erase::chapter13::{LiveSession, Specialization::AlwaysShare, erase_with};
    use proverb_target::Target;

    let mut st = c::new_store();
    let fixture: Fixture = read(&mut st, &corpus().join(
        "generic-runs-a-generic-body-calling-a-function-bounded-at-a-compound-type-of-its-own-parameter.accept.json"
    ));
    let mut p = fixture.whole(&mut st, c::prelude());
    // Insert an unchanged caller between main and the edited generic.
    // A dynamic call to sum<GPair<T>> needs a concrete table. The
    // alternate implementation needs only T's own member table.
    let body = |n: &str| p.bodies.names().position(|name| name == n).unwrap();
    let wrapper = body("pair_sum");
    let dormant = body("gval");
    let shareable = p.bodies.read(dormant).clone();
    let concrete = p.bodies.read(wrapper).clone();
    let signature = p
        .fns
        .iter()
        .find(|(n, _)| n == "pair_sum")
        .unwrap()
        .1
        .clone();
    p.fns.push(("inner".into(), signature));
    let inner = p.bodies.len();
    p.bodies.push(("inner".into(), concrete.clone()));
    let mut body = p.bodies.read(wrapper).into_owned();
    let c::Stmt::Var { rest, .. } = &mut body else {
        panic!()
    };
    let c::Stmt::Assign {
        r: c::RVal::Call { f, args, .. },
        ..
    } = rest.as_mut()
    else {
        panic!()
    };
    f.callee = c::Callee::Fn { g: "inner".into() };
    f.types = [c::Ty::Param { name: "T".into() }].into();
    // `inner`'s bound on `T` is met by `pair_sum`'s own
    f.evidence = vec![c::Ev::Bound {
        recv: c::Ty::Param { name: "T".into() },
        k: 0,
        via: c::List::new(),
    }]
    .into();
    args.truncate(1);
    p.bodies.replace(wrapper, &body);

    let mut session = LiveSession::default();
    let target = Target::LITTLE_64;
    for (i, (body, shared)) in [(&concrete, false), (&shareable, true), (&concrete, false)]
        .into_iter()
        .enumerate()
    {
        p.bodies.replace(inner, &body.clone());
        let rev = session.update(&mut st, &p, target, AlwaysShare, 3).unwrap();
        let clean = erase_with(rev.checked(), target, AlwaysShare, 1).unwrap();
        rev.ir().matches(&clean).unwrap();
        for name in ["inner<shared>", "pair_sum<shared>"] {
            assert_eq!(
                clean.functions.iter().any(|f| f.name == name),
                shared,
                "{name}"
            );
        }
        if i != 0 {
            // main, mk<u64> and its shared body all survive.
            assert!(
                rev.retained_instances >= 3,
                "retained {} on transition {i}",
                rev.retained_instances
            );
        }
    }

    // gval has no reachable instance. Changing its sharing constraints
    // must not force even a relocation pass over the pinned image.
    let pinned = session
        .update(&mut st, &p, target, AlwaysShare, 1)
        .unwrap()
        .ir()
        .clone();
    p.bodies.replace(dormant, &concrete);
    let rev = session.update(&mut st, &p, target, AlwaysShare, 4).unwrap();
    assert_eq!((rev.lowered_instances, rev.linked_instances), (0, 0));
    assert!(std::sync::Arc::ptr_eq(&pinned, rev.ir()));
    rev.ir()
        .matches(&erase_with(rev.checked(), target, AlwaysShare, 1).unwrap())
        .unwrap();
}

#[test]
fn publication_recycles_only_unpinned_images() {
    use proverb_codegen::{Exports, VerifiedProgram};
    use proverb_erase::chapter13::{LiveSession, Specialization::AlwaysSpecialize};
    use proverb_target::Target;
    let mut st = c::new_store();
    let fixture: Fixture = read(
        &mut st,
        &corpus().join("primitive-operations-little-endian-bytes-of-a-u32.accept.json"),
    );
    let mut p = fixture.whole(&mut st, c::prelude());
    let mut session = LiveSession::default();
    let target = Target::LITTLE_64;
    let cold = session
        .update(&mut st, &p, target, AlwaysSpecialize, 1)
        .unwrap();
    let n = cold.ir().functions.len();
    let main = cold
        .ir()
        .functions
        .iter()
        .position(|f| f.name == "main")
        .unwrap();
    let exports = |name: &str| {
        std::sync::Arc::new(Exports {
            functions: [(main, name.into())].into(),
            ..Exports::default()
        })
    };
    let first = || VerifiedProgram::publish_revision(&cold, exports("report"), None, 1).unwrap();
    let old = first();
    let renamed = first();
    let invalid = first();
    assert_eq!(old.copied_functions, n);
    assert!(
        old.verified
            .exported_functions()
            .any(|e| e == (main, "report"))
    );
    let original = old.verified.interface().program().clone();
    let at = p.bodies.position("main").unwrap();
    p.bodies.replace(
        at,
        &serde_json::from_value(serde_json::json!({
            "ret":{"gives":[],"o":{"const":{"c":{"bool":{"value":false}}}}}
        }))
        .unwrap(),
    );
    let edited = session
        .update(&mut st, &p, target, AlwaysSpecialize, 2)
        .unwrap();
    let publish = |previous, name| {
        VerifiedProgram::publish_revision(&edited, exports(name), Some(previous), 2).unwrap()
    };
    let pinned = publish(old.verified.clone(), "report");
    assert_eq!(pinned.copied_functions, n);
    assert_eq!(old.verified.interface().program(), &original);
    let recycled = publish(old.verified, "report");
    assert!(recycled.reused_types && recycled.reused_foreign);
    assert_eq!(recycled.copied_functions, 1);
    assert!(
        recycled
            .verified
            .exported_functions()
            .any(|e| e == (main, "report"))
    );
    assert_eq!(recycled.retained_checks, n - 1);
    let mut clean = edited.ir().as_ref().clone();
    exports("report").apply(&mut clean).unwrap();
    assert_ne!(original, clean);
    assert_eq!(pinned.verified.interface().program(), &clean);
    assert_eq!(recycled.verified.interface().program(), &clean);
    // Same linked bodies but a reserved C export must still be rejected.
    let bad =
        VerifiedProgram::publish_revision(&edited, exports("main"), Some(invalid.verified), 2)
            .err()
            .unwrap();
    assert!(bad.contains("available C identifier"), "{bad}");
    let changed = publish(renamed.verified, "replacement");
    assert!(changed.reused_types && !changed.reused_foreign);
    assert_eq!(changed.copied_functions, 1);
    assert!(
        changed
            .verified
            .exported_functions()
            .any(|e| e == (main, "replacement"))
    );
    exports("replacement").apply(&mut clean).unwrap();
    assert_eq!(changed.verified.interface().program(), &clean);
}

#[test]
fn direct_publication_leaves_the_linker_as_sole_owner_until_a_reader_pins_it() {
    use proverb_codegen::DirectPublication;
    use proverb_erase::chapter13::{LiveSession, Specialization::AlwaysSpecialize};
    use proverb_target::Target;
    use std::sync::Arc;
    let mut st = c::new_store();
    let fixture: Fixture = read(
        &mut st,
        &corpus().join("primitive-operations-little-endian-bytes-of-a-u32.accept.json"),
    );
    let mut p = fixture.whole(&mut st, c::prelude());
    let mut session = LiveSession::default();
    let mut live = DirectPublication::default();
    let mut skipped = DirectPublication::default();
    let main = p.bodies.names().position(|name| name == "main").unwrap();
    let original = p.bodies.read(main).clone();
    let target = Target::LITTLE_64;
    let cold = session
        .update(&mut st, &p, target, AlwaysSpecialize, 1)
        .unwrap();
    let count = cold.ir().functions.len();
    assert_eq!(live.publish(&cold, 1).unwrap().0.retained_checks, 0);
    assert!(live.publish(&cold, 1).unwrap().1);
    skipped.publish(&cold, 1).unwrap();
    // Only the session and the current revision hold the linked input.
    assert_eq!(Arc::strong_count(cold.ir()), 2);
    let storage = cold.ir().types.as_ptr();
    let prior = Arc::downgrade(cold.ir());
    drop(cold);
    p.bodies.replace(
        main,
        &serde_json::from_value(serde_json::json!({
            "ret":{"gives":[],"o":{"const":{"c":{"bool":{"value":false}}}}}
        }))
        .unwrap(),
    );
    let edited = session
        .update(&mut st, &p, target, AlwaysSpecialize, 2)
        .unwrap();
    assert!(prior.upgrade().is_none());
    assert_eq!(edited.ir().types.as_ptr(), storage);
    let (reader, hit) = live.publish(&edited, 2).unwrap();
    assert!(!hit);
    assert!(reader.reused_types && reader.reused_foreign);
    assert_eq!(reader.retained_checks, count - 1);
    drop(edited);

    p.bodies.replace(main, &original);
    let revert = session
        .update(&mut st, &p, target, AlwaysSpecialize, 2)
        .unwrap();
    assert_ne!(revert.ir().types.as_ptr(), storage);
    assert_ne!(reader.verified.interface().program(), revert.ir().as_ref());
    assert_eq!(
        live.publish(&revert, 2).unwrap().0.retained_checks,
        count - 1
    );
    // Even a byte-identical revert cannot bridge an unobserved patch.
    let missed = skipped.publish(&revert, 1).unwrap().0;
    assert!(!missed.reused_types);
    assert_eq!(missed.retained_checks, 0);
}

/// `erase.phantom`: a struct declared `Phantom` has no runtime
/// representation, so building, returning and passing one costs nothing.
#[test]
fn phantom_values_erase_to_nothing() {
    use proverb_erase::chapter13::{Specialization, erase_with};
    let p = serde_json::json!({"named": {"name": "P", "args": [], "indices": []}});
    let u32_ty = serde_json::json!({"int": {"width": 32, "signed": false}});
    let t = serde_json::json!({"param": {"name": "T"}});
    let sig_of =
        |tps: serde_json::Value, params: serde_json::Value, ret: &serde_json::Value, erased| {
            serde_json::json!({
                "typeParams": tps, "generic": [], "params": params, "needs": [],
                "ret": {"owned": {"ty": ret}}, "result": "result", "gives": [],
                "cAbi": false, "dropDef": false,
                "erased": erased,
            })
        };
    let sig = |params, ret: &serde_json::Value| sig_of(serde_json::json!([]), params, ret, false);
    let phantom_t = serde_json::json!([{"name": "T", "bounds": [], "phantom": true}]);
    let call_at = |f: &str, types: serde_json::Value, args: serde_json::Value| {
        serde_json::json!({"call": {"f": {"callee": {"fn": {"g": f}}, "types": types, "indices": []},
                           "args": args, "largs": [], "binds": [], "apart": []}})
    };
    let call = |f: &str, args| call_at(f, serde_json::json!([]), args);
    let ret = |x: &str| serde_json::json!({"ret": {"o": {"move": {"p": {"loc": {"x": x}}}}, "gives": []}});
    let assign =
        |x: &str, ty: &serde_json::Value, r: serde_json::Value, rest: serde_json::Value| {
            serde_json::json!({"var": {"x": x, "ty": ty, "rest": {"assign": {
            "p": {"loc": {"x": x}}, "r": r, "rest": rest}}}})
        };
    let moved = |x: &str| serde_json::json!([{"val": {"o": {"move": {"p": {"loc": {"x": x}}}}}}]);
    let unit = serde_json::json!([["_seal", {"const": {"c": "unit"}}]]);
    let make = assign(
        "r",
        &p,
        serde_json::json!({"struct": {"ty": p, "fields": unit, "logical": []}}),
        ret("r"),
    );
    // q := make(); q1 := ghost(q); q2 := keep::<P>(q1); n := take(q2)
    let main = assign(
        "q",
        &p,
        call("make", serde_json::json!([])),
        assign(
            "q1",
            &p,
            call("ghost", moved("q")),
            assign(
                "q2",
                &p,
                call_at("keep", serde_json::json!([p]), moved("q1")),
                assign(
                    "n",
                    &u32_ty,
                    call("take", moved("q2")),
                    serde_json::json!({"ret": {"o": {"copy": {"p": {"loc": {"x": "n"}}}}, "gives": []}}),
                ),
            ),
        ),
    );
    let json = serde_json::json!({
        "definitions": [], "enums": [], "traits": [], "impls": [], "perms": [],
        "records": [], "trusted": [], "erasedFns": [],
        "structs": [{"name": "P", "typeParams": [], "indices": [],
                     "fields": [["_seal", {"tuple": {"elems": []}}]], "plain": true,
                     "phantom": true}],
        "fns": [
            ["make", sig(serde_json::json!([]), &p)],
            ["take", sig(serde_json::json!([["x", ["val", p]]]), &u32_ty)],
            ["main", sig(serde_json::json!([]), &u32_ty)],
            // an erased function, and a generic one over a Phantom parameter
            ["ghost", sig_of(serde_json::json!([]), serde_json::json!([["x", ["val", p]]]), &p, true)],
            ["keep", sig_of(phantom_t, serde_json::json!([["x", ["val", t]]]), &t, false)],
        ],
        "bodies": [
            ["make", make],
            ["take", {"ret": {"o": {"const": {"c": {"int": {"value": "7", "width": 32, "signed": false}}}}, "gives": []}}],
            ["main", main],
            ["ghost", ret("x")],
            ["keep", ret("x")],
        ],
    });
    let mut st = c::new_store();
    let program: Program = c::terms::with_store(&mut st, || serde_json::from_value(json)).unwrap();
    let program = program.after(c::prelude());
    let checked = Checked13::new(&mut st, &program).unwrap();
    for policy in [
        Specialization::AlwaysSpecialize,
        Specialization::AlwaysShare,
    ] {
        let ir = erase_with(&checked, proverb_target::Target::LITTLE_64, policy, 1).unwrap();
        proverb_codegen::verify(&ir, 1).unwrap();
        let f = |name: &str| ir.functions.iter().find(|f| f.name == name).unwrap();
        assert!(
            f("make").params.is_empty() && f("make").locals.is_empty(),
            "{policy:?}"
        );
        assert!(f("take").params.is_empty(), "{policy:?}");
        // `fn.erase`: an erased function is not compiled and its call is gone
        assert!(ir.functions.iter().all(|f| f.name != "ghost"), "{policy:?}");
        // main calls make, keep and take: three calls, not four
        let calls = f("main")
            .statements
            .iter()
            .filter(|s| {
                matches!(
                    s,
                    proverb_erase::Stmt::Assign(_, proverb_erase::Value::Call(..))
                )
            })
            .count();
        assert_eq!(calls, 3, "{policy:?}");
        assert!(
            f("make")
                .statements
                .iter()
                .any(|s| matches!(s, proverb_erase::Stmt::Return(proverb_erase::Operand::Unit))),
            "{policy:?}"
        );
    }
}

/// All that can start a program, those of its library included.
fn every(checked: &Checked13<'_>) -> proverb_erase::chapter13::Roots {
    let names = checked.program().fns.iter().map(|(name, _)| name.as_str());
    let names = names.filter(|name| checked.roots([*name]).is_ok());
    checked.roots(names).unwrap()
}

fn erase_every(
    checked: &Checked13<'_>,
    target: proverb_target::Target,
    policy: proverb_erase::chapter13::Specialization,
) -> Result<proverb_erase::Program, proverb_erase::Error> {
    let plan = proverb_erase::chapter13::Erasure::new(checked, target, policy)?;
    plan.collect_roots(&every(checked), 1)
}

trait Every {
    fn every(self) -> Self;
}

impl Every for proverb_erase::chapter13::PendingRevision<'_, '_> {
    fn every(self) -> Self {
        let roots = every(self.checked());
        self.only(roots)
    }
}

#[test]
fn share_only_frozen_roots_between_sibling_targets() {
    use proverb_erase::chapter13::{LibraryInstances, LiveSession, Specialization::*};
    use proverb_target::{Endian, PointerWidth, Target};
    use std::sync::Arc;
    let fixture = || {
        let mut st = c::new_store();
        let fixture: Fixture = read(
            &mut st,
            &corpus().join("statics-a-string-literal-s-static-held-shared.accept.json"),
        );
        let mut base = fixture.whole(&mut st, c::prelude());
        base.freeze();
        Checked13::new(&mut st, &base).unwrap();
        (st, base)
    };
    let (mut st, base) = fixture();
    let kernel = Arc::new(c::kernel::LibraryKernel::admit(&mut st, &base).unwrap());
    let sealed = Arc::new(st);
    let target = Target::LITTLE_64;
    let batch = LibraryInstances::new(kernel.clone(), target, AlwaysSpecialize);
    let cache = LibraryInstances::new(kernel.clone(), target, AlwaysSpecialize);
    let run = |store: &Arc<Store>, mut p: Program, target, policy| {
        let mut st = Store::over_sealed(store.clone());
        let mut session = LiveSession::with_search(NoFacts, None);
        let rev = session
            .check_and_fill(&mut st, &mut p, 2)
            .unwrap()
            .every()
            .erase_with_library(target, policy, 2, Some(&cache))
            .unwrap();
        rev.ir()
            .matches(&erase_every(rev.checked(), target, policy).unwrap())
            .unwrap();
        (rev.retained_instances, rev.lowered_instances)
    };
    let (hits, roots) = run(&sealed, base.clone(), target, AlwaysSpecialize);
    assert_eq!(hits, 0);
    assert!(roots > 0);
    let mut client = base.clone();
    let sig = base
        .fns
        .iter()
        .find(|(n, _)| n == "main")
        .unwrap()
        .1
        .clone();
    let body = base.bodies.find("main").unwrap().read().clone();
    // An invalid runtime binding can fail after the library roots
    // have been lowered. A failed link must never seed the next target.
    let mut bad = base.clone();
    bad.fns.push(("std::lifetime::read".into(), sig.clone()));
    let reject = || {
        let mut st = Store::over_sealed(sealed.clone());
        let checked = Checked13::new(&mut st, &bad).unwrap();
        let clean = erase_every(&checked, target, AlwaysSpecialize).unwrap_err();
        assert_eq!(
            batch
                .collect(
                    &checked,
                    Some(&every(&checked)),
                    target,
                    AlwaysSpecialize,
                    2
                )
                .unwrap_err(),
            clean
        );
    };
    let collect = |library: &LibraryInstances, p: &Program, policy| {
        let mut st = Store::over_sealed(sealed.clone());
        let checked = Checked13::new(&mut st, p).unwrap();
        let (ir, hits) = library
            .collect(&checked, Some(&every(&checked)), target, policy, 2)
            .unwrap();
        assert_eq!(ir, erase_every(&checked, target, policy).unwrap());
        hits
    };
    // The two siblings extend the same prefix with a concrete layout.
    // Keep the count fixed while changing just one field or payload.
    let layouts = LibraryInstances::new(kernel, target, AlwaysSpecialize);
    let mut extended = base.clone();
    extended.structs.push(
        serde_json::from_value(serde_json::json!({
            "name":"Client", "typeParams":[], "indices":[], "fields":[["field","bool"]],
            "plain":true, "copy":true
        }))
        .unwrap(),
    );
    extended.enums.push(
        serde_json::from_value(serde_json::json!({
            "name":"Choice", "typeParams":[], "variants":[["Yes",["bool"]]],
            "plain":true, "copy":true
        }))
        .unwrap(),
    );
    assert_eq!(collect(&layouts, &extended, AlwaysSpecialize), 0);
    assert_eq!(collect(&layouts, &extended, AlwaysSpecialize), roots);
    let mut changed = extended.clone();
    changed.structs[base.structs.len()].fields[0].1 = c::Ty::Char;
    assert_eq!(collect(&layouts, &changed, AlwaysSpecialize), 0);
    changed = extended.clone();
    changed.enums[base.enums.len()].variants[0].1[0] = c::Ty::Char;
    assert_eq!(collect(&layouts, &changed, AlwaysSpecialize), 0);
    assert_eq!(collect(&layouts, &base, AlwaysSpecialize), 0);
    assert_eq!(collect(&layouts, &extended, AlwaysSpecialize), roots);
    reject();
    assert_eq!(collect(&batch, &base, AlwaysSpecialize), 0);
    reject();
    client.fns.push(("client".into(), sig));
    client.bodies.push(("client".into(), body));
    assert_eq!(collect(&batch, &client, AlwaysSpecialize), roots);
    assert_eq!(collect(&cache, &client, AlwaysSpecialize), roots);
    assert_eq!(collect(&batch, &client, AlwaysShare), 0);
    assert_eq!(
        run(&sealed, client.clone(), target, AlwaysSpecialize),
        (roots, 1)
    );
    assert_eq!(run(&sealed, client.clone(), target, AlwaysShare).0, 0);
    assert_eq!(
        run(
            &sealed,
            client.clone(),
            Target::new(PointerWidth::W64, Endian::Big),
            AlwaysSpecialize
        )
        .0,
        0
    );
    let mut extra = base.statics[0].clone();
    extra.name = "additional".into();
    client.statics.push(extra);
    assert_eq!(
        run(&sealed, client.clone(), target, AlwaysSpecialize),
        (roots, 1)
    );
    client.statics[0].init = c::Datum::str("longer string");
    assert_eq!(collect(&batch, &client, AlwaysSpecialize), 0);
    // Even an explicit projection request must fall back when the
    // library static read by the root now has a different length.
    {
        let mut st = Store::over_sealed(sealed.clone());
        let mut session = LiveSession::with_search(NoFacts, None);
        let mut changed = client.clone();
        let rev = session
            .check_and_fill(&mut st, &mut changed, 2)
            .unwrap()
            .project_client()
            .every()
            .erase_with_library(target, AlwaysSpecialize, 2, Some(&cache))
            .unwrap();
        assert_eq!(rev.lowered_instances, roots + 1);
        rev.ir()
            .matches(&erase_every(rev.checked(), target, AlwaysSpecialize).unwrap())
            .unwrap();
    }
    assert_eq!(run(&sealed, client, target, AlwaysSpecialize).0, 0);
    let (other, independent) = fixture();
    assert_eq!(
        run(&Arc::new(other), independent, target, AlwaysSpecialize).0,
        0
    );

    // Editing one adopter must leave the published body intact.
    let mut st = Store::over_sealed(sealed.clone());
    let mut session = LiveSession::with_search(NoFacts, None);
    let mut p = base.clone();
    let original = session
        .check_and_fill(&mut st, &mut p, 2)
        .unwrap()
        .every()
        .erase_with_library(target, AlwaysSpecialize, 2, Some(&cache))
        .unwrap()
        .ir()
        .clone();
    let at = p.bodies.position("main").unwrap();
    p.bodies.replace(
        at,
        &c::Stmt::Ret {
            o: c::Operand::Const {
                c: c::Const::Bool { value: false },
            },
            gives: vec![],
        },
    );
    let edited = session
        .check_and_fill(&mut st, &mut p, 2)
        .unwrap()
        .every()
        .erase_with_library(target, AlwaysSpecialize, 2, Some(&cache))
        .unwrap();
    assert_ne!(*original, **edited.ir());
    edited
        .ir()
        .matches(&erase_every(edited.checked(), target, AlwaysSpecialize).unwrap())
        .unwrap();
    assert_eq!(run(&sealed, p, target, AlwaysSpecialize).0, 0);
    assert_eq!(run(&sealed, base, target, AlwaysSpecialize), (roots, 0));
}

#[test]
fn a_client_supplied_string_length_never_enters_shared_library_ir() {
    use proverb_erase::chapter13::{
        LibraryInstances, LiveSession, Specialization::AlwaysSpecialize,
    };
    use proverb_target::Target;
    use std::sync::Arc;
    let mut st = c::new_store();
    let fixture: Fixture = read(
        &mut st,
        &corpus().join("statics-a-string-literal-s-static-held-shared.accept.json"),
    );
    let mut program = fixture.whole(&mut st, c::prelude());
    program.freeze();
    Checked13::new(&mut st, &program).unwrap();
    // Manufacture a partial prefix to exercise the publication guard.
    // LibraryKernel admits logic only. Both complete clients below must
    // independently pass Core, without using the prefix for proof checking.
    let mut prefix = program.clone();
    prefix.statics = Default::default();
    let kernel = Arc::new(c::kernel::LibraryKernel::admit(&mut st, &prefix).unwrap());
    let sealed = Arc::new(st);
    let target = Target::LITTLE_64;
    let cache = LibraryInstances::new(kernel, target, AlwaysSpecialize);
    for (i, text) in ["short", "a much longer string"].into_iter().enumerate() {
        let mut st = Store::over_sealed(sealed.clone());
        let mut p = program.clone();
        p.statics[0].init = c::Datum::str(text);
        let mut session = LiveSession::with_search(NoFacts, None);
        let rev = session
            .check_and_fill(&mut st, &mut p, 2)
            .unwrap()
            .every()
            .erase_with_library(target, AlwaysSpecialize, 2, Some(&cache))
            .unwrap();
        rev.ir()
            .matches(&erase_every(rev.checked(), target, AlwaysSpecialize).unwrap())
            .unwrap();
        if i == 1 {
            assert!(rev.retained_instances > 0);
            assert_eq!(rev.lowered_instances, 1);
        }
    }
}

/// `fn abort(a: &()) -> !` (the `abort` intrinsic) and `fn main() -> u32
/// { u := (); r := abort(&u); case move r {} }`: the call ends the run.
#[test]
fn an_abort_call_ends_the_run() {
    use proverb_erase::chapter13::{Specialization, erase_with};
    let unit = serde_json::json!({"tuple": {"elems": []}});
    let sig = |params: serde_json::Value, ret: serde_json::Value, intrinsic: Option<&str>| {
        serde_json::json!({
            "typeParams": [], "generic": [], "params": params, "needs": [],
            "ret": {"owned": {"ty": ret}}, "result": "result", "gives": [],
            "cAbi": false, "dropDef": false,
            "erased": false, "intrinsic": intrinsic,
        })
    };
    let main = serde_json::json!({"var": {"x": "u", "ty": unit, "rest": {"assign": {
    "p": {"loc": {"x": "u"}}, "r": {"use": {"o": {"const": {"c": "unit"}}}},
    "rest": {"var": {"x": "r", "ty": "never", "rest": {"assign": {
        "p": {"loc": {"x": "r"}},
        "r": {"call": {"f": {"callee": {"fn": {"g": "abort"}}, "types": [], "indices": []},
                       "args": [{"shr": {"p": {"loc": {"x": "u"}}}}],
                       "largs": [], "binds": [], "apart": []}},
        "rest": {"case": {"o": {"move": {"p": {"loc": {"x": "r"}}}}, "h": "h", "arms": []}},
    }}}}}}}});
    let json = serde_json::json!({
        "definitions": [], "enums": [], "traits": [], "impls": [], "perms": [],
        "records": [], "trusted": [], "erasedFns": [], "structs": [],
        "fns": [
            ["abort", sig(serde_json::json!([["a", ["shr", unit]]]), serde_json::json!("never"), Some("abort"))],
            ["main", sig(serde_json::json!([]), serde_json::json!({"int": {"width": 32, "signed": false}}), None)],
        ],
        "bodies": [["main", main]],
    });
    let mut st = c::new_store();
    let program: Program = c::terms::with_store(&mut st, || serde_json::from_value(json)).unwrap();
    let program = program.after(c::prelude());
    let checked = Checked13::new(&mut st, &program).unwrap();
    for policy in [
        Specialization::AlwaysSpecialize,
        Specialization::AlwaysShare,
    ] {
        let ir = erase_with(&checked, proverb_target::Target::LITTLE_64, policy, 1).unwrap();
        proverb_codegen::verify(&ir, 1).unwrap();
        let main = ir.functions.iter().find(|f| f.name == "main").unwrap();
        assert!(
            main.statements
                .iter()
                .any(|s| matches!(s, proverb_erase::Stmt::Abort)),
            "{policy:?}"
        );
        assert!(ir.functions.iter().all(|f| f.name != "abort"), "{policy:?}");
    }
}

/// `fn pair<T: Phantom>(x: T) -> ((), T)`, erased, and a shared
/// `fn keep<T: Phantom>(x: T) { r := pair<T>(move x); return () }`: the
/// dropped call's result is the one value of `((), T)`, a struct of its
/// runtime parts, here `()`.
#[test]
fn a_dropped_call_gives_the_one_value_of_its_result() {
    use proverb_erase::chapter13::{Specialization, erase_with};
    let st = &mut c::new_store();
    let text = |p: PathBuf| std::fs::read_to_string(&p).unwrap();
    let mut f: serde_json::Value = serde_json::from_str(&text(
        corpus().join("erased-phantom-values-a-phantom-bounded-parameter.accept.json"),
    ))
    .unwrap();
    let t = serde_json::json!({"param": {"name": "T"}});
    let unit = serde_json::json!({"tuple": {"elems": []}});
    let pair = serde_json::json!({"tuple": {"elems": [unit, t]}});
    let mv = |x: &str| serde_json::json!({"move": {"p": {"loc": {"x": x}}}});
    let call = |g: &str, ty: &serde_json::Value, o: serde_json::Value| {
        serde_json::json!({"call": {"apart": [], "args": [{"val": {"o": o}}], "binds": [], "largs": [],
            "f": {"callee": {"fn": {"g": g}}, "indices": [], "types": [ty]}}})
    };
    let program = f["program"].as_object_mut().unwrap();
    let fns = program["fns"].as_array_mut().unwrap();
    let ghost = fns.iter().find(|e| e[0] == "ghost").unwrap()[1].clone();
    let mut pair_sig = ghost.clone();
    pair_sig["ret"] = serde_json::json!({"owned": {"ty": pair}});
    let mut keep = ghost;
    keep["erased"] = false.into();
    keep["ret"] = serde_json::json!({"owned": {"ty": pair}});
    fns.push(serde_json::json!(["pair", pair_sig]));
    fns.push(serde_json::json!(["keep", keep]));
    let bodies = program["bodies"].as_array_mut().unwrap();
    bodies.retain(|e| e[0] != "main");
    bodies.push(
        serde_json::json!(["pair", {"var": {"x": "r", "ty": pair, "rest": {"assign": {
        "p": {"loc": {"x": "r"}},
        "r": {"tuple": {"elems": [{"const": {"c": "unit"}}, mv("x")]}},
        "rest": {"ret": {"gives": [], "o": mv("r")}}}}}}]),
    );
    bodies.push(
        serde_json::json!(["keep", {"var": {"x": "r", "ty": pair, "rest": {"assign": {
        "p": {"loc": {"x": "r"}}, "r": call("pair", &t, mv("x")),
        "rest": {"ret": {"gives": [], "o": mv("r")}}}}}}]),
    );
    let unit_pair = serde_json::json!({"tuple": {"elems": [unit, unit]}});
    bodies.push(serde_json::json!(["main", {"var": {"x": "r", "ty": unit_pair, "rest": {"assign": {
        "p": {"loc": {"x": "r"}}, "r": call("keep", &unit, serde_json::json!({"const": {"c": "unit"}})),
        "rest": {"ret": {"gives": [], "o": {"const": {"c": "unit"}}}}}}}}]));
    let f: Fixture = c::terms::with_store(st, || serde_json::from_value(f)).unwrap();
    let mut prelude = c::prelude().clone();
    prelude.freeze();
    let program = f.whole(st, &prelude);
    let checked = Checked13::new(st, &program).unwrap();
    for policy in [
        Specialization::AlwaysShare,
        Specialization::AlwaysSpecialize,
    ] {
        let ir = erase_with(&checked, proverb_target::Target::LITTLE_64, policy, 1)
            .unwrap_or_else(|e| panic!("{policy:?}: {e}"));
        proverb_codegen::verify(&ir, 1).unwrap_or_else(|e| panic!("{policy:?}: {e}"));
    }
}

#[test]
fn sibling_targets_reuse_the_library_generic() {
    use proverb_erase::chapter13::{Erasure, LibraryInstances, LiveSession, Specialization::*};
    use proverb_target::Target;
    use std::sync::Arc;

    let mut st = c::new_store();
    let fixture: Fixture = read(
        &mut st,
        &corpus().join("generic-runs-a-generic-enum-with-no-payload-gives-the-default.accept.json"),
    );
    let mut base = fixture.whole(&mut st, c::prelude());
    base.freeze();
    Checked13::new(&mut st, &base).unwrap();
    let kernel = Arc::new(c::kernel::LibraryKernel::admit(&mut st, &base).unwrap());
    let sealed = Arc::new(st);
    let target = Target::LITTLE_64;
    for policy in [AlwaysSpecialize, AlwaysShare] {
        let cache = LibraryInstances::new(kernel.clone(), target, policy);
        let mut st = Store::over_sealed(sealed.clone());
        let checked = Checked13::new(&mut st, &base).unwrap();
        let plan = Erasure::new(&checked, target, policy).unwrap();
        let roots = base
            .fns
            .iter()
            .filter(|(n, _)| plan.root(n).is_some())
            .count();
        let (cold, hits) = cache
            .collect(&checked, Some(&every(&checked)), target, policy, 2)
            .unwrap();
        assert_eq!(hits, 0);
        assert_eq!(cold, erase_every(&checked, target, policy).unwrap());
        let mut sibling = Store::over_sealed(sealed.clone());
        let mut session = LiveSession::with_search(NoFacts, None);
        let mut program = base.clone();
        let rev = session
            .check_and_fill(&mut sibling, &mut program, 2)
            .unwrap()
            .every()
            .erase_with_library(target, policy, 2, Some(&cache))
            .unwrap();
        rev.ir().matches(&cold).unwrap();
        assert!(
            rev.retained_instances > roots,
            "{policy:?} retained {} for {roots} roots",
            rev.retained_instances
        );
        let (warm, hits) = cache
            .collect(
                rev.checked(),
                Some(&every(rev.checked())),
                target,
                policy,
                2,
            )
            .unwrap();
        assert_eq!(warm, cold);
        assert_eq!(hits, rev.retained_instances);
        // Simulate a restored edit that now calls a generic library
        // function. The reachable adapter and specialization must survive,
        // even with an empty process-local instance cache.
        let fresh = LibraryInstances::new(kernel.clone(), target, policy);
        let sig = base
            .fns
            .iter()
            .find(|(n, _)| n == "main")
            .unwrap()
            .1
            .clone();
        let body = base.bodies.find("main").unwrap().read().clone();
        program.fns.push(("client".into(), sig));
        program.bodies.push(("client".into(), body));
        let projected = session
            .check_and_fill(&mut sibling, &mut program, 2)
            .unwrap()
            .project_client()
            .erase_with_library(target, policy, 2, Some(&fresh))
            .unwrap();
        let expected = Erasure::new(projected.checked(), target, policy)
            .unwrap()
            .collect_roots(&projected.checked().roots(["client"]).unwrap(), 1)
            .unwrap();
        projected.ir().matches(&expected).unwrap();
        assert_eq!(projected.lowered_instances, expected.functions.len());
        proverb_codegen::VerifiedProgram::new(expected, 1).unwrap();

        // No edit. A normal request must still rediscover all roots.
        let full = session
            .check_and_fill(&mut sibling, &mut program, 2)
            .unwrap()
            .every()
            .erase_with_library(target, policy, 2, Some(&fresh))
            .unwrap();
        full.ir()
            .matches(&erase_every(full.checked(), target, policy).unwrap())
            .unwrap();
        assert_eq!(full.ir().functions.len(), cold.functions.len() + 1);
    }
}

#[test]
fn requested_roots_share_transitive_imports_in_first_request_order() {
    use proverb_erase::chapter13::{Erasure, Specialization::*};
    use proverb_target::Target;
    let mut st = c::new_store();
    let fixture: Fixture = read(
        &mut st,
        &corpus().join("generic-runs-a-generic-enum-with-no-payload-gives-the-default.accept.json"),
    );
    let mut p = fixture.whole(&mut st, c::prelude());
    let sig = p.fns.iter().find(|(n, _)| n == "main").unwrap().1.clone();
    let body = p.bodies.find("main").unwrap().read().clone();
    p.fns.push(("another".into(), sig));
    p.bodies.push(("another".into(), body));
    let checked = Checked13::new(&mut st, &p).unwrap();
    for policy in [AlwaysShare, AlwaysSpecialize] {
        let plan = Erasure::new(&checked, Target::LITTLE_64, policy).unwrap();
        let one = plan.root("main").unwrap().collect(1).unwrap();
        let collect = |names: &[&str], threads| {
            let roots = checked.roots(names.iter().copied())?;
            plan.collect_roots(&roots, threads)
        };
        let many = collect(&["another", "main", "another"], 4).unwrap();
        assert_eq!(many, collect(&["another", "main"], 1).unwrap());
        assert_eq!(many.functions[0].name, "another");
        assert_eq!(many.functions[1].name, "main");
        assert_eq!(many.functions.len(), one.functions.len() + 1);
        assert_eq!(many.statics.len(), one.statics.len());
        proverb_codegen::VerifiedProgram::new(many, 1).unwrap();
        assert!(collect(&[], 1).unwrap().functions.is_empty());
        for invalid in ["missing", "get_or"] {
            let err = collect(&["main", invalid], 2).unwrap_err();
            assert_eq!(err.function.as_deref(), Some(invalid));
        }
    }
}

/// A session that was asked for one function links just what that reaches.
/// What it is asked for later joins that, and an error elsewhere is found
/// only by a request for the whole program.
#[test]
fn a_session_links_what_it_is_asked_for() {
    use proverb_erase::chapter13::{Erasure, LiveSession, Specialization::*};
    use proverb_target::Target;
    let named = "generic-runs-a-generic-enum-with-no-payload-gives-the-default.accept.json";
    let target = Target::LITTLE_64;
    for policy in [AlwaysShare, AlwaysSpecialize] {
        let mut st = c::new_store();
        let fixture: Fixture = read(&mut st, &corpus().join(named));
        let mut p = fixture.whole(&mut st, c::prelude());
        let sig = p.fns.iter().find(|(n, _)| n == "main").unwrap().1.clone();
        let copy = |p: &mut Program, name: &str, of: &str| {
            let body = p.bodies.find(of).unwrap().read().clone();
            p.fns.push((name.into(), sig.clone()));
            p.bodies.push((name.into(), body));
        };
        copy(&mut p, "another", "main");
        let mut session = LiveSession::with_search(NoFacts, None);
        // Returns which of the functions that can start are there, how many
        // were lowered, and whether it was done with a patch.
        let mut last = std::sync::Weak::new();
        let mut link = |p: &Program, names: Option<&[&str]>| {
            let mut p = p.clone();
            let pending = session.check_and_fill(&mut st, &mut p, 2).unwrap();
            let roots = names.map(|names| {
                let roots = pending.checked().roots(names.iter().copied());
                roots.unwrap()
            });
            let pending = match &roots {
                Some(roots) => pending.only(roots.clone()),
                None => pending,
            };
            let clean = Erasure::new(pending.checked(), target, policy).unwrap();
            let clean = clean.collect_from(roots.as_ref(), 1);
            let live = match pending.erase(target, policy, 2) {
                Ok(live) => live,
                Err(e) => {
                    assert_eq!(e, clean.unwrap_err());
                    return None;
                }
            };
            live.ir().matches(&clean.unwrap()).unwrap();
            let patched = live.patch_since(&last).is_some();
            last = std::sync::Arc::downgrade(live.ir());
            let functions = &live.ir().functions;
            let starts = ["main", "another", "third", "std::lifetime::read"];
            let there = |name: &&str| functions.iter().any(|f| f.name == *name);
            let there: Vec<_> = starts.into_iter().filter(there).collect();
            Some((there, live.lowered_instances, patched))
        };
        let (there, lowered, patched) = link(&p, Some(&["main"])).unwrap();
        assert_eq!((there, patched), (vec!["main"], false));
        // The same again, and another one that needs only itself.
        let known = Some((vec!["main"], 0, true));
        assert_eq!(link(&p, Some(&["main"])), known);
        assert_eq!(link(&p, Some(&[])), known);
        let both = |lowered| Some((vec!["main", "another"], lowered, true));
        assert_eq!(link(&p, Some(&["another"])), both(1));
        assert_eq!(link(&p, Some(&["main"])), both(0));
        // A new function is linked once it is asked for.
        copy(&mut p, "third", "main");
        assert_eq!(link(&p, Some(&["main"])), both(0));
        let zero = serde_json::json!({"ret": {
            "o": {"const": {"c": {"int": {"signed": true, "width": 64, "value": "0"}}}},
            "gives": [],
        }});
        let ret: c::Stmt = serde_json::from_value(zero).unwrap();
        let edit = |p: &mut Program, name: &str| {
            let at = p.bodies.position(name).unwrap();
            p.bodies.replace(at, &ret.clone());
        };
        edit(&mut p, "third");
        assert_eq!(link(&p, Some(&["main"])), both(0));
        edit(&mut p, "another");
        assert_eq!(link(&p, Some(&["main"])), both(1));
        // From here on it has the whole program, new functions included.
        let all = vec!["main", "another", "third"];
        let (there, rest, patched) = link(&p, None).unwrap();
        assert_eq!((&there, patched), (&all, true));
        assert!(rest > lowered);
        edit(&mut p, "main");
        assert_eq!(link(&p, Some(&["third"])), Some((all.clone(), 1, true)));
        assert_eq!(link(&p, None), Some((all, 0, true)));
        // This one, which nothing calls, cannot be translated.
        p.fns.push(("std::lifetime::read".into(), sig.clone()));
        let (there, _, patched) = link(&p, Some(&["main"])).unwrap();
        assert_eq!((there, patched), (vec!["main"], false));
        assert_eq!(link(&p, None), None);
        assert_eq!(link(&p, Some(&["main"])).unwrap().0, ["main"]);
    }
}

/// What no request asked for is translated after it, once, and then again
/// only where an edit leads to it. The session needs no bodies for that.
#[test]
fn a_session_checks_what_nobody_asked_for() {
    use proverb_codegen::DirectPublication;
    use proverb_erase::chapter13::{Erasure, LiveSession, Specialization::*};
    use proverb_target::Target;
    enum Unfit {
        Untranslated(proverb_erase::Error),
        Invalid(String),
    }
    impl From<proverb_erase::Error> for Unfit {
        fn from(e: proverb_erase::Error) -> Self {
            Self::Untranslated(e)
        }
    }
    let named = "generic-runs-a-generic-enum-with-no-payload-gives-the-default.accept.json";
    let target = Target::LITTLE_64;
    for (policy, keep) in [
        (AlwaysShare, false),
        (AlwaysSpecialize, false),
        (AlwaysShare, true),
    ] {
        let mut st = c::new_store();
        let fixture: Fixture = read(&mut st, &corpus().join(named));
        let mut p = fixture.whole(&mut st, c::prelude());
        let sig = p.fns.iter().find(|(n, _)| n == "main").unwrap().1.clone();
        let copy = |p: &mut Program, name: &str| {
            let body = p.bodies.find("main").unwrap().read().clone();
            p.fns.push((name.into(), sig.clone()));
            p.bodies.push((name.into(), body));
        };
        copy(&mut p, "another");
        let mut session = LiveSession::with_search(NoFacts, None);
        let mut publication = DirectPublication::default();
        // Links these functions, then the rest. Returns how many were
        // lowered for the rest and how many verified functions stayed, or
        // nothing if there was nothing to do.
        let mut rest = |p: &Program, names: Option<&[&str]>| {
            let mut p = p.clone();
            let pending = session.check_and_fill(&mut st, &mut p, 2).unwrap();
            let roots = names.map(|names| {
                let roots = pending.checked().roots(names.iter().copied());
                roots.unwrap()
            });
            let pending = match &roots {
                Some(roots) => pending.only(roots.clone()),
                None => pending,
            };
            let revision = pending.erase(target, policy, 2).unwrap();
            let functions = revision.checked().functions().clone();
            drop(revision);
            let checked = || Checked13::again(&st, &p, functions.clone());
            let clean = Erasure::new(&checked(), target, policy).unwrap().collect(1);
            let how = (target, policy.into());
            let found = session.check_rest(checked(), how, keep, None, 2, |rest| {
                if keep {
                    rest.ir().matches(clean.as_ref().unwrap()).unwrap();
                }
                let (published, _) = publication.publish(rest, 2).map_err(Unfit::Invalid)?;
                Ok((rest.lowered_instances, published.retained_checks))
            });
            match found {
                Ok(done) => {
                    clean.unwrap();
                    Ok(done)
                }
                Err(Unfit::Untranslated(e)) => {
                    assert_eq!(clean.unwrap_err(), e);
                    Err(e)
                }
                Err(Unfit::Invalid(e)) => panic!("{e}"),
            }
        };
        let main = Some(&["main"][..]);
        let (all, kept) = rest(&p, main).unwrap().unwrap();
        assert!(all > 1);
        assert_eq!(kept, 0);
        assert_eq!(rest(&p, main).unwrap(), None);
        assert_eq!(rest(&p, Some(&["another"])).unwrap(), None);
        // A new function, and an edit of each of the three.
        copy(&mut p, "third");
        let redone = Some((1, all));
        assert_eq!(rest(&p, main).unwrap(), redone);
        let zero = serde_json::json!({"ret": {
            "o": {"const": {"c": {"int": {"signed": true, "width": 64, "value": "0"}}}},
            "gives": [],
        }});
        let ret: c::Stmt = serde_json::from_value(zero).unwrap();
        for name in ["another", "main", "third"] {
            let at = p.bodies.position(name).unwrap();
            let old = p.bodies.read(at).into_owned();
            p.bodies.replace(at, &ret);
            assert_eq!(rest(&p, main).unwrap(), redone, "{name}");
            // An edit that is undone, with one that nobody checked between.
            p.bodies.replace(at, &old);
            assert_eq!(rest(&p, main).unwrap(), redone, "{name}");
        }
        // One that cannot be translated is found until it is gone.
        let before = p.clone();
        p.fns.push(("std::lifetime::read".into(), sig.clone()));
        for _ in 0..2 {
            let e = rest(&p, main).unwrap_err();
            assert_eq!(e.function.as_deref(), Some("std::lifetime::read"));
        }
        assert_eq!(rest(&before, main).unwrap(), Some((all + 1, 0)));
        // Nothing is left after a request for the whole program.
        assert_eq!(rest(&before, None).unwrap(), None);
        assert_eq!(rest(&before, main).unwrap(), None);
    }
}

/// The rest of a program catches up with several edits at once.
#[test]
fn the_rest_of_a_program_can_wait() {
    use proverb_codegen::DirectPublication;
    use proverb_erase::chapter13::{Erasure, LiveSession, Specialization::*};
    use proverb_target::Target;
    let named = "generic-runs-a-generic-enum-with-no-payload-gives-the-default.accept.json";
    let target = Target::LITTLE_64;
    let mut st = c::new_store();
    let fixture: Fixture = read(&mut st, &corpus().join(named));
    let mut p = fixture.whole(&mut st, c::prelude());
    let (sig, body) = {
        let sig = p.fns.iter().find(|(n, _)| n == "main").unwrap();
        let body = p.bodies.find("main").unwrap().read();
        (sig.1.clone(), body.clone())
    };
    let add = |p: &mut Program, name: &str| {
        p.fns.push((name.into(), sig.clone()));
        p.bodies.push((name.into(), body.clone()));
    };
    for name in ["f0", "f1", "f2"] {
        add(&mut p, name);
    }
    let mut before = p.clone();
    add(&mut before, "last");
    let mut session = LiveSession::with_search(NoFacts, None);
    let mut publication = DirectPublication::default();
    let mut step = |p: &Program, rest: bool| {
        let mut p = p.clone();
        let pending = session.check_and_fill(&mut st, &mut p, 2).unwrap();
        let roots = pending.checked().roots(["main"]).unwrap();
        let revision = pending.only(roots).erase(target, AlwaysShare, 2).unwrap();
        let functions = revision.checked().functions().clone();
        drop(revision);
        if !rest {
            return None;
        }
        let checked = Checked13::again(&st, &p, functions);
        let clean = Erasure::new(&checked, target, AlwaysShare).unwrap();
        let clean = clean.collect(1).unwrap();
        let how = (target, AlwaysShare.into());
        let found = session.check_rest(checked, how, true, None, 2, |rest| {
            rest.ir().matches(&clean).unwrap();
            publication.publish(rest, 2).unwrap();
            Ok::<_, proverb_erase::Error>(rest.lowered_instances)
        });
        found.unwrap()
    };
    let all = step(&before, true).unwrap();
    // The last function goes, another one comes in its place, and a third
    // changes twice.
    step(&p, false);
    add(&mut p, "new");
    let zero = serde_json::json!({"ret": {
        "o": {"const": {"c": {"int": {"signed": true, "width": 64, "value": "0"}}}},
        "gives": [],
    }});
    let ret: c::Stmt = serde_json::from_value(zero).unwrap();
    let at = p.bodies.position("f1").unwrap();
    p.bodies.replace(at, &ret);
    step(&p, false);
    let at = p.bodies.position("f1").unwrap();
    p.bodies.replace(at, &body.clone());
    step(&p, false);
    assert_eq!(step(&p, true), Some(2));
    assert_eq!(step(&p, true), None);
    assert!(all > 5);
}
