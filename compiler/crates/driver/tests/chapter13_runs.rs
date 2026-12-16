//! Check each executable source fixture against its stated exit status
//! and empty stdout on both backends and both specialization policies.
//! A second compiler is not required to establish the expected behavior.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn runtime_workspaces_do_not_share_sources_or_cleanup() {
    let first = Workspace::new();
    first.write("main.prvb", "first");
    {
        let second = Workspace::new();
        second.write("main.prvb", "second");
        assert_ne!(first.0, second.0);
    }
    assert_eq!(
        std::fs::read_to_string(first.0.join("main.prvb")).unwrap(),
        "first"
    );
}

fn proverb(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_proverb"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn source_programs_meet_their_runtime_expectations() {
    let sources = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testkit/tests/source-runs");
    let scratch = &Workspace::new().0;
    let mut paths: Vec<PathBuf> = std::fs::read_dir(&sources)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "prvb"))
        .collect();
    paths.sort();
    // The programs are independent: several at a time, each with its own
    // directory. Every disagreement is collected, so one run reports all.
    let outcomes = proverb_resolve::in_parallel(paths.len(), 0, |i| run_one(&paths[i], scratch));
    let ran = outcomes.iter().filter(|o| o.is_some()).count();
    let failures: Vec<String> = outcomes.into_iter().flatten().flatten().collect();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    assert!(ran >= 92, "only {ran} programs ran");
}

/// Collect every disagreement. The generic identity fixture has a u64
/// return for the differential runner, outside the executable entry ABI.
fn run_one(path: &Path, scratch: &Path) -> Option<Vec<String>> {
    let text = std::fs::read_to_string(path).unwrap();
    if path.file_name().unwrap() == "generic-identity.prvb" {
        return None;
    }
    let name = path.file_stem().unwrap().to_string_lossy().to_string();
    let expected = text
        .lines()
        .find_map(|l| l.trim().strip_prefix("//~ exit "))
        .and_then(|n| n.trim().parse::<u8>().ok())
        .unwrap_or_else(|| panic!("{name} needs a valid //~ exit N expectation"));
    Some(run_source(&name, &text, expected, scratch))
}

#[test]
fn diverging_initializers_preserve_the_runtime_returns() {
    let scratch = &Workspace::new().0;
    let source = include_str!("../../elab/tests/generic-diverging-initializers.prvb");
    let failures = run_source("generic-diverging-initializers", source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

fn run_source(name: &str, text: &str, expected: u8, scratch: &Path) -> Vec<String> {
    run_files(name, &[("main.prvb", text)], expected, scratch)
}

fn run_files(name: &str, files: &[(&str, &str)], expected: u8, scratch: &Path) -> Vec<String> {
    let dir = scratch.join(name);
    std::fs::create_dir_all(&dir).unwrap();
    for (file, text) in files {
        std::fs::write(dir.join(file), text).unwrap();
    }
    let mut failures = Vec::new();
    // Dev builds go through shared bodies, release builds specialize.
    for (backend, profile) in [
        ("c", "dev"),
        ("cranelift", "dev"),
        ("c", "release"),
        ("cranelift", "release"),
    ] {
        let output = proverb(
            &dir,
            &[
                "run",
                "--profile",
                profile,
                "--loose",
                "--backend",
                backend,
                ".",
            ],
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        let at = format!("{name} ({backend} {profile})");
        if output.status.code() != Some(i32::from(expected))
            || !output.stdout.is_empty()
            || stderr.contains("error")
        {
            failures.push(format!(
                "{at}: exit {:?}, expected {expected}, stdout {:?}\n{stderr}",
                output.status.code(),
                String::from_utf8_lossy(&output.stdout),
            ));
        }
    }
    failures
}

/// A single file builds against the stored library, which must name std's
/// items as its resolution does (`std::range::Range`): a range loop in one
/// file runs.
#[test]
fn a_single_file_runs_a_range_loop() {
    let workspace = Workspace::new();
    workspace.write("count.prvb",
        "fn main() -> u32 {\n    let mut last: u32 = 0u32;\n    for i in 0u32..8u32 {\n        last = i;\n    }\n    last\n}\n",
    );
    for (backend, profile) in [("c", "dev"), ("cranelift", "release")] {
        let out = workspace.run(&[
            "run",
            "--profile",
            profile,
            "--backend",
            backend,
            "count.prvb",
        ]);
        assert_eq!(
            out.status.code(),
            Some(7),
            "{backend} {profile}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

/// These archived inputs predate the built-in spelling (logic.forms).
/// Leave their original bytes in the parity gate and exercise only the
/// reviewed substitutions here. In particular, preserve every contract.
#[test]
fn mutable_final_spelling_migrations() {
    let scratch = &Workspace::new().0;
    let mut count = 0;
    let mut failures = Vec::new();
    for line in include_str!("../../testkit/tests/parity/inputs.jsonl").lines() {
        let (id, stage, _, source) =
            serde_json::from_str::<(String, String, String, String)>(line).unwrap();
        let name = match id.as_str() {
            "258ea276931f1ec7efc5" => "loop-final",
            "2e18da66d86e0d90e3b9" => "linear-exchange",
            "4ce7c8c5667d46b1e706" => "erased-proof-input",
            "7b217df9526989e8aa81" => "reversed-arguments",
            "e501ea8c065a896a9102" => "entry-and-final",
            "ef3cde39fb41a72eafdc" => "final-snapshots",
            _ => continue,
        };
        assert_eq!(stage, "ok");
        let current = source.replace("final(", "final!(");
        assert_ne!(source, current);
        failures.extend(run_source(name, &current, 42, scratch));
        count += 1;
    }
    assert_eq!(count, 6);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// More archived programs in the superseded spelling `final(x)`, each a
/// write through an enum payload lent out by a `&mut` match, which states
/// `final!(p)` as a case on `p` (M1-202). Only `final(` is replaced, as for
/// M1-21; the originals stay in the frozen denominator.
#[test]
fn payload_final_spelling_migrations() {
    let scratch = &Workspace::new().0;
    let mut count = 0;
    let mut failures = Vec::new();
    for line in include_str!("../../testkit/tests/parity/inputs.jsonl").lines() {
        let (id, stage, _, source) =
            serde_json::from_str::<(String, String, String, String)>(line).unwrap();
        let name = match id.as_str() {
            "011a8eec926d4df6637e" => "accessor-yield-fact",
            "53714a597f02c5f9f36e" => "payload-binding-edit",
            "9d7f346f8c8939934610" => "inserted-before-yield",
            "afaf01cde26cf13f0ad2" => "retain-or-insert",
            "ff32200f7db8b32b83d5" => "replace-linear-ticket",
            _ => continue,
        };
        assert_eq!(stage, "ok");
        let current = source.replace("final(", "final!(");
        assert_ne!(source, current);
        failures.extend(run_source(name, &current, 42, scratch));
        count += 1;
    }
    assert_eq!(count, 5);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// The rest of the archived programs in the superseded spelling `final(x)`
/// whose current spelling runs unchanged otherwise (M1-611, as M1-21).
/// The originals stay in the frozen denominator, rejected as a call the
/// compiler cannot resolve.
#[test]
fn remaining_final_spelling_migrations() {
    let scratch = &Workspace::new().0;
    let mut count = 0;
    let mut failures = Vec::new();
    for line in include_str!("../../testkit/tests/parity/inputs.jsonl").lines() {
        let (id, stage, _, source) =
            serde_json::from_str::<(String, String, String, String)>(line).unwrap();
        let name = match id.as_str() {
            "6f91dd27247bb7cfb924" => "scalar-match-capture",
            "6fe75e24b72b852ec1e9" => "loop-mutable-finals",
            "9706a2aa5624fd30c6ab" => "accessor-yield-guarantee",
            // its proof argument also sees the state where it is written (M1-612)
            "b5c3f0b2e745edd54af5" => "proof-argument-before-write",
            _ => continue,
        };
        assert_eq!(stage, "ok");
        let current = source.replace("final(", "final!(");
        assert_ne!(source, current);
        failures.extend(run_source(name, &current, 42, scratch));
        count += 1;
    }
    assert_eq!(count, 4);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// 52df3f matches an owned linear enum with `Slot::Full(_) => unreachable(_)`
/// and no other binding, so the match leaves the value whole
/// (`values.match.move`) and it cannot go out of scope. Legacy dropped the
/// known payload-free variant. The migration binds the payload, so every arm
/// moves the value, and spells `final!` (M1-206, M1-21).
#[test]
fn refuted_payload_binding_migration() {
    let scratch = &Workspace::new().0;
    let id = "52df3fd10ae9b2ad149e";
    let original = frozen_source(id);
    let refuted = "Slot::Full(_) => unreachable(_)";
    assert!(original.contains(refuted));
    let migrated = original
        .replace(refuted, "Slot::Full(_payload) => unreachable(_)")
        .replace("final(", "final!(");
    let failures = run_source(id, &migrated, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// ccf78b's `choose` matches an owned `Parcel<T>` (`T: ?Discard`) by value
/// with `Parcel::Keep(_) => .. return p` beside a binding arm
/// `Parcel::Take(value)`. Some arm moves the value, so every arm that tests
/// inside it moves it and drops the unbound payload (`values.match.move`),
/// which a `?Discard` payload cannot be: P0311. Its `restore` assigns `p`
/// in an arm of `match p` (a `&mut`) whose pattern names `n`, and the named
/// borrow lasts the whole arm (`values.match.assign`): P0307. Legacy moved
/// only in binding arms and ended the borrow at its last use. The migration
/// rebuilds the kept variant from its binding and copies `n` out before
/// assigning (M1-140).
#[test]
fn mixed_value_match_migration() {
    let scratch = &Workspace::new().0;
    let id = "ccf78bde023d975a0255";
    let original = frozen_source(id);
    let kept =
        "Parcel::Keep(_) => { prove(42 === 42) by reflexive(42); prove(p === p); return p; },";
    let restore = "    match p {\n        Parcel::Take(n) => { p = Parcel::Keep(n); prove(n === n) by reflexive(n); prove(p === p); },\n        _ => {}\n    }";
    assert!(original.contains(kept) && original.contains(restore));
    let rebuilt = original.replace(
        kept,
        "Parcel::Keep(kept) => { prove(42 === 42) by reflexive(42); prove(kept === kept); return Parcel::Keep(kept); },",
    );
    let migrated = rebuilt.replace(
        restore,
        "    let mut taken = false;\n    let mut value = 0u32;\n    match p {\n        Parcel::Take(n) => { value = n; taken = true; },\n        _ => {}\n    }\n    if taken { p = Parcel::Keep(value); prove(value === value) by reflexive(value); prove(p === p); }",
    );
    for (name, text, expected) in [
        ("original", &original, "error[P0311]"),
        ("rebuilt", &rebuilt, "error[P0307]"),
    ] {
        let dir = scratch.join(format!("{id}-{name}"));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("main.prvb"), text).unwrap();
        let output = proverb(&dir, &["check", "--loose", "."]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{name}: {stderr}");
        assert_eq!(stderr.matches("error[").count(), 1, "{name}: {stderr}");
        assert!(stderr.contains(expected), "{name}: {stderr}");
    }
    let failures = run_source(id, &migrated, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// Frozen generic execution inputs recovered on Chapter 13, unchanged.
/// Their original tests expected 42 on every backend and profile.
#[test]
fn recovered_generic_execution_inputs_return_42() {
    let recovered = [
        "00cfc3beedaa1c20e34e", // known variant refutes the other arm, M1-200
        "14e61e8f1afc67230824", // likewise, through a returned value
        "0fd211c6065a7cb39987", // a nested linear match moves each level, M1-201
        "5cb87258da71c38596fd", // a nested linear match keeps the whole value for its fallback
        "5db4d12deae5aa3bb0c9", // a guarded linear match moves only at the winning arm
        "81bd57340c67d48caebf", // a failed guard keeps outer writes
        "bface17c567001d97e1a", // a winning arm mutates the payload its guard read
        "d624dd9d2c72ddd75ba0", // a generic guarded match runs only its own guard
        "364c72d82a506f3f254d", // a Copy enum matched by value is copied, M1-202 and M1-600
        "2ebb3829f6d9f874e116", // an accessor call does not hold a copied index, M1-601
        "61ac92ccb1378a8e4bfe", // a trait law called through a bound, M1-603
        "99cff356d57b716dca24", // likewise, its fact meets a call's requirement
        "6cb6cc1215386998dfcf", // an impl method renames its own type parameter, M1-604
        "f9a1bf19a9f05129f6de", // a match on a place through deref(), M1-203
        "c4475a0c6158dea82f2b", // likewise, through two fields
        "c1c1d0aeaba28dc6879e", // a logic match on an enum's snapshot, M1-204
        "632808454fd513df054d", // likewise, of a generic enum's snapshot
        "a581231fda30835c62b9", // likewise, reading a field of a payload's snapshot
        "46caf624e83c1815626c", // `return match` in a loop proves the gives per arm, M1-205
        "008a9d25a27b470aa88a", // a bound through deref() of a struct with an array, M1-207
        "15b4aa344a514deebb0a", // a member called at an associated type by its bound, M1-606
        "25fe375916b2e1fde4c4", // a join lists a lent alias written on one path, M1-607
        "6cde084eea37f4d741e5", // a tail `if` returns from each arm while an alias lends, M1-608
        "50b9d253b3cc4480cd3a", // a logic `if` proves by cases on its condition, M1-208
        "6bec697c02e5eef80d52", // `prove(P) by { .. }` in a body proves P by its block, M1-209
        "5ff4ba6882a6e595e688", // a proof statement in a logic fn is a fact for the rest, M1-210
        "3c014e65d26ea1dacde4", // a named arm on a generic enum proves its variant, M1-211
        "2519ba1eac8d133988ac", // likewise, in a loop over a shared generic enum
        "58861daf44c2a577c1a9", // a named guarded arm's proof outlives the move of its scrutinee, M1-213
        "d6607cc9adab7a3d8d9f", // likewise, a named fallback arm after a failed guard
        "b3bd41e7bbfdf38db422", // proof closures whose parameters take the binder types, M1-214
    ];
    let scratch = &Workspace::new().0;
    let mut failures = Vec::new();
    for line in include_str!("../../testkit/tests/parity/inputs.jsonl").lines() {
        let (id, stage, _, source) =
            serde_json::from_str::<(String, String, String, String)>(line).unwrap();
        if !recovered.contains(&id.as_str()) {
            continue;
        }
        assert_eq!(stage, "ok");
        failures.extend(run_source(&id, &source, 42, scratch));
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// The legacy path could not pass a nested linear payload on across a
/// failed guard, so this variant of its test was a rejection there.
/// Chapter 13 tests the value in place and moves it only when an arm wins
/// (M1-201), so the failed guard leaves `Ready(t)` for `finish(rest)`.
#[test]
fn a_failed_guard_passes_a_nested_linear_payload_on() {
    let scratch = &Workspace::new().0;
    let (id, stage, _, source) = include_str!("../../testkit/tests/parity/inputs.jsonl")
        .lines()
        .map(|line| serde_json::from_str::<(String, String, String, String)>(line).unwrap())
        .find(|(id, ..)| id == "c8811d249eb2f6e26112")
        .unwrap();
    assert_eq!(stage, "elab");
    let failures = run_source(&id, &source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn failed_guards_preserve_the_linear_enum_and_outer_effects() {
    let scratch = &Workspace::new().0;
    let source = include_str!("../../elab/tests/guarded-place-transfer.prvb");
    let failures = run_source("guarded-place-transfer", source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// The frozen ded4b4 input: a trusted declaration from `sensor.h`, called
/// by `main`. A trust declaration provides a contract; its header is
/// checked when the program is checked, and its executable code is the C
/// function of that name, found when linking (owner decision 5).
fn sensor_source() -> String {
    let (_, stage, _, text) = include_str!("../../testkit/tests/parity/inputs.jsonl")
        .lines()
        .map(|line| serde_json::from_str::<(String, String, String, String)>(line).unwrap())
        .find(|(id, ..)| id == "ded4b4e64d580d2e78a9")
        .unwrap();
    assert_eq!(stage, "elab");
    text
}

#[test]
fn a_missing_header_is_reported_at_its_import() {
    let scratch = &Workspace::new().0;
    std::fs::write(scratch.join("main.prvb"), sensor_source()).unwrap();
    let output = proverb(scratch, &["check", "--loose", "main.prvb"]);
    let error = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{error}");
    assert!(
        error.contains("error[P0908]: cannot read the C header `sensor.h`")
            && error.contains("main.prvb:2:13"),
        "{error}"
    );
}

#[test]
fn an_incompatible_header_is_reported_at_the_declaration() {
    let scratch = &Workspace::new().0;
    std::fs::write(scratch.join("main.prvb"), sensor_source()).unwrap();
    // `u32` is `uint32_t`, which is not C's `int`
    std::fs::write(scratch.join("sensor.h"), "int read_sensor(int n);\n").unwrap();
    let output = proverb(scratch, &["check", "--loose", "main.prvb"]);
    let error = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{error}");
    assert!(
        error.contains("error[P0909]: `read_sensor` does not have this prototype in `sensor.h`"),
        "{error}"
    );
    // the near miss: the same prototype in C's spelling
    std::fs::write(
        scratch.join("sensor.h"),
        "#include <stdint.h>\nuint32_t read_sensor(uint32_t n);\n",
    )
    .unwrap();
    let output = proverb(scratch, &["check", "--loose", "main.prvb"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// `std::ffi`'s C type names are checked by their C spelling
/// (`trust.import.types`): `long long` and `int64_t` are different C types
/// even where they have one size, and `Ptr<c_void>` is `void *`.
#[test]
fn c_type_names_are_checked_as_c_spells_them() {
    let scratch = &Workspace::new().0;
    let header = "long long scale(long long n);\nint count(void *p, char *s, unsigned long n);\n";
    std::fs::write(scratch.join("scale.h"), header).unwrap();
    let source = |n: &str| {
        format!(
            "use std::ffi::{{c_char, c_int, c_longlong, c_ulong, c_void}};\n\
             use \"scale.h\" {{\n\
             trusted \"test header\" fn scale(n: {n}) -> {n};\n\
             trusted \"test header\" fn count(p: Option<Ptr<c_void>>, s: Ptr<c_char>, n: c_ulong) -> c_int;\n\
             }}\nfn main() -> u32 {{ 42 }}\n"
        )
    };
    std::fs::write(scratch.join("main.prvb"), source("c_longlong")).unwrap();
    let output = proverb(scratch, &["check", "--loose", "main.prvb"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    // the near miss: `i64` is `int64_t`, which is `long` on the target
    std::fs::write(scratch.join("main.prvb"), source("i64")).unwrap();
    let output = proverb(scratch, &["check", "--loose", "main.prvb"]);
    let error = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{error}");
    assert!(
        error.contains("error[P0909]: `scale` does not have this prototype in `scale.h`"),
        "{error}"
    );
    assert!(!error.contains("`count`"), "{error}");
}

/// `c_char` and `c_long` are the target triple's: `char` is unsigned on
/// aarch64 Linux, and `long` is 32 bits on Windows. A header probe checks
/// that the C compiler agrees with the target.
#[test]
fn c_type_names_follow_the_target_triple() {
    let scratch = &Workspace::new().0;
    let char_u8 = "use std::ffi::c_char;\nfn a(c: c_char) -> u8 { c }\nfn main() -> u32 { 42 }\n";
    let long_i32 = "use std::ffi::c_long;\nfn b(l: c_long) -> i32 { l }\nfn main() -> u32 { 42 }\n";
    let probe = "use std::ffi::c_long;\nuse \"h.h\" {\ntrusted \"test header\" fn f(n: c_long) -> c_long;\n}\nfn main() -> u32 { 42 }\n";
    std::fs::write(scratch.join("h.h"), "long f(long n);\n").unwrap();
    let check = |source: &str, triple: &str| {
        std::fs::write(scratch.join("main.prvb"), source).unwrap();
        let output = proverb(
            scratch,
            &["check", "--loose", "--target", triple, "main.prvb"],
        );
        (
            output.status.success(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    };
    let linux = "x86_64-unknown-linux-gnu";
    let arm = "aarch64-unknown-linux-gnu";
    let windows = "x86_64-pc-windows-msvc";
    for (source, triple, accepted) in [
        (char_u8, linux, false),
        (char_u8, arm, true),
        (char_u8, windows, false),
        (long_i32, linux, false),
        (long_i32, arm, false),
        (long_i32, windows, true),
    ] {
        let (ok, error) = check(source, triple);
        assert_eq!(ok, accepted, "{triple}\n{source}\n{error}");
    }
    let (ok, error) = check(probe, linux);
    assert!(ok, "{error}");
    // the host's C compiler is not a Windows one
    let (ok, error) = check(probe, windows);
    assert!(!ok);
    assert!(
        error.contains("error[P0909]: the target's C compiler does not agree with the target"),
        "{error}"
    );
    let (ok, error) = check(char_u8, "mips-unknown-linux-gnu");
    assert!(!ok);
    assert!(
        error.contains("the target architecture `mips` is not supported"),
        "{error}"
    );
}

#[test]
fn a_valid_header_without_a_definition_fails_to_link() {
    let scratch = &Workspace::new().0;
    std::fs::write(scratch.join("main.prvb"), sensor_source()).unwrap();
    std::fs::write(
        scratch.join("sensor.h"),
        "#include <stdint.h>\nuint32_t read_sensor(uint32_t n);\n",
    )
    .unwrap();
    for backend in ["c", "cranelift"] {
        let output = proverb(
            scratch,
            &["build", "--loose", "--backend", backend, "main.prvb"],
        );
        let error = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{backend}: {error}");
        assert!(
            error.contains("P0903")
                && error.contains("linking failed")
                && error.contains("read_sensor"),
            "{backend}: {error}"
        );
    }
}

#[test]
fn a_header_function_the_c_library_defines_runs() {
    let scratch = &Workspace::new().0;
    let source = "use \"stdlib.h\" {\n    trusted \"C standard: abs of a value above INT_MIN\" fn abs(n: i32) -> i32;\n}\n\
        fn main() -> u32 { if abs(0 - 42) == 42 { 42 } else { 1 } }\n";
    let failures = run_source("header-bound", source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn a_returned_deed_needs_evidence_for_its_updated_stake() {
    let scratch = &Workspace::new().0;
    let (_, stage, _, source) = include_str!("../../testkit/tests/parity/inputs.jsonl")
        .lines()
        .map(|line| serde_json::from_str::<(String, String, String, String)>(line).unwrap())
        .find(|(id, ..)| id == "ac78a35ce8db834639b8")
        .unwrap();
    assert_eq!(stage, "ok");
    let failures = run_source("updated-stake", &source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));

    // The runtime entry is unchanged. The unused generic helper must still
    // justify the returned stake, even though its proof will erase.
    let wrong = source.replace("(revised, proof)", "(revised, left_valid)");
    assert_ne!(wrong, source);
    let dir = scratch.join("stale-stake");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.prvb"), wrong).unwrap();
    let output = proverb(&dir, &["check", "--loose", "."]);
    let error = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{error}");
    assert!(
        error.contains("P0312") && error.contains("through_operations"),
        "{error}"
    );
}

#[test]
fn computation_uses_scoped_rewrites_and_checks_disjunctions() {
    let source = include_str!("../../resolve/tests/ui/proof-procedure/app/main.prvb");
    let scratch = &Workspace::new().0;
    let failures = run_source("proof-procedure", source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));

    // Keep the executable and its result identical for the first three.
    // Each unused definition must be checked before any proof is erased.
    for (name, before, after) in [
        (
            "opaque",
            "rewrite identity(n) => n using prove!(identity(n) === unfold!(identity(n)));",
            "",
        ),
        ("false-alternatives", "2 <= 3", "4 <= 3"),
        ("local-proof", "by (compute)", "by compute"),
        ("false-sum", "2 + 5 === 7", "2 + 5 === 8"),
    ] {
        let wrong = source.replace(before, after);
        assert_ne!(wrong, source);
        let dir = scratch.join(name);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("main.prvb"), wrong).unwrap();
        let output = proverb(&dir, &["check", "--loose", "main.prvb"]);
        let error = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{name}: {error}");
        assert!(
            error.contains("P0312") && error.contains("by compute"),
            "{name}: {error}"
        );
    }
}

#[test]
fn dependent_permission_results_erase_after_checking() {
    let source = include_str!("../../elab/tests/deed-call-tuples.prvb");
    let scratch = &Workspace::new().0;
    let failures = run_source("deed-call-tuples", source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// Run exactly the bytes measured by source_parity, including inputs
/// later confirmed executable despite their frozen rejection stage.
fn frozen_source(id: &str) -> String {
    include_str!("../../testkit/tests/parity/inputs.jsonl")
        .lines()
        .map(|line| serde_json::from_str::<[String; 4]>(line).unwrap())
        .find(|input| input[0] == id)
        .unwrap_or_else(|| panic!("missing parity source {id}"))[3]
        .clone()
}

#[test]
fn nested_shared_reads_preserve_their_capture() {
    let source = frozen_source("f9834fdf1d24c7b50d8a");
    let scratch = &Workspace::new().0;
    let failures = run_source("captured", &source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));

    for (name, before, after) in [
        ("view", "&r.deref()", "&unrelated.deref()"),
        ("wrapped", "model!(n)", "model!(unrelated)"),
    ] {
        let wrong = source.replace(before, after);
        assert_ne!(wrong, source);
        let dir = scratch.join(name);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("main.prvb"), wrong).unwrap();
        let output = proverb(&dir, &["check", "--loose", "main.prvb"]);
        let error = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{name}: {error}");
        assert!(error.contains("P0312"), "{name}: {error}");
    }
}

#[test]
fn explicit_mutable_deed_reserves_the_correct_input() {
    let source = frozen_source("b35db691c8067b502096");
    let scratch = &Workspace::new().0;
    let failures = run_source("explicit-mutable", &source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn runtime_deeds_survive_calls_and_control_flow() {
    let scratch = &Workspace::new().0;
    for id in [
        "026ddb5b5d1612f85e5d",
        "1f6d2846c3d147461526",
        "5176631f04efb37c4bc8",
        "f434292d299fb7c4300d",
        "f88623db13ad6f449237",
        "7865d04f4af8af5e4ea5",
        "87da51788bd988973f5e",
        "a0546f25c1a94231ee2e",
        "baf26df80916594e4be6",
        "f6b20a49ca4b4355e2a1",
        "8e9ce8acd9c21b5142e1",
        "82c5a321d6b7fad24333",
        "e24d83f432ed3952bc1a",
        "eef69f4ba9e0e30007c5",
        "8d6aca9fed13e40f6f7a",
        "dd4c2f1117d952dae040",
        "e5a029e7df72e0a38eb1",
        "cff0bebefb777738499b",
    ] {
        let failures = run_source(id, &frozen_source(id), 42, scratch);
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    }
}

#[test]
fn an_erased_deed_result_preserves_the_callers_mutation() {
    let source = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-runtime-return.prvb"),
    );
    let scratch = &Workspace::new().0;
    let failures = run_source("deed-result", &source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn mixed_results_return_only_the_data_at_runtime() {
    let scratch = &Workspace::new().0;
    let reversed = frozen_source("456a10720f7dcc0f5c5d")
        .replace(
            "(answer: u32, back: Deed<R>(k, R::empty()))",
            "(back: Deed<R>(k, R::empty()), answer: u32)",
        )
        .replace("(data, carried)", "(carried, data)")
        .replace("(answer, carried)", "(carried, answer)");
    assert!(reversed.contains("(carried, answer)"));
    for (name, source) in [
        ("permission-first", reversed.as_str()),
        (
            "proof-first",
            include_str!("../../elab/tests/proof-first-result.prvb"),
        ),
        (
            "dependent",
            include_str!("../../elab/tests/dependent-result.prvb"),
        ),
    ] {
        let failures = run_source(name, source, 42, scratch);
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    }
    for id in [
        "34d0ccb55dae2077e23f",
        "456a10720f7dcc0f5c5d",
        "7a6aa2265fcce5e35f1d",
        "9a9c8f0625623cb2d6f5",
        "9e55e6e8999edd35a7e7",
        "af50eb375dab47c07981",
        "d4a00aac5471220766ea",
        "dbdbce78d39c776317c7",
        "eb62031dd8dc04e4fa15",
    ] {
        let failures = run_source(id, &frozen_source(id), 42, scratch);
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    }
}

#[test]
fn shared_deed_fields_leave_the_record_owned() {
    // d2ffff with explicit Abort authority at both call boundaries.
    let source = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/borrowed-deed-field.prvb"),
    );
    let scratch = &Workspace::new().0;
    let failures = run_source("borrowed-deed", &source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// The max programs prove each branch's result reflexive by calling the
/// bound's law, as the migration ledger records: search does not try a
/// trait's proof members (logic.hole). The frozen inputs stay gaps; this
/// runs only the reviewed substitution (M1-603).
#[test]
fn max_migrations_call_the_reflexivity_law() {
    let scratch = &Workspace::new().0;
    let mut failures = Vec::new();
    for id in [
        "4d45a71ef2724f757295",
        "800adab2c6d3c31c6d46",
        "d3e14d4a7b11496e74fe",
    ] {
        let original = frozen_source(id);
        let migrated = original.replace(
            "{ b } else { a }",
            "{ let law = T::refl(b); b } else { let law = T::refl(a); a }",
        );
        assert_ne!(migrated, original);
        failures.extend(run_source(id, &migrated, 42, scratch));
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn bool_comparison_migration_branches_on_the_left_operand() {
    // M1-605: `a < b` on bool states `r = !a && b`, and search splits on one
    // atom only, so the original cannot prove `b` from `r`. The migration
    // writes the comparison as a branch (owner choice, 12-15).
    let scratch = &Workspace::new().0;
    let id = "fd24aec09a206db3e052";
    let original = frozen_source(id);
    let comparison = "unfold!(before(a,b)));\n    a < b";
    assert!(original.contains(comparison));
    let migrated = original.replace(
        comparison,
        "unfold!(before(a,b)));\n    if a { false } else { b }",
    );
    let failures = run_source(id, &migrated, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn generic_assertions_require_an_explicit_abort_grant() {
    let scratch = &Workspace::new().0;
    for (id, source) in [
        (
            "33a9395f0cb26e5f774a",
            include_str!("migrations/self-member.prvb"),
        ),
        (
            "9395785dac07998f25d1",
            include_str!("migrations/normalized-bounds.prvb"),
        ),
        (
            "d19e482ac8f8a418319e",
            include_str!("migrations/abstract-model.prvb"),
        ),
    ] {
        // The executable is a separate checked-in migration. Compare back
        // to the frozen input so the assertion and its operands cannot drift.
        let original = frozen_source(id);
        let without_grant = source
            .strip_prefix("use std::perm::Abort;\n")
            .unwrap()
            .replacen("fn main() -> u32 needs(Abort)", "fn main() -> u32", 1);
        assert!(
            without_grant
                .split_whitespace()
                .eq(original.split_whitespace()),
            "{id}"
        );
        let failures = run_source(id, source, 42, scratch);
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    }
}

#[test]
fn generic_associated_results_use_the_selected_drop() {
    let scratch = &Workspace::new().0;
    let source = concat!(
        include_str!("../../../../litmus/values-drop/drop-wraps-linear.accept.prvb"),
        r#"
trait Family { type Out; fn make() -> Self::Out; }
impl Family for () {
    type Out = AutoTicket;
    fn make() -> AutoTicket { AutoTicket { t: Ticket { id: 7 } } }
}
impl Family for bool {
    type Out = u32;
    fn make() -> u32 { 7 }
}
fn consume<T: Family>() -> u32 { let _unused = T::make(); 42 }
fn main() -> u32 { let _ = consume<bool>(); consume<()>() }
"#,
    );
    let failures = run_source("associated-drop", source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn named_logical_functions_erase_across_files() {
    let id = "2d04a222d09d634aacf3";
    let defs = include_str!("migrations/logic/definitions.prvb");
    let client = include_str!("migrations/logic/client.prvb");
    let original = frozen_source(id);
    let (before, after) = original
        .split_once("\n// file: logic/client.prvb\n")
        .unwrap();
    assert_eq!(
        defs,
        before
            .strip_prefix("// file: logic/definitions.prvb\n")
            .unwrap()
    );
    let without_grant = client
        .strip_prefix("use std::perm::Abort;\n")
        .unwrap()
        .replacen("fn main() -> u32 needs(Abort)", "fn main() -> u32", 1);
    assert_eq!(without_grant, after);
    let files = [("definitions.prvb", defs), ("client.prvb", client)];
    let scratch = &Workspace::new().0;
    let failures = run_files(id, &files, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn erased_step_proofs_preserve_permissions_and_runtime_results() {
    let scratch = &Workspace::new().0;
    for id in [
        "685d1d3f1097871e4a49",
        "afd8a6a0018e6e731811",
        "6f914a0a597b233f8196",
        "ac011ade0b87ca7d2912",
        "9879e9c709e4a0625266",
        "ad01358b197693196665",
        "da23a25a24c4de5a1837",
    ] {
        let failures = run_source(id, &frozen_source(id), 42, scratch);
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    }
}

#[test]
fn logical_deed_wrappers_transfer_their_ownership_before_erasure() {
    let scratch = &Workspace::new().0;
    for id in [
        "0a03c6439eba01bcfe04",
        "a4bb3f83ea8c8ccc3b08",
        "f0524f0938a94acf0c51",
        "57052df55688d9bc976e",
    ] {
        let failures = run_source(id, &frozen_source(id), 42, scratch);
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    }
}

#[test]
fn indexed_deed_records_erase_after_checked_moves_and_borrows() {
    let scratch = &Workspace::new().0;
    for id in [
        "1c3e414121d7b1d41178",
        "658c009df9826864ab95",
        "ec876f072b76b17504f4",
        "00c632e62fd81aadd095",
        "387c5d091c1763f16c00",
    ] {
        let failures = run_source(id, &frozen_source(id), 42, scratch);
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    }
}
