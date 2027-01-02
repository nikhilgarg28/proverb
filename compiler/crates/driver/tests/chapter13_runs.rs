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
        .env("PROVERB_CACHE_DIR", dir.join(".cache"))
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
    assert!(ran >= 96, "only {ran} programs ran");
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
fn byte_string_places_keep_length_zeroes_and_non_utf8_bytes() {
    let scratch = &Workspace::new().0;
    let source = r#"fn count(b: &[u8]) -> usize { b.len() }
fn same(b: &[u8]) -> bool {
    b.len() == 6 && b[0] == b'a' && b[1] == 0 && b[2] == 255 &&
        b[3] == 128 && b[4] == b'\n' && b[5] == b'"'
}
fn main() -> u32 {
    if count(b"") != 0 || count(b"abc") != 3 { return 1; }
    if !same(b"a\0\xFF\x80\n\"") { return 2; }
    if count(b"a") != 1 || "a".len() != 1 { return 3; }
    if "é".len() != 2 { return 4; }
    42
}
"#;
    let failures = run_source("byte-string", source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn checked_add_returns_exact_sums_and_rejects_overflow() {
    let scratch = &Workspace::new().0;
    let source = r#"fn main() -> u32 {
    if 3usize.checked_add(4) != Some(7usize) { return 1; }
    if 254u8.checked_add(1) != Some(255u8) { return 2; }
    if 255u8.checked_add(1) != None { return 3; }
    if 127i8.checked_add(1) != None { return 4; }
    if (-128i8).checked_add(-1) != None { return 5; }
    if (-128i8).checked_add(1) != Some(-127i8) { return 6; }
    let max = usize::MAX;
    if max.checked_add(1) != None { return 7; }
    if max.checked_add(0) != Some(max) { return 8; }
    42
}
"#;
    let failures = run_source("checked-add", source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn repeated_array_specialized_to_zero_still_evaluates_its_initializer_once() {
    let scratch = &Workspace::new().0;
    let source = r#"fn init(calls: &mut u32) -> u8 {
    calls = calls.wrapping_add(1);
    21
}

fn fill<const N: usize>(calls: &mut u32) -> [u8; N] {
    [init(&mut calls); N]
}

fn main() -> u32 {
    let mut calls = 0u32;
    let empty = fill<0>(&mut calls);
    if empty.len() != 0 || calls != 1 { return 1; }
    let pair = fill<2>(&mut calls);
    if calls != 2 { return 2; }
    (pair[0] as u32).wrapping_add(pair[1] as u32)
}
"#;
    let failures = run_source("empty-repeat", source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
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
    let src = dir.join("src");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(dir.join("Proverb.toml"), "[package]\nname = \"fixture\"\n").unwrap();
    for (file, text) in files {
        std::fs::write(src.join(file), text).unwrap();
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
            &["run", "--profile", profile, "--backend", backend, "."],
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
/// Keep that spelling in `tests/frozen` and exercise only the
/// reviewed substitutions here. In particular, preserve every contract.
#[test]
fn mutable_final_spelling_migrations() {
    let scratch = &Workspace::new().0;
    let mut count = 0;
    let mut failures = Vec::new();
    for (id, source) in frozen_sources() {
        let name = match id.as_str() {
            "258ea276931f1ec7efc5" => "loop-final",
            "2e18da66d86e0d90e3b9" => "linear-exchange",
            "4ce7c8c5667d46b1e706" => "erased-proof-input",
            "7b217df9526989e8aa81" => "reversed-arguments",
            "e501ea8c065a896a9102" => "entry-and-final",
            "ef3cde39fb41a72eafdc" => "final-snapshots",
            _ => continue,
        };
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
/// M1-21; the originals keep `final(` in `tests/frozen`.
#[test]
fn payload_final_spelling_migrations() {
    let scratch = &Workspace::new().0;
    let mut count = 0;
    let mut failures = Vec::new();
    for (id, source) in frozen_sources() {
        let name = match id.as_str() {
            "011a8eec926d4df6637e" => "accessor-yield-fact",
            "53714a597f02c5f9f36e" => "payload-binding-edit",
            "9d7f346f8c8939934610" => "inserted-before-yield",
            "afaf01cde26cf13f0ad2" => "retain-or-insert",
            "ff32200f7db8b32b83d5" => "replace-linear-ticket",
            _ => continue,
        };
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
/// The originals keep `final(` in `tests/frozen`.
#[test]
fn remaining_final_spelling_migrations() {
    let scratch = &Workspace::new().0;
    let mut count = 0;
    let mut failures = Vec::new();
    for (id, source) in frozen_sources() {
        let name = match id.as_str() {
            "6f91dd27247bb7cfb924" => "scalar-match-capture",
            "6fe75e24b72b852ec1e9" => "loop-mutable-finals",
            "9706a2aa5624fd30c6ab" => "accessor-yield-guarantee",
            // its proof argument also sees the state where it is written (M1-612)
            "b5c3f0b2e745edd54af5" => "proof-argument-before-write",
            _ => continue,
        };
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
        let output = proverb(&dir, &["check", "main.prvb"]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{name}: {stderr}");
        assert_eq!(stderr.matches("error[").count(), 1, "{name}: {stderr}");
        assert!(stderr.contains(expected), "{name}: {stderr}");
    }
    let failures = run_source(id, &migrated, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// Frozen generic execution inputs recovered on Chapter 13.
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
        "c1c1d0aeaba28dc6879e", // a logic match on an enum's snapshot, M1-204
        "632808454fd513df054d", // likewise, of a generic enum's snapshot
        "a581231fda30835c62b9", // likewise, reading a field of a payload's snapshot
        "46caf624e83c1815626c", // `return match` in a loop proves the gives per arm, M1-205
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
        "f6e4737d72a6e627f21d", // std's congr and subst over struct models, M1-212
    ];
    let scratch = &Workspace::new().0;
    let mut failures = Vec::new();
    for (id, source) in frozen_sources() {
        if !recovered.contains(&id.as_str()) {
            continue;
        }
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
    let id = "c8811d249eb2f6e26112";
    let source = frozen_source(id);
    let failures = run_source(id, &source, 42, scratch);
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
    frozen_source("ded4b4e64d580d2e78a9")
}

#[test]
fn a_missing_header_is_reported_at_its_import() {
    let scratch = &Workspace::new().0;
    std::fs::write(scratch.join("main.prvb"), sensor_source()).unwrap();
    let output = proverb(scratch, &["check", "main.prvb"]);
    let error = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{error}");
    assert!(
        error.contains("error[P0908]: cannot read the C header `sensor.h`")
            && error.contains("main.prvb:2:18"),
        "{error}"
    );
}

#[test]
fn an_incompatible_header_is_reported_at_the_declaration() {
    let scratch = &Workspace::new().0;
    std::fs::write(scratch.join("main.prvb"), sensor_source()).unwrap();
    // `u32` is `uint32_t`, which is not C's `int`
    std::fs::write(scratch.join("sensor.h"), "int read_sensor(int n);\n").unwrap();
    let output = proverb(scratch, &["check", "main.prvb"]);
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
    let output = proverb(scratch, &["check", "main.prvb"]);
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
             import c \"scale.h\" {{\n\
             trusted \"test header\" fn scale(n: {n}) -> {n};\n\
             trusted \"test header\" fn count(p: Option<Ptr<c_void>>, s: Ptr<c_char>, n: c_ulong) -> c_int;\n\
             }}\nfn main() -> u32 {{ 42 }}\n"
        )
    };
    std::fs::write(scratch.join("main.prvb"), source("c_longlong")).unwrap();
    let output = proverb(scratch, &["check", "main.prvb"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    // the near miss: `i64` is `int64_t`, which is `long` but on macOS
    if cfg!(target_os = "macos") {
        return;
    }
    std::fs::write(scratch.join("main.prvb"), source("i64")).unwrap();
    let output = proverb(scratch, &["check", "main.prvb"]);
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
    let probe = "use std::ffi::c_long;\nimport c \"h.h\" {\ntrusted \"test header\" fn f(n: c_long) -> c_long;\n}\nfn main() -> u32 { 42 }\n";
    std::fs::write(scratch.join("h.h"), "long f(long n);\n").unwrap();
    let check = |source: &str, triple: &str| {
        std::fs::write(scratch.join("main.prvb"), source).unwrap();
        let output = proverb(scratch, &["check", "--target", triple, "main.prvb"]);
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
    // GCC, unlike clang, builds for the host alone
    let host = match cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        true => arm,
        false => linux,
    };
    let (ok, error) = check(probe, host);
    assert!(ok, "{error}");
    // the host's C compiler is not a Windows one
    let (ok, error) = check(probe, windows);
    assert!(!ok);
    assert!(
        error.contains("error[P0909]: the target's C compiler does not agree with the target"),
        "{error}"
    );
    // rustc knows it, but its pointers have 16 bits
    let (ok, error) = check(char_u8, "msp430-none-elf");
    assert!(!ok);
    assert!(
        error.contains("Proverb does not know the target `msp430-none-elf`"),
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
        let output = proverb(scratch, &["build", "--backend", backend, "main.prvb"]);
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
    let source = "import c \"stdlib.h\" {\n    trusted \"C standard: abs of a value above INT_MIN\" fn abs(n: i32) -> i32;\n}\n\
        fn main() -> u32 { if abs(0 - 42) == 42 { 42 } else { 1 } }\n";
    let failures = run_source("header-bound", source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn computation_opens_named_functions_and_checks_disjunctions() {
    let source = include_str!("../../resolve/tests/ui/proof-procedure/app/main.prvb");
    let scratch = &Workspace::new().0;
    let failures = run_source("proof-procedure", source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));

    // Keep the executable and its result identical for the first three.
    // Each unused definition must be checked before any proof is erased.
    for (name, before, after, unproved) in [
        (
            "opaque",
            "g.open(names!(identity)).compute()",
            "g.compute()",
            "`compute` could not prove `identity(n) === n`",
        ),
        ("false-alternatives", "2 <= 3", "4 <= 3", " by compute\n"),
        ("local-proof", "by given", "by compute", " by compute\n"),
        ("false-sum", "2 + 5 === 7", "2 + 5 === 8", " by compute\n"),
    ] {
        let wrong = source.replace(before, after);
        assert_ne!(wrong, source);
        let dir = scratch.join(name);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("main.prvb"), wrong).unwrap();
        let output = proverb(&dir, &["check", "main.prvb"]);
        let error = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{name}: {error}");
        assert!(
            error.contains("error[P0312]: ") && error.contains(unproved),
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

/// The frozen legacy corpus programs these tests run, one file per input
/// id in `tests/frozen` (their litmus copies may be migrated). They are as
/// captured, but for the proofs that used `rewrite`, which now use
/// strategies (RFC 0120).
fn frozen_source(id: &str) -> String {
    let path = format!("{}/tests/frozen/{id}.prvb", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
}

/// Every frozen program in `tests/frozen`, with its id.
fn frozen_sources() -> impl Iterator<Item = (String, String)> {
    let dir = format!("{}/tests/frozen", env!("CARGO_MANIFEST_DIR"));
    let mut ids: Vec<String> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{dir}: {e}"))
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .filter_map(|name| name.strip_suffix(".prvb").map(str::to_owned))
        .collect();
    ids.sort();
    ids.into_iter().map(|id| {
        let source = frozen_source(&id);
        (id, source)
    })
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
    for (name, source) in [
        (
            "proof-first",
            include_str!("../../elab/tests/proof-first-result.prvb"),
        ),
        (
            "dependent",
            include_str!("../../elab/tests/dependent-result.prvb"),
        ),
        (
            "unnamed-proof",
            include_str!("../../elab/tests/unnamed-proof-result.prvb"),
        ),
        (
            "final",
            include_str!("../../elab/tests/final-in-result.prvb"),
        ),
        (
            "entries-leave-blocks",
            include_str!("../../elab/tests/entries-leave-blocks.prvb"),
        ),
        (
            "pointer-contracts",
            include_str!("../../elab/tests/pointer-contracts.prvb"),
        ),
        (
            "pointer-proofs",
            include_str!("../../elab/tests/pointer-proofs.prvb"),
        ),
        (
            "proofs-named-after-branches",
            include_str!("../../elab/tests/proofs-named-after-branches.prvb"),
        ),
    ] {
        let failures = run_source(name, source, 42, scratch);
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

/// `#` passes what an argument may be: a field, or the value of a call.
#[test]
fn written_entries_are_ordinary_arguments() {
    let scratch = &Workspace::new().0;
    let source = include_str!("../../elab/tests/written-entries.prvb");
    let failures = run_source("written-entries", source, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    for (body, code) in [
        (
            "fn twice(p: Pair) -> u32 { take(1) # (p.a) | take(1) # (p.a) }",
            "P0310",
        ),
        (
            "fn lent(mut p: Pair) -> u32 { over(&p.a) # (&mut p.a) }",
            "P0307",
        ),
        ("fn kept(p: &Pair) -> u32 { take(1) # (p.a) }", "P0308"),
        (
            "fn held(mut a: Abort) -> u32 { let h = &mut a; over(&a) # (&mut h) }",
            "P0307",
        ),
        (
            "fn fixed_twice<n: Nat>(x: u32) -> u32 needs(h: @(x === n)) { at(x) # (_, _) }",
            "P0300",
        ),
    ] {
        let over = "fn over(_a: &Abort) -> u32 needs(&mut Abort) { 1 }";
        let rejected = format!("{source}\n{over}\n{body}\n");
        let failures = run_source("written-entries-rejected", &rejected, 42, scratch);
        assert!(
            !failures.is_empty() && failures.iter().all(|f| f.contains(code)),
            "{body}: {}",
            failures.join("\n\n")
        );
    }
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

/// `a < b` on bool states `r = !a && b`, from which each side of the
/// result's guarantee is proved with `before` opened (M1-605).
#[test]
fn a_bool_comparison_proves_its_opened_order() {
    let scratch = &Workspace::new().0;
    let id = "fd24aec09a206db3e052";
    let failures = run_source(id, &frozen_source(id), 42, scratch);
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

/// Each call prints a star if it consumes a value, a tag for each drop,
/// and a dot at the first statement after the outer join.
#[test]
fn nested_conditionals_drop_each_value_once_on_every_path() {
    let workspace = Workspace::new();
    workspace.write(
        "main.prvb",
        r#"import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }

struct R { tag: i32 }
impl Drop for R {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {
        let _ = putchar(self.tag);
    }
}
fn eat(_r: R) { let _ = putchar(42i32); }

fn choose(i: u32, a: R, b: R, c: R, d: R) {
    if i == 0 { eat(a); } else {
        if i == 1 { eat(b); } else {
            if i == 2 { eat(c); } else {
                if i == 3 { eat(d); } else {}
            }
        }
    }
    let _ = putchar(46i32);
}
fn main() -> u32 {
    let mut i = 0u32;
    while i < 5 {
        choose(i, R { tag: 65i32 }, R { tag: 66i32 }, R { tag: 67i32 }, R { tag: 68i32 });
        i += 1;
    }
    0
}
"#,
    );
    for profile in ["dev", "release"] {
        let out = workspace.run(&["run", "--backend", "c", "--profile", profile, "main.prvb"]);
        assert!(
            out.status.success(),
            "{profile}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let mut calls = out.stdout.split(|&byte| byte == b'.');
        for tag in b"ABCD" {
            let call = calls.next().unwrap();
            assert!(call.starts_with(&[b'*', *tag]), "{profile}: {call:?}");
            let mut drops = call[1..].to_vec();
            drops.sort_unstable();
            assert_eq!(drops, b"ABCD", "{profile}");
        }
        let mut none_consumed = calls.next().unwrap().to_vec();
        none_consumed.sort_unstable();
        assert_eq!(none_consumed, b"ABCD", "{profile}");
        assert_eq!(calls.next(), Some(&[][..]));
        assert_eq!(calls.next(), None);
    }
}

#[test]
fn pattern_bindings_drop_before_outer_values_at_joins() {
    let workspace = Workspace::new();
    workspace.write(
        "main.prvb",
        r#"import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }

struct R { tag: i32 }
impl Drop for R {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {
        let _ = putchar(self.tag);
    }
}
fn eat(_r: R) {}
fn test(_r: R) -> bool { false }

use std::perm::Fungible;
#[derive(Phantom, Fungible)]
pub struct Key { _seal: () }

struct G { tag: i32 }
impl Drop for G {
    type Needs = ();
    type NeedsMut = ();
    type Gives = Key;
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {
        let _ = putchar(self.tag);
        let _k = Key { _seal: () };
    }
}
fn eat_giving(_r: G) gives(Key) {}
fn test_giving(_r: G) -> bool gives(Key) { false }

fn by_match(o: Option<R>, r: R) {
    match o { Some(_q) => {} None => { eat(r); } }
}
fn by_let(o: Option<R>, r: R) {
    if let Some(_q) = o {} else { eat(r); }
}
fn by_chain(o: Option<R>, r: R, pass: bool) {
    if let Some(_q) = o && pass && test(r) {} else { let _ = putchar(46i32); }
}
fn nested(o: Option<R>, p: Option<R>, r: R) {
    match o {
        Some(_q) => { if let Some(_s) = p {} else { eat(r); } }
        None => { eat(r); }
    }
}
fn giving_match(o: Option<R>, r: G) {
    match o { Some(_q) => {} None => { eat_giving(r); } }
}
fn giving_let(o: Option<R>, r: G) {
    if let Some(_q) = o {} else { eat_giving(r); }
}
fn giving_chain(o: Option<R>, r: G, pass: bool) {
    if let Some(_q) = o && pass && test_giving(r) {} else { let _ = putchar(46i32); }
}
fn main() -> u32 {
    by_match(Some(R { tag: 81i32 }), R { tag: 82i32 });
    by_let(Some(R { tag: 81i32 }), R { tag: 82i32 });
    by_chain(Some(R { tag: 81i32 }), R { tag: 82i32 }, false);
    by_chain(Some(R { tag: 81i32 }), R { tag: 82i32 }, true);
    nested(Some(R { tag: 81i32 }), Some(R { tag: 83i32 }), R { tag: 82i32 });
    giving_match(Some(R { tag: 81i32 }), G { tag: 82i32 });
    giving_let(Some(R { tag: 81i32 }), G { tag: 82i32 });
    giving_chain(Some(R { tag: 81i32 }), G { tag: 82i32 }, false);
    giving_chain(Some(R { tag: 81i32 }), G { tag: 82i32 }, true);
    0
}
"#,
    );
    for profile in ["dev", "release"] {
        let out = workspace.run(&["run", "--backend", "c", "--profile", profile, "main.prvb"]);
        assert!(
            out.status.success(),
            "{profile}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        // A failed link drops Q before R unless test already consumed R.
        // The inner join drops S then R while Q lives until the outer join.
        // Both failures reach else without the Key, whether the join
        // or test_giving dropped G.
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            concat!("QRQRQR.RQ.SRQ", "QRQRQR.RQ."),
            "{profile}"
        );
    }
}

/// The drops of a `using` block's locals come before anything that ends the
/// block, a local holding a second permission of the period included.
#[test]
fn locals_of_a_using_block_are_dropped_before_it_ends() {
    let cases = [
        (
            r#"import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }
use std::lifetime::{During, Period, Lifetime, Alive, Ref, RefMut, Scope};
use std::logical::ModelOf;
use std::marker::{Copy, Logical};
use std::perm::Fungible;
#[derive(Logical, Copy)]
pub struct Session { id: Nat }

pub struct Open<s: Session> { _seal: () }
impl<s: Session> Fungible for Open<s> { fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ } }
impl<s: Session> Drop for Open<s> { type Needs = (); type NeedsMut = (); type Gives = ();
  fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = putchar(33i32); } }
impl Period for Session {
    type Held<s: Session> = Open<s>;
    logic fn over(s: Session) -> Prop { s === s }
    fn begin() -> (s: Session) gives(Open<s>) {
        let _ = putchar(98i32);
        let o: Open<{ Session { id: 0 } }> = Open { _seal: () };
        (Session { id: 0 }) # (o)
    }
    fn end<s: Session>() needs(o: Open<s>) gives(@(s === s)) { let _ = putchar(101i32);  }
}
pub struct Table { rows: u32 }
impl During for Table {
    type Key = Session;
    type Inside<s: Session> = u32;
    logic fn entered<s: Session>(t: ModelOf<Self>, x: ModelOf<u32>) -> Prop { x === t.rows }
    fn enter<s: Session>(&self) -> (x: u32) needs(&Open<s>) gives(@(x === self.rows)) { let _ = putchar(110i32); self.rows }
    fn exit<s: Session>(&self) needs(@(<Session as Period>::over(s))) { let _ = putchar(120i32); }
}
struct R { tag: i32 }
impl Drop for R { type Needs = (); type NeedsMut = (); type Gives = ();
  fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = putchar(self.tag); } }
struct N<s: Session> { tag: i32 }
impl<s: Session> Drop for N<s> { type Needs = Open<s>; type NeedsMut = (); type Gives = ();
  fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = putchar(self.tag); } }
struct A<k: Lifetime> { tag: i32 }
impl<k: Lifetime> Drop for A<k> { type Needs = Alive<k>; type NeedsMut = (); type Gives = ();
  fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = putchar(self.tag); } }
fn say(c: i32) { let _ = putchar(c); }
fn eat(_r: R) {}
fn take<s: Session>() needs(o: Open<s>) {  }
fn make<s: Session>() -> Open<s> { Open { _seal: () } }
fn f() { let t = Table { rows: 1 }; using<s> &t as x { let a = R { tag: 65i32 }; let e: Open<s> = make<s>(); let b = R { tag: 66i32 }; } say(46i32); }
fn main() -> u32 { f(); 0 }
"#,
            "bnB!Ae!x.",
        ),
        (
            r#"import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }
use std::lifetime::{During, Period, Lifetime, Alive, Ref, RefMut, Scope};
use std::logical::ModelOf;
use std::marker::{Copy, Logical};
use std::perm::Fungible;
#[derive(Logical, Copy)]
pub struct Session { id: Nat }

#[derive(!Discard)]
pub struct Open<s: Session> { _seal: () }
impl<s: Session> Fungible for Open<s> { fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ } }
impl Period for Session {
    type Held<s: Session> = Open<s>;
    logic fn over(s: Session) -> Prop { s === s }
    fn begin() -> (s: Session) gives(Open<s>) {
        let _ = putchar(98i32);
        let o: Open<{ Session { id: 0 } }> = Open { _seal: () };
        (Session { id: 0 }) # (o)
    }
    fn end<s: Session>() needs(o: Open<s>) gives(@(s === s)) { let _ = putchar(101i32); let Open { _seal: _ } = o; }
}
pub struct Table { rows: u32 }
impl During for Table {
    type Key = Session;
    type Inside<s: Session> = u32;
    logic fn entered<s: Session>(t: ModelOf<Self>, x: ModelOf<u32>) -> Prop { x === t.rows }
    fn enter<s: Session>(&self) -> (x: u32) needs(&Open<s>) gives(@(x === self.rows)) { let _ = putchar(110i32); self.rows }
    fn exit<s: Session>(&self) needs(@(<Session as Period>::over(s))) { let _ = putchar(120i32); }
}
struct R { tag: i32 }
impl Drop for R { type Needs = (); type NeedsMut = (); type Gives = ();
  fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = putchar(self.tag); } }
struct N<s: Session> { tag: i32 }
impl<s: Session> Drop for N<s> { type Needs = Open<s>; type NeedsMut = (); type Gives = ();
  fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = putchar(self.tag); } }
struct A<k: Lifetime> { tag: i32 }
impl<k: Lifetime> Drop for A<k> { type Needs = Alive<k>; type NeedsMut = (); type Gives = ();
  fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = putchar(self.tag); } }
fn say(c: i32) { let _ = putchar(c); }
fn eat(_r: R) {}
fn take<s: Session>() needs(o: Open<s>) { let Open { _seal: _ } = o; }
fn make<s: Session>() -> Open<s> { Open { _seal: () } }
#[derive(!Discard)]
pub struct Tok<c: Nat> { _seal: () }
impl<c: Nat> Fungible for Tok<c> { fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ } }

pub struct Lock { n: u32 }
impl Scope for Lock {
    type Key = Nat; type Inside<c: Nat> = u32; type Held<c: Nat> = Tok<c>;
    logic fn entered<c: Nat>(s: ModelOf<Self>, x: ModelOf<u32>) -> Prop { x === s.n }
    fn enter(&self) -> (c: Nat, x: u32) gives(Tok<c>, @(x === self.n)) { let _ = putchar(108i32); let t: Tok<0> = Tok { _seal: () }; (0, self.n) # (t, _) }
    fn exit<c: Nat>(&self) needs(o: Tok<c>) { let _ = putchar(117i32); let Tok { _seal: _ } = o; }
}
fn tmake<c: Nat>() -> Tok<c> { Tok { _seal: () } }
fn ttake<c: Nat>() needs(o: Tok<c>) { let Tok { _seal: _ } = o; }
fn f() { let t = Table { rows: 1 }; let l = Lock { n: 1 }; using<(s, c)> (&t, &l) as (x, y) { let a = R { tag: 65i32 }; ttake<c>(); let e: Tok<c> = tmake<c>(); let b = R { tag: 66i32 }; } say(46i32); }
fn main() -> u32 { f(); 0 }
"#,
            "bnlBAeux.",
        ),
    ];
    let workspace = Workspace::new();
    for (source, expected) in cases {
        workspace.write("main.prvb", source);
        let out = workspace.run(&["run", "--backend", "c", "main.prvb"]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), expected);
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

/// Associated types of a type parameter are worked out by the evidence for
/// its bounds (`core.check.evidence`), wherever a declaration writes them:
/// an implementation's own associated type, another bound's argument, a
/// `where` clause's receiver, and the types an implementation is used at.
#[test]
fn associated_types_of_parameters_are_worked_out_by_evidence() {
    let scratch = &Workspace::new().0;
    let sources = [
        (
            "associated-forwarded",
            r#"
struct Wrap<I> { s: I }
impl<I: Src> Src for Wrap<I> { type Item = I::Item; fn pull(&self) -> I::Item { self.s.pull() } }
fn exact<I: Src<Item = u32>>(s: I) -> u32 { s.pull() }
fn main() -> u32 { exact(Wrap { s: Wrap { s: One {} } }) }
"#,
        ),
        (
            "associated-bound-argument",
            r#"
trait Apply<A> { type Out; fn apply(&self, x: A) -> Self::Out; }
struct Keep {}
impl Apply<u32> for Keep { type Out = u32; fn apply(&self, x: u32) -> u32 { x } }
fn both<I: Src<Item = u32>, F: Apply<I::Item>>(i: I, f: F) -> F::Out { f.apply(i.pull()) }
fn main() -> u32 { both(One {}, Keep {}) }
"#,
        ),
        (
            "associated-where",
            r#"
struct Two {}
impl Src for Two { type Item = One; fn pull(&self) -> One { One {} } }
fn inner<I: Src>(i: I) -> <I::Item as Src>::Item where I::Item: Src { i.pull().pull() }
fn main() -> u32 { inner(Two {}) }
"#,
        ),
        (
            "associated-implementation-argument",
            r#"
struct Two {}
impl Src for Two { type Item = One; fn pull(&self) -> One { One {} } }
struct Flat<I, A, B> { s: I }
impl<B, A: Src<Item = B>, I: Src<Item = A>> Src for Flat<I, A, B> {
    type Item = B;
    fn pull(&self) -> B { self.s.pull().pull() }
}
fn flat<I: Src>(s: I) -> Flat<I, I::Item, <I::Item as Src>::Item> where I::Item: Src { Flat { s } }
fn answer<I: Src>(s: I) -> u32 { let _ = s.pull(); 42 }
fn through<I: Src>(s: I) -> u32 where I::Item: Src { answer(flat(s)) }
fn main() -> u32 { through(Two {}) }
"#,
        ),
    ];
    let common = r#"
trait Src { type Item; fn pull(&self) -> Self::Item; }
struct One {}
impl Src for One { type Item = u32; fn pull(&self) -> u32 { 42 } }
"#;
    let failures: Vec<String> = sources
        .iter()
        .flat_map(|(id, source)| run_source(id, &format!("{common}{source}"), 42, scratch))
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn private_types_in_sibling_files_have_distinct_paths() {
    let files = [
        (
            "a.prvb",
            "struct State { a: u32 }\npub fn a() -> u32 { let s = State { a: 9 }; s.a }\n",
        ),
        (
            "b.prvb",
            "struct State { b: u32 }\npub fn b() -> u32 { let s = State { b: 9 }; s.b }\n",
        ),
        (
            "main.prvb",
            "mod a; mod b; fn main() -> u32 { if a::a() == b::b() { 42 } else { 0 } }\n",
        ),
    ];
    let failures = run_files("private_types", &files, 42, &Workspace::new().0);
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
    let root = format!(
        "mod definitions; use self::definitions::{{IdentityLaw, logical_identity, identity_law, \
         keep_proof, generic_identity, generic_law, generic_apply, apply_law, snapshot_identity, \
         branch_identity, bounded_law}};\n{client}"
    );
    let files = [("definitions.prvb", defs), ("main.prvb", root.as_str())];
    let scratch = &Workspace::new().0;
    let failures = run_files(id, &files, 42, scratch);
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn repeated_trait_dispatch_is_independent_of_bound_order() {
    let scratch = &Workspace::new().0;
    for (name, source, second, expected) in [
        (
            "both",
            include_str!("../../testkit/tests/source-runs/repeated-trait-dispatch.prvb"),
            "Read<bool>",
            40,
        ),
        (
            "proof",
            include_str!("../../testkit/tests/source-runs/repeated-trait-proof.prvb"),
            "Read<u64>",
            29,
        ),
    ] {
        let reversed = source.replace(
            &format!("Read<u32> + {second}"),
            &format!("{second} + Read<u32>"),
        );
        assert_ne!(source, reversed);
        let failures = run_source(name, &reversed, expected, scratch);
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    }
}

#[test]
fn conditional_fallback_drops_after_else() {
    let workspace = Workspace::new();
    workspace.write(
        "main.prvb",
        r#"import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }
struct G { tag: i32 }
impl Drop for G {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {
        let _ = putchar(self.tag);
    }
}
enum E { A(G), B(G) }
enum E3 { X(G, G), Y(G, G), N }
struct S { o: E3, g: G }
fn fallback(s: S) {
    if let E3::X(x, y) = s.o { p(49i32); } else { p(50i32); }
    p(51i32);
}
fn p(n: i32) { let _ = putchar(n); }
fn f(m: E) {
    if let E::A(_t) = m { p(49i32); } else { p(50i32); }
    p(51i32);
}
fn control(m: E) {
    match m { E::A(_t) => { p(49i32); }, _ => { p(50i32); } }
    p(51i32);
}
fn main() -> u32 {
    f(E::B(G { tag: 66i32 }));
    control(E::B(G { tag: 66i32 }));
    fallback(S { o: E3::Y(G { tag: 65i32 }, G { tag: 66i32 }), g: G { tag: 67i32 } });
    0
}
"#,
    );
    for profile in ["dev", "release"] {
        let out = workspace.run(&["run", "--backend", "c", "--profile", profile, "main.prvb"]);
        assert!(
            out.status.success(),
            "{profile}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.stdout, b"2B32B32AB3C", "{profile}");
    }
}

#[test]
fn while_let_drops_failed_scrutinee_after_loop() {
    let workspace = Workspace::new();
    workspace.write(
        "main.prvb",
        r#"import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }
struct G { tag: i32 }
impl Drop for G {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {
        let _ = putchar(self.tag);
    }
}
enum E { A(G), B(G) }
fn p(n: i32) { let _ = putchar(n); }
fn f(x: E) {
    let mut m = x;
    while let E::A(_t) = m {
        p(49i32);
        m = E::B(G { tag: 66i32 });
    }
    p(50i32);
}
fn main() -> u32 {
    f(E::A(G { tag: 65i32 }));
    0
}
"#,
    );
    for profile in ["dev", "release"] {
        let out = workspace.run(&["run", "--backend", "c", "--profile", profile, "main.prvb"]);
        assert!(
            out.status.success(),
            "{profile}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.stdout, b"1A2B", "{profile}");
    }
}

#[test]
fn enum_payloads_drop_in_declaration_order() {
    let workspace = Workspace::new();
    workspace.write(
        "main.prvb",
        r#"import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }
struct G { tag: i32 }
impl Drop for G {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {
        let _ = putchar(self.tag);
    }
}
enum E { D(G, G), N }
enum F { X(G, G, G), Y(G), N }
struct S { a: G, e: E, z: G }
fn a() -> G { G { tag: 65i32 } }
fn b() -> G { G { tag: 66i32 } }
fn c() -> G { G { tag: 67i32 } }
fn make() -> E { E::D(a(), c()) }
fn pair(_e: E) {}
fn triple(_f: F) {}
fn record(_s: S) {}
fn generic<T>(_t: T) {}
fn local() { let _e = make(); }
fn early(stop: bool) { let _e = make(); if stop { return; } }
fn leaving() { loop { let _e = make(); break; } }
fn ignored(e: E) { match e { E::D(_, _) => {}, E::N => {} } }
fn named(e: E) { match e { E::D(_a, _b) => {}, E::N => {} } }
fn sep() { let _ = putchar(124i32); }
fn main() -> u32 {
    pair(make()); sep();
    triple(F::X(a(), b(), c())); sep();
    record(S { a: a(), e: E::D(b(), c()), z: G { tag: 68i32 } }); sep();
    local(); sep();
    let _ = make(); sep();
    early(true); sep();
    leaving(); sep();
    ignored(make()); sep();
    generic(make()); sep();
    generic((a(), c())); sep();
    named(make());
    0
}
"#,
    );
    for profile in ["dev", "release"] {
        let out = workspace.run(&["run", "--backend", "c", "--profile", profile, "main.prvb"]);
        assert!(
            out.status.success(),
            "{profile}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            out.stdout, b"AC|ABC|ABCD|AC|AC|AC|AC|AC|AC|AC|CA",
            "{profile}"
        );
    }
}

#[test]
fn named_parts_drop_before_ignored_enum_fields() {
    let workspace = Workspace::new();
    workspace.write(
        "main.prvb",
        r#"import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }
struct G { tag: i32 }
impl Drop for G {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {
        let _ = putchar(self.tag);
    }
}
enum E { X(G, G), N }
enum F { X(G, G, G), N }
struct P { a: G, b: G }
enum Outer { X(P, G), N }
fn a() -> G { G { tag: 65i32 } }
fn b() -> G { G { tag: 66i32 } }
fn c() -> G { G { tag: 67i32 } }
fn make() -> F { F::X(a(), b(), c()) }
fn sep() { let _ = putchar(124i32); }
fn partial(e: F) { match e { F::X(_, _b, _) => {}, F::N => {} } }
fn n01(_c: bool, e: E) {
    match e { E::X(a, _) => {}, E::N => {} }
    let z = G { tag: 90i32 };
}
fn several(e: F) { match e { F::X(a, _, c) => {}, F::N => {} } }
fn nested(e: Outer) { match e { Outer::X(P { a, b: _ }, _) => {}, Outer::N => {} } }
fn early(e: F) { if let F::X(_, _b, _) = e { return; } }
fn leave(e: F) { let F::X(_, _b, _) = e else { return; }; let z = G { tag: 90i32 }; }
fn moved(e: F) -> G { match e { F::X(a, _, c) => c, F::N => c() } }
fn repeat(e: F) { while let F::X(_, _b, _) = e { break; } }
fn main() -> u32 {
    partial(make()); sep();
    n01(true, E::X(a(), b())); sep();
    several(make()); sep();
    nested(Outer::X(P { a: a(), b: b() }, c())); sep();
    early(make()); sep();
    leave(make()); sep();
    repeat(make()); sep();
    let last = moved(make());
    0
}
"#,
    );
    for profile in ["dev", "release"] {
        let out = workspace.run(&["run", "--backend", "c", "--profile", profile, "main.prvb"]);
        assert!(
            out.status.success(),
            "{profile}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.stdout, b"BAC|ABZ|CAB|ABC|BAC|ZBAC|BAC|ABC", "{profile}");
    }
}

#[test]
fn ignored_payloads_survive_alternatives_and_end_on_loop_exits() {
    let workspace = Workspace::new();
    workspace.write(
        "main.prvb",
        r#"import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }
struct G { tag: i32 }
impl Drop for G { type Needs = (); type NeedsMut = (); type Gives = ();
 fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = putchar(self.tag); } }
fn g(t: i32) -> G { G { tag: t } }
enum F { X(G, G, G), N }
fn f() -> F { F::X(g(65i32), g(66i32), g(67i32)) }
fn marker() { let _ = putchar(49i32); }
fn stop(x: F) { loop { let F::X(_, _b, _) = x else { break; }; marker(); break; } }
fn repeat() {
    let mut i = 0u32;
    while i < 2u32 { i = i + 1u32; let F::X(_, _b, _) = f() else { continue; }; marker(); }
}
struct P { a: G, b: G }
fn record() {
    let mut i = 0u32;
    while i < 2u32 { i = i + 1u32;
        let Some(P { a, .. }) = Some(P { a: g(65i32), b: g(66i32) }) else { continue; };
        marker();
    }
}
enum E { X(G, G), Y(G, G), N }
fn bound(e: E) { let (E::X(_, b) | E::Y(b, _)) = e else { return; }; marker(); }
fn arm(e: E) { match e { E::X(_, b) | E::Y(b, _) => { marker(); }, E::N => {} } }
enum I { A(G, G), N }
enum K { A(I, G, G), B(G), N }
fn nested(e: K) { let K::A(I::A(_, _), b, _) = e else { return; }; marker(); }
fn rest(e: K) { let K::A(I::A(..), b, _) = e else { return; }; marker(); }
fn empty(e: K) { let K::A(I::N, b, _) = e else { return; }; marker(); }
struct U { e: I, h: G, n: u32 }
enum Z2 { A(U, G), N }
fn z() -> Z2 {
    Z2::A(U { e: I::A(g(65i32), g(66i32)), h: g(67i32), n: 0u32 }, g(68i32))
}
fn conditional(e: Z2) { if let Z2::A(U { e: I::A(a, _), .. }, _) = e { marker(); } }
fn inside(e: Z2) { let Z2::A(U { e: I::A(a, _), .. }, _) = e else { return; }; marker(); }
fn explicit(e: Z2) { let Z2::A(U { e: I::A(a, _), h: _, n: _ }, _) = e else { return; }; marker(); }
fn sibling(e: Z2) { let Z2::A(U { e: I::A(a, _), h, .. }, _) = e else { return; }; marker(); }
fn both(e: Z2) { let Z2::A(U { e: I::A(a, b), .. }, _) = e else { return; }; marker(); }
fn last(e: Z2) { let Z2::A(U { e: I::A(a, _), .. }, d) = e else { return; }; marker(); }
fn guarded(e: E, c: bool) {
    match e {
        E::X(_, b) | E::Y(_, b) if c => { marker(); },
        E::X(a, _) | E::Y(a, _) => { let _ = putchar(50i32); },
        E::N => {}
    }
}
fn main() -> u32 {
    stop(f()); stop(F::N); repeat(); record();
    bound(E::X(g(65i32), g(66i32))); bound(E::Y(g(65i32), g(66i32))); bound(E::N);
    arm(E::X(g(65i32), g(66i32))); arm(E::Y(g(65i32), g(66i32))); arm(E::N);
    nested(K::A(I::A(g(65i32), g(66i32)), g(67i32), g(68i32)));
    rest(K::A(I::A(g(65i32), g(66i32)), g(67i32), g(68i32)));
    empty(K::A(I::N, g(67i32), g(68i32)));
    conditional(z()); conditional(Z2::A(U { e: I::N, h: g(67i32), n: 0u32 }, g(68i32)));
    inside(z()); explicit(z()); sibling(z()); both(z()); last(z());
    inside(Z2::A(U { e: I::N, h: g(67i32), n: 0u32 }, g(68i32)));
    guarded(E::X(g(65i32), g(66i32)), true);
    guarded(E::Y(g(65i32), g(66i32)), false);
    0
}"#,
    );
    for profile in ["dev", "release"] {
        let out = workspace.run(&["run", "--backend", "c", "--profile", profile, "main.prvb"]);
        assert!(
            out.status.success(),
            "{profile}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            out.stdout,
            b"1BAC1BAC1BAC1AB1AB1BA1AB1BA1AB1CABD1CABD1CD1ABCDCD1ABCD1ABCD1CABD1BACD1DABCCD1BA2AB",
            "{profile}"
        );
    }
}

#[test]
fn ignored_payloads_of_different_lengths_suggest_separate_arms() {
    let workspace = Workspace::new();
    workspace.write(
        "main.prvb",
        r#"struct G { tag: i32 }
impl Drop for G { type Needs = (); type NeedsMut = (); type Gives = ();
 fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {} }
enum E2 { X(G, G, G), Y(G, G), N }
fn t(e: E2) { let (E2::X(_, b, _) | E2::Y(b, _)) = e else { return; }; }
fn main() -> u32 { 0 }"#,
    );
    let out = workspace.run(&["check", "main.prvb"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(
        err.contains("P0300") && err.contains("one pattern per arm"),
        "{err}"
    );
}
