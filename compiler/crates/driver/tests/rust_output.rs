//! RFC 0248. The consumer is a separate Cargo crate with no access to
//! implementation-only items. Its tests exercise both generated libraries.
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

fn run(cmd: &mut Command, ok: bool) -> String {
    let Output {
        status,
        stdout,
        stderr,
    } = cmd.output().unwrap();
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&stdout),
        String::from_utf8_lossy(&stderr)
    );
    assert_eq!(status.success(), ok, "{cmd:?}\n{log}");
    log
}

fn write(path: impl AsRef<Path>, bytes: impl AsRef<[u8]>) {
    let path = path.as_ref();
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, bytes).unwrap();
}

fn fixture(root: &Path, name: &str, files: &[(&str, &str)]) {
    write(
        root.join(name).join("Proverb.toml"),
        format!("[package]\nname = \"{name}\"\nversion = \"1.2.3\"\n"),
    );
    for (file, text) in files {
        write(root.join(name).join("src").join(file), text);
    }
}

fn command(root: &Path, name: &str) -> Command {
    let sysroot = run(Command::new("rustc").args(["--print", "sysroot"]), true);
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_proverb"));
    cmd.env("PROVERB_RUST", sysroot.trim())
        .env("PROVERB_DAEMON_IDLE", "0")
        .current_dir(root)
        .args(["build", name, "--offline", "--emit", "rust", "-o"])
        .arg(format!("{name}-out"));
    cmd
}

fn cargo(root: &Path, args: &[&str], ok: bool) -> String {
    run(
        Command::new(env!("CARGO"))
            .current_dir(root)
            .env("RUSTFLAGS", "-Dwarnings")
            .env("CARGO_INCREMENTAL", "0")
            .env("CARGO_TARGET_DIR", root.parent().unwrap().join("target"))
            .args(args)
            .arg("--offline"),
        ok,
    )
}

const BYTES: &str = include_str!("rust-output/bytes.prvb");

// Compare the same inputs through both source backends. Compile the
// generated C separately and use only the declarations in its headers.
fn compare_with_c(root: &Path, client: &Path) {
    for library in ["bytes", "leveldb"] {
        for (emit, ext) in [("c", "c"), ("header", "h")] {
            run(
                Command::new(env!("CARGO_BIN_EXE_proverb"))
                    .current_dir(root)
                    .args(["build", library, "--offline", "--emit", emit, "-o"])
                    .arg(format!("{library}.{ext}")),
                true,
            );
        }
    }
    write(root.join("probe.c"), include_str!("rust-output/probe.c"));
    run(
        Command::new("cc").current_dir(root).args([
            "-std=c11",
            "bytes.c",
            "leveldb.c",
            "probe.c",
            "-lm",
            "-pthread",
            "-o",
            "probe",
        ]),
        true,
    );
    let expected = run(&mut Command::new(root.join("probe")), true);
    assert_eq!(expected.lines().count(), 65);
    write(
        client.join("src/main.rs"),
        include_str!("rust-output/probe.rs"),
    );
    assert_eq!(expected, cargo(client, &["run", "--quiet"], true));
}

#[test]
fn checked_libraries() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let with_shifts = format!(
        "{BYTES}{}",
        r#"
pub extern fn carry(x: u32, n: u32) -> u32 {
    x.wrapping_shl(n) | x.wrapping_shr(n)
}
pub extern fn high(x: i32, n: u64) -> i32 { x >> n }
pub extern fn low(x: u32, n: u64) -> u32 { x >> n }
"#
    );
    fixture(root, "bytes", &[("lib.prvb", &with_shifts)]);
    fixture(
        root,
        "leveldb",
        &[
            (
                "lib.prvb",
                r#"pub mod util { pub mod coding; pub mod hash; }
#[test] fn lengths() needs(Abort) { assert(util::coding::coding_varint_length(128u64) == 2usize); }

#[derive(Copy)]
pub extern struct Wide { pub first: usize, pub tail: usize, pub len: usize }

pub extern fn describe(s: &[u8], a: usize, b: usize, c: usize, d: usize, e: usize) -> Wide {
    Wide { first: a | b | c, tail: d | e, len: s.len() }
}

pub extern fn rotate(s: &[u8], w: Wide, mask: usize) -> Wide {
    Wide { first: w.tail | mask, tail: w.len, len: w.first | s.len() }
}
"#,
            ),
            ("util/hash.prvb", include_str!("rust-output/hash.prvb")),
            ("util/coding.prvb", include_str!("rust-output/coding.prvb")),
        ],
    );
    for name in ["leveldb", "bytes"] {
        run(&mut command(root, name), true);
        let out = root.join(format!("{name}-out"));
        let report = fs::read_to_string(out.join("report.json")).unwrap();
        assert!(
            report.contains("internal function requires proof"),
            "{report}"
        );
        assert!(report.contains("\"core\""), "{report}");
        if name == "bytes" {
            assert!(report.contains("c-api unavailable"), "{report}");
            assert!(!out.join(name).join("api.h").exists());
        } else {
            assert!(report.contains("c-api available"), "{report}");
            assert!(out.join(name).join("api.h").is_file());
        }
        for profile in ["dev", "release"] {
            cargo(
                &out,
                &["build", "--workspace", "--locked", "--profile", profile],
                true,
            );
            let log = cargo(
                &out,
                &["test", "--workspace", "--locked", "--profile", profile],
                true,
            );
            assert!(log.contains("1 passed"), "{log}");
        }
    }
    let bytes = root.join("bytes-out/bytes/src/lib.rs");
    let source = fs::read_to_string(&bytes).unwrap();
    println!("bytes/src/lib.rs\n{source}");
    for fragment in [
        "/// Read the byte",
        "Needs `i < bytes.len()`",
        "pub(crate) fn at",
        "pub fn byte",
        "// The bound holds here.",
    ] {
        assert!(source.contains(fragment), "{source}");
    }
    let hash = fs::read_to_string(root.join("leveldb-out/leveldb/src/util/hash.rs")).unwrap();
    println!("leveldb/src/util/hash.rs\n{hash}");
    let coding = fs::read_to_string(root.join("leveldb-out/leveldb/src/util/coding.rs")).unwrap();
    for (input, output) in [
        (BYTES, &source),
        (include_str!("rust-output/hash.prvb"), &hash),
        (include_str!("rust-output/coding.prvb"), &coding),
    ] {
        for comment in input.lines().map(str::trim).filter(|s| s.starts_with("//")) {
            assert!(output.contains(comment), "missing {comment} in {output}");
        }
    }
    assert!(
        hash.contains("// The last one to three bytes.")
            && hash.contains("use super::coding::fixed32;")
            && hash.contains("fixed32(data, i)")
            && !hash.contains("crate::util::coding::fixed32")
            && !coding.contains("allow(dead_code)")
            && hash.contains("wrapping_mul")
            && !hash.contains("prove("),
        "{hash}"
    );
    let client = root.join("client");
    write(
        client.join("Cargo.toml"),
        r#"[package]
name = "outside"
version = "0.0.0"
edition = "2024"

[dependencies]
bytes = { path = "../bytes-out/bytes" }
leveldb = { path = "../leveldb-out/leveldb" }
"#,
    );
    let tests = client.join("src/lib.rs");
    let original = include_str!("rust-output/client.rs");
    write(&tests, original);
    for args in [&["test"][..], &["test", "--release"]] {
        let log = cargo(&client, args, true);
        assert!(log.contains("3 passed"), "{log}");
    }
    compare_with_c(root, &client);
    if cfg!(all(
        target_pointer_width = "64",
        any(
            all(target_arch = "x86_64", target_os = "linux"),
            all(
                target_arch = "aarch64",
                any(target_os = "linux", target_os = "macos")
            )
        )
    )) {
        record_results_and_empty_slices(root);
    }
    write(
        &tests,
        "#![forbid(unsafe_code)]\npub fn direct() -> u8 { bytes::at(&[], 0) }",
    );
    let error = cargo(&client, &["check"], false);
    assert!(error.contains("private"), "{error}");
    write(&tests, original);
    let damaged = source.replace("Some(at(bytes, i))", "Some(0)");
    assert_ne!(source, damaged);
    write(&bytes, damaged);
    let failed = cargo(&client, &["test"], false);
    assert!(
        failed.contains("read_at_the_boundary ... FAILED"),
        "{failed}"
    );
}

fn snapshot(root: &Path) -> std::collections::BTreeMap<PathBuf, (Vec<u8>, std::time::SystemTime)> {
    let mut files = std::collections::BTreeMap::new();
    for item in fs::read_dir(root).unwrap() {
        let path = item.unwrap().path();
        if path.is_dir() {
            files.extend(snapshot(&path));
        } else {
            files.insert(
                path.clone(),
                (
                    fs::read(&path).unwrap(),
                    fs::metadata(path).unwrap().modified().unwrap(),
                ),
            );
        }
    }
    files
}

#[test]
fn publish_only_checked_changes() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let out = root.join("bytes-out");
    let source = root.join("bytes/src/lib.prvb");
    let rust = out.join("bytes/src/lib.rs");
    let module = out.join("bytes/src/more.rs");
    let emit = |ok| run(&mut command(root, "bytes"), ok);
    let original = format!("pub mod more;\n{BYTES}");
    fixture(
        root,
        "bytes",
        &[
            ("lib.prvb", &original),
            ("more.prvb", "pub extern fn value() -> u32 { 12 }\n"),
        ],
    );
    emit(true);
    let before = snapshot(&out);
    emit(true);
    assert_eq!(before, snapshot(&out));
    write(
        root.join("bytes/src/more.prvb"),
        "pub extern fn value() -> u32 { 13 }\n",
    );
    emit(true);
    let next = snapshot(&out);
    assert_ne!(before[&module].0, next[&module].0);
    assert!(fs::read_to_string(&module).unwrap().contains("13"));
    for path in before
        .keys()
        .filter(|p| !p.ends_with("files.json") && !p.ends_with("more.rs"))
    {
        assert_eq!(before[path], next[path], "{}", path.display());
    }
    write(&source, "pub fn unavailable<T>(x:T)->T { x }");
    let unsupported = emit(false);
    assert!(
        unsupported.contains("P0901") && unsupported.contains("unavailable"),
        "{unsupported}"
    );
    assert_eq!(next, snapshot(&out));
    write(&source, "const fn answer() -> u32 { 42 }");
    let unsupported = emit(false);
    assert!(
        unsupported.contains("P0901") && unsupported.contains("const fn"),
        "{unsupported}"
    );
    assert_eq!(next, snapshot(&out));
    write(&source, BYTES);
    let error = run(
        command(root, "bytes").env("RUSTFLAGS", "-Fmissing-docs"),
        false,
    );
    assert!(
        error.contains("missing documentation") && error.contains("P0903"),
        "{error}"
    );
    assert_eq!(next, snapshot(&out));
    write(out.join("notes.txt"), "keep");
    emit(true);
    assert!(!module.exists());
    assert_eq!(fs::read_to_string(out.join("notes.txt")).unwrap(), "keep");
    write(out.join("bytes/build.rs"), "fn main() {}");
    assert!(emit(false).contains("unmanaged"));
    fs::remove_file(out.join("bytes/build.rs")).unwrap();
    #[cfg(unix)]
    {
        let saved = root.join("saved.rs");
        fs::rename(&rust, &saved).unwrap();
        std::os::unix::fs::symlink(&saved, &rust).unwrap();
        assert!(emit(false).contains("symlink"));
        fs::remove_file(&rust).unwrap();
        fs::rename(saved, &rust).unwrap();
    }
    write(&rust, "local edit");
    let before = snapshot(&out);
    assert!(emit(false).contains("was edited"));
    assert_eq!(before, snapshot(&out));
}

#[test]
fn source_anchors_and_imports() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let text = r#"//! Byte utilities.

/// Evidence for a clear low bit.
prop Even(n: Nat) { Double(k: Nat) => { n === k + k } }

/// Keep the least significant bit.
pub fn low(x: u32) -> u32 { x & 1 }

pub mod bits {
    use super::low as bit;

    pub extern fn combine(x: u32) -> u32 {
        let first = bit(x); // bit zero

        // Now shift.
        let rest = x.wrapping_shr(
            1u32, // one place
        );
        first | bit(rest) // both inputs
    }
}

/// Only logical.
prop End { Done => { 1 === 1 } }
"#;
    fixture(root, "anchors", &[("lib.prvb", text)]);
    run(&mut command(root, "anchors"), true);
    let out = root.join("anchors-out");
    cargo(&out, &["check", "--locked"], true);
    let rust = fs::read_to_string(out.join("anchors/src/lib.rs")).unwrap();
    for fragment in [
        "//! Byte utilities.",
        "// Evidence for a clear low bit.",
        "/// Keep the least significant bit.",
        "use super::low as bit;",
        "let first = bit(x); // bit zero\n\n        // Now shift.",
        "// one place\n        let rest = x.wrapping_shr(1u32);",
        "first | bit(rest) // both inputs",
        "// Only logical.",
    ] {
        assert!(rust.contains(fragment), "missing {fragment:?} in {rust}");
    }
    assert!(
        !rust.contains("/// Evidence") && !rust.contains("/// Only logical"),
        "{rust}"
    );
    assert_eq!(rust.matches("allow(dead_code)").count(), 1, "{rust}");
    assert!(
        rust.starts_with("#![no_std]\n#![allow(dead_code)]"),
        "{rust}"
    );
    let report = fs::read_to_string(out.join("report.json")).unwrap();
    assert_eq!(
        report.matches("documentation of erased item").count(),
        2,
        "{report}"
    );
    assert!(
        report.contains("comment moved before its statement: // one place"),
        "{report}"
    );
    assert!(
        !report.contains("bit zero") && !report.contains("both inputs"),
        "{report}"
    );

    write(
        root.join("anchors/src/lib.prvb"),
        "pub fn identity(gen: u32) -> u32 { gen }",
    );
    let log = run(&mut command(root, "anchors"), false);
    assert!(
        log.contains("P0901") && log.contains("Rust 2024 reserves `gen`") && log.contains("Rename"),
        "{log}"
    );
}

#[test]
fn integer_constants_ranges_and_slices() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let text = r#"mod decode {
    const MARK: u8 = 42;

    fn point(base: usize, index: usize, room: usize, last: usize) -> (at: usize)
        needs(@(base + room === last), @(index <= room / 4))
        gives(@(at <= last))
    {
        base + index * 4
    }

    fn mask_of(h: usize) -> u8 {
        let low = h % 8;
        1u8.wrapping_shl(low as u32)
    }
    const END: u8 = 255;

    #[derive(Copy)]
    struct Prefix { matches: bool, len: usize }

    fn prefix(bytes: &[u8], pattern: &[u8]) -> Prefix {
        if bytes.len() < pattern.len() {
            return Prefix { matches: false, len: 0 };
        }
        for i in 0..pattern.len() {
            if bytes[i] != pattern[i] {
                return Prefix { matches: false, len: 0 };
            }
        }
        Prefix { matches: true, len: pattern.len() }
    }

    pub fn read(bytes: &[u8]) -> u8 {
        let tag = [b'L', b'0'];
        let head = prefix(&bytes, &tag[..]);
        if !head.matches || head.len >= bytes.len() {
            return END;
        }
        let rest = &bytes[head.len..];
        if rest.len() > 0 && rest[0] == MARK { MARK } else { END }
    }
}

use crate::decode::{read as decode_tag};
pub extern fn tag(bytes: &[u8]) -> u8 { decode_tag(&bytes) }
"#;
    fixture(root, "records", &[("lib.prvb", text)]);
    run(&mut command(root, "records"), true);
    let workspace = root.join("records-out");
    let rust = fs::read_to_string(workspace.join("records/src/lib.rs")).unwrap();
    for fragment in [
        "const MARK: u8 = 42;",
        "#[expect(unused_variables)]",
        "room: usize",
        "last: usize",
        "1u8.unbounded_shl(low as u32)",
        "for i in 0..pattern.len()",
        "let tag = [b'L', b'0'];",
        "if !head.matches || head.len >= bytes.len()",
        "let rest = &bytes[head.len..];",
        "rest.len() > 0 && rest[0] == MARK",
        "decode_tag(bytes)",
    ] {
        assert!(rust.contains(fragment), "missing {fragment:?} in {rust}");
    }
    let client = root.join("consumer");
    write(
        client.join("Cargo.toml"),
        r#"[package]
name = "consumer"
version = "1.0.0"
edition = "2024"

[dependencies]
records = { path = "../records-out/records" }
"#,
    );
    write(
        client.join("src/main.rs"),
        r#"#![forbid(unsafe_code)]
fn main() {
    assert_eq!(records::tag(b"L0*"), 42);
    assert_eq!(records::tag(b"L0"), 255);
    assert_eq!(records::tag(b"Lx*"), 255);
    assert_eq!(records::tag(b""), 255);
}"#,
    );
    cargo(&client, &["run"], true);
    write(
        root.join("records/src/lib.prvb"),
        "const TAG: u32 = 4 + 1; pub extern fn tag() -> u32 { TAG }",
    );
    let log = run(&mut command(root, "records"), false);
    assert!(
        log.contains("constant `TAG`") && log.contains("literal initializer"),
        "{log}"
    );
}

// This target set mirrors the assembly entries. On other targets the
// generated library remains usable without the C feature.
#[cfg(all(
    target_pointer_width = "64",
    any(
        all(target_arch = "x86_64", target_os = "linux"),
        all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))
    )
))]
#[test]
fn controls_on_entry_and_callback() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fixture(
        root,
        "controls",
        &[(
            "lib.prvb",
            r#"
pub extern fn observe(depth: u64) -> u64 { depth }
pub extern fn eight(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64) -> u64 {
    a | b | c | d | e | f | g | h.wrapping_mul(2)
}
"#,
        )],
    );
    run(&mut command(root, "controls"), true);
    let out = root.join("controls-out");
    let package = out.join("controls");
    run(
        Command::new(env!("CARGO_BIN_EXE_proverb"))
            .current_dir(root)
            .args([
                "build",
                "controls",
                "--offline",
                "--emit",
                "header",
                "-o",
                "expected.h",
            ]),
        true,
    );
    assert_eq!(
        fs::read(root.join("expected.h")).unwrap(),
        fs::read(package.join("api.h")).unwrap()
    );
    let source = package.join("src/lib.rs");
    let printed = fs::read_to_string(&source).unwrap();
    assert!(
        printed.contains("#[cfg(feature = \"c-api\")]\nmod proverb_c_api;"),
        "{printed}"
    );
    let instrumented = printed.replace("    depth\n", "    inspect(depth)\n");
    assert_ne!(printed, instrumented, "{printed}");
    let probe = format!(
        "{instrumented}\n{}",
        include_str!("rust-output/controls.rs")
    );
    write(root.join("host.c"), include_str!("rust-output/controls.c"));
    write(&source, probe);
    let entry = package.join("src/proverb_c_api.rs");
    let original = fs::read_to_string(&entry).unwrap();
    let check = |text: &str, ok| {
        write(&entry, text);
        cargo(
            &out,
            &[
                "rustc",
                "-p",
                "controls",
                "--locked",
                "--release",
                "--features",
                "c-api",
                "--lib",
                "--crate-type",
                "staticlib",
            ],
            true,
        );
        run(
            Command::new("cc").current_dir(root).args([
                "-std=c11",
                "-O2",
                "-Icontrols-out/controls",
                "host.c",
                "target/release/libcontrols.a",
                "-lm",
                "-lpthread",
                "-ldl",
                "-o",
                "host",
            ]),
            true,
        );
        let log = run(&mut Command::new(root.join("host")), ok);
        assert!(log.contains("visits=2 result=383"), "{log}");
    };
    check(&original, true);
    // Damage only restoration. Rust still runs with normal controls.
    let restore = if cfg!(target_arch = "x86_64") {
        "ldmxcsr [rsp + 24]"
    } else {
        "msr fpcr, x9"
    };
    let damaged = original.replace(restore, "nop");
    assert_ne!(original, damaged);
    check(&damaged, false);
}

// The final link supplies the panic implementation. Keep the generated
// library on core, with no edits to its files.
fn record_results_and_empty_slices(root: &Path) {
    let link = root.join("link");
    write(
        link.join("Cargo.toml"),
        r#"[package]
name = "hostlib"
version = "1.0.0"
edition = "2024"

[lib]
crate-type = ["staticlib"]

[profile.release]
panic = "abort"

[dependencies]
leveldb = { path = "../leveldb-out/leveldb", features = ["c-api"] }
"#,
    );
    write(link.join("src/lib.rs"), "extern crate leveldb;\n");
    cargo(&link, &["build", "--release"], true);
    write(
        root.join("records.c"),
        r#"#include "api.h"
#include <assert.h>
#include <stddef.h>
int main(void) {
    assert(coding_put_varint(NULL, 0, 128) == 0);
    assert(coding_get_varint64(NULL, 0).len == 0);
    uint8_t b[3] = {0};
    assert(coding_put_varint(b, 3, 128) == 2);
    assert(b[0] == 128 && b[1] == 1);
    assert(coding_get_varint64(b, 2).value == 128);
    assert(coding_get_prefixed(b + 1, 2).ok);
    Wide w = describe(b, 3, 1, 2, 4, 8, 16);
    assert(w.first == 7 && w.tail == 24 && w.len == 3);
    w = rotate(b, 3, (Wide){32, 64, 128}, 8);
    assert(w.first == 72 && w.tail == 128 && w.len == 35);
}
"#,
    );
    run(
        Command::new("cc").current_dir(root).args([
            "-std=c11",
            "-Ileveldb-out/leveldb",
            "records.c",
            "target/release/libhostlib.a",
            "-lm",
            "-lpthread",
            "-ldl",
            "-o",
            "records",
        ]),
        true,
    );
    run(&mut Command::new(root.join("records")), true);
}

// A C++ host can lend an opaque object. A safe Rust client cannot
// manufacture its handle or call the entry that requires it.
#[cfg(all(
    target_pointer_width = "64",
    any(
        all(target_arch = "x86_64", target_os = "linux"),
        all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))
    )
))]
#[test]
fn host_object_and_import() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fixture(
        root,
        "writer",
        &[
            (
                "lib.prvb",
                r#"use std::perm::{Abort, Heap};

import c "sink.h" {
    /// The output object.
    pub struct log_sink;

    trusted "appends the bytes synchronously"
    fn log_sink_append(to: &mut log_sink, bytes: &[u8]) -> bool needs(&Heap, &Abort);
}

pub extern fn append(to: &mut log_sink, bytes: &[u8]) -> bool needs(&Heap, &Abort) {
    log_sink_append(&mut to, &bytes)
}
"#,
            ),
            (
                "sink.h",
                r#"#ifndef SINK_H
#define SINK_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
struct log_sink;
bool log_sink_append(struct log_sink*, const uint8_t*, size_t);
#endif
"#,
            ),
        ],
    );
    run(&mut command(root, "writer"), true);
    let out = root.join("writer-out");
    let report = fs::read_to_string(out.join("report.json")).unwrap();
    assert!(
        report.contains("C only")
            && report.contains("final host must supply `log_sink_append`")
            && report.contains("c-api available"),
        "{report}"
    );
    let rust = fs::read_to_string(out.join("writer/src/lib.rs")).unwrap();
    assert!(
        rust.contains("pub(crate) fn append(")
            && rust.contains("/// The output object.")
            && rust.contains("appends the bytes synchronously"),
        "{rust}"
    );
    let link = root.join("link");
    write(
        link.join("Cargo.toml"),
        r#"[package]
name = "hostlib"
version = "1.0.0"
edition = "2024"

[lib]
crate-type = ["staticlib"]

[profile.release]
panic = "abort"

[dependencies]
writer = { path = "../writer-out/writer", features = ["c-api"] }
"#,
    );
    write(link.join("src/lib.rs"), "extern crate writer;\n");
    cargo(&link, &["build", "--release"], true);
    write(
        root.join("host.c"),
        r#"#include "sink.h"
#include "api.h"
#include <assert.h>
struct log_sink { size_t count; };
bool log_sink_append(struct log_sink *to, const uint8_t *bytes, size_t n) {
    assert(bytes != NULL);
    if (n != 0) assert(bytes[0] == 42);
    to->count += n;
    return true;
}
int main(void) {
    struct log_sink s = {0};
    uint8_t b[3] = {42};
    assert(append(&s, NULL, 0));
    assert(append(&s, b, 3));
    assert(s.count == 3);
}
"#,
    );
    run(
        Command::new("cc").current_dir(root).args([
            "-std=c11",
            "-Iwriter-out/writer",
            "-Iwriter/src",
            "host.c",
            "target/release/libhostlib.a",
            "-lm",
            "-lpthread",
            "-ldl",
            "-o",
            "host",
        ]),
        true,
    );
    run(&mut Command::new(root.join("host")), true);
    write(link.join("src/lib.rs"), "pub use writer::append;\n");
    assert!(cargo(&link, &["check"], false).contains("private"));
}

#[cfg(all(
    target_pointer_width = "64",
    any(
        all(target_arch = "x86_64", target_os = "linux"),
        all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))
    )
))]
#[test]
fn owned_builder() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let program = r#"use std::boxed::Box;
use std::ops::abort;
use std::perm::{Abort, Heap};
use std::vec::Vec;

#[derive(Drop)]
pub struct Builder {
    /// Entries since the last restart point.
    counter: usize,
    buffer: Vec<u8, Malloc>,
}

pub extern fn builder_new() -> Box<Builder, Malloc> needs(&Heap, &Abort) {
    Box::new(Builder { counter: 0, buffer: Vec::new() }).or_abort()
}

pub extern fn builder_free(_b: Box<Builder, Malloc>) {}

pub extern fn builder_add(b: &mut Builder, key: &[u8]) needs(&Heap, &Abort) {
    b.buffer.push(40).or_abort();
    if b.buffer.len() > 0 {
        b.buffer[0] = b.buffer[0] | 2;
    }
    if b.buffer.extend_from_slice(&key).is_err() {
        abort();
    }
    b.counter = b.counter.wrapping_add(1);
}

pub extern fn builder_finish(b: &Builder) -> &[u8] {
    b.buffer.as_slice()
}
"#;
    fixture(root, "builder", &[("lib.prvb", program)]);
    run(&mut command(root, "builder"), true);
    let out = root.join("builder-out");
    let report = fs::read_to_string(out.join("report.json")).unwrap();
    assert!(
        report.contains("c-api available") && report.contains("std required"),
        "{report}"
    );
    let generated = fs::read_to_string(out.join("builder/src/lib.rs")).unwrap();
    for expected in [
        "/// Entries since the last restart point.",
        "pub fn builder_new() -> Box<Builder>",
        "try_push(",
        "try_extend_from_slice(",
        "std::process::abort()",
    ] {
        assert!(
            generated.contains(expected),
            "missing {expected} in {generated}"
        );
    }
    let link = root.join("link");
    write(
        link.join("Cargo.toml"),
        r#"[package]
name = "builder_client"
version = "1.0.0"
edition = "2024"

[lib]
crate-type = ["staticlib"]

[profile.release]
panic = "abort"

[dependencies]
builder = { path = "../builder-out/builder", features = ["c-api"] }
"#,
    );
    write(
        link.join("src/lib.rs"),
        r#"#![forbid(unsafe_code)]
extern crate builder;
#[test]
fn append() {
    let mut b = builder::builder_new();
    builder::builder_add(&mut b, b"cat");
    assert_eq!(builder::builder_finish(&b), b"*cat");
}
"#,
    );
    cargo(&link, &["test"], true);
    cargo(&link, &["build", "--release"], true);
    write(
        root.join("host.c"),
        r#"#include "api.h"
#include <assert.h>
#include <string.h>
int main(void) {
    struct Builder *b = builder_new();
    builder_add(b, (const uint8_t *)"cat", 3);
    assert(builder_finish(b).len == 4);
    assert(memcmp(builder_finish(b).ptr, "*cat", 4) == 0);
    builder_free(b);
}
"#,
    );
    run(
        Command::new("cc").current_dir(root).args([
            "-std=c11",
            "-Werror",
            "-Ibuilder-out/builder",
            "host.c",
            "target/release/libbuilder_client.a",
            "-lm",
            "-lpthread",
            "-ldl",
            "-o",
            "host",
        ]),
        true,
    );
    run(&mut Command::new(root.join("host")), true);
    // Without a destructor, only the C host can take ownership.
    let linear = program.replace("derive(Drop)", "derive(!Discard)").replace(
        "pub extern fn builder_free(_b: Box<Builder, Malloc>) {}",
        "",
    );
    write(root.join("builder/src/lib.prvb"), linear);
    run(&mut command(root, "builder"), true);
    let generated = fs::read_to_string(out.join("builder/src/lib.rs")).unwrap();
    assert!(
        generated.contains("pub(crate) fn builder_new("),
        "{generated}"
    );
    assert!(
        generated.contains("pub(crate) fn builder_add("),
        "{generated}"
    );
}

#[cfg(all(
    target_pointer_width = "64",
    any(
        all(target_arch = "x86_64", target_os = "linux"),
        all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))
    )
))]
#[test]
fn linear_handles() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let program = r#"use std::boxed::Box;
use std::ffi::Foreign;
use std::perm::{Abort, Heap};
use std::vec::Vec;

import c "host.h" {
    pub trusted "the host allocates each payload once" struct payload;
    trusted "makes an owned payload" fn make_payload() -> Foreign<payload> needs(&Heap, &Abort);
    trusted "destroys a payload" fn free_payload(p: Foreign<payload>);
}

#[derive(!Discard)]
pub struct Handle {
    buffer: Vec<u8, Malloc>,
    inner: Foreign<payload>,
}

pub extern fn create() -> Box<Handle, Malloc> needs(&Heap, &Abort) {
    Box::new(Handle { buffer: Vec::new(), inner: make_payload() }).or_abort()
}

pub extern fn view(b: &Handle) -> &payload {
    b.inner.get()
}

fn end<T>(v: Vec<T, Malloc>) {
    let mut v = v;
    v.clear();
    v.deinit();
}

pub extern fn finish(b: Box<Handle, Malloc>) {
    let Handle { buffer, inner } = b.into_inner();
    end(buffer);
    free_payload(inner);
}
"#;
    fixture(
        root,
        "handles",
        &[
            ("lib.prvb", program),
            (
                "host.h",
                r#"
struct payload;
struct payload *make_payload(void);
void free_payload(struct payload *p);
"#,
            ),
        ],
    );
    run(&mut command(root, "handles"), true);
    let out = root.join("handles-out");
    let report = fs::read_to_string(out.join("report.json")).unwrap();
    assert!(
        report.contains("c-api available") && report.contains("!Discard"),
        "{report}"
    );
    let link = root.join("link");
    write(
        link.join("Cargo.toml"),
        r#"[package]
name = "consumer"
version = "1.0.0"
edition = "2024"

[lib]
crate-type = ["staticlib"]

[profile.release]
panic = "abort"

[dependencies]
handles = { path = "../handles-out/handles", features = ["c-api"] }
"#,
    );
    write(
        link.join("src/lib.rs"),
        "pub use handles::{create, view, finish, Handle};",
    );
    let failure = cargo(&link, &["check"], false);
    for item in ["create", "view", "finish", "Handle"] {
        assert!(
            failure.contains(&format!("`{item}` is private")),
            "{failure}"
        );
    }
    // The same client must compile if the printer loses its visibility
    // restrictions. Leave the C host the original, checked version.
    let path = out.join("handles/src/lib.rs");
    let original = fs::read_to_string(&path).unwrap();
    write(&path, original.replace("pub(crate)", "pub"));
    cargo(&link, &["check"], true);
    write(&path, original);
    write(link.join("src/lib.rs"), "extern crate handles;");
    cargo(&link, &["build", "--release"], true);
    write(
        root.join("host.c"),
        r#"#include "api.h"
#include "host.h"
#include <assert.h>
struct payload { int alive; };
static struct payload value;
struct payload *make_payload(void) {
    assert(!value.alive);
    value.alive=1;
    return &value;
}
void free_payload(struct payload *p) {
    assert(p == &value && p->alive);
    p->alive = 0;
}
int main(void) {
    struct Handle *b = create();
    assert(view(b) == &value && value.alive);
    finish(b);
    assert(!value.alive);
}
"#,
    );
    run(
        Command::new("cc").current_dir(root).args([
            "-std=c11",
            "-Werror",
            "-Ihandles-out/handles",
            "-Ihandles/src",
            "host.c",
            "target/release/libconsumer.a",
            "-lm",
            "-lpthread",
            "-ldl",
            "-o",
            "host",
        ]),
        true,
    );
    run(&mut Command::new(root.join("host")), true);
}
