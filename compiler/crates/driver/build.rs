//! Collects the pages of `diagnostics/` so that `proverb explain` can print them.

use std::fmt::Write;
use std::path::PathBuf;

#[path = "../../abort_messages.rs"]
mod abort_messages;
#[path = "../../stage_revision.rs"]
mod stage_revision;

fn main() {
    frontend_revision();
    native_revision();
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux")
        && std::env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("x86_64")
    {
        let out = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
        println!("cargo::rerun-if-changed=../../abort_messages.rs");
        println!("cargo::rerun-if-changed=../backend_cranelift/src/abort_messages.txt");
        abort_messages::assemble(&out);
        for (source, target) in [
            ("src/test_start_x86_64.S", "test-start.o"),
            ("src/dev_abort_x86_64.S", "dev-abort.o"),
        ] {
            println!("cargo::rerun-if-changed={source}");
            let objects = cc::Build::new()
                .cargo_metadata(false)
                .debug(false)
                .include(&out)
                .file(source)
                .compile_intermediates();
            std::fs::copy(&objects[0], out.join(target)).unwrap();
        }
    }
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("macos")
        && std::env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("aarch64")
    {
        let out = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
        let source = "src/test_launcher.c";
        println!("cargo::rerun-if-changed={source}");
        let objects = cc::Build::new()
            .cargo_metadata(false)
            .debug(false)
            .opt_level(0)
            .flag("-mmacosx-version-min=11.0")
            .define("PROVERB_APPLE_TEST_LAUNCHER", None)
            .file(source)
            .compile_intermediates();
        std::fs::copy(&objects[0], out.join("test-start.o")).unwrap();
    }
    for name in [
        "ARCH",
        "OS",
        "FAMILY",
        "ENV",
        "ABI",
        "VENDOR",
        "FEATURE",
        "HAS_ATOMIC",
    ] {
        let value = std::env::var(format!("CARGO_CFG_TARGET_{name}")).unwrap_or_default();
        println!("cargo::rustc-env=PROVERB_CFG_TARGET_{name}={value}");
    }
    let dir =
        PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap()).join("../../../diagnostics");
    println!("cargo::rerun-if-changed={}", dir.display());
    let mut pages: Vec<(String, PathBuf)> = std::fs::read_dir(&dir)
        .map(|entries| {
            entries
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.extension().is_some_and(|x| x == "md"))
                .filter_map(|p| {
                    let stem = p.file_stem()?.to_string_lossy().to_string();
                    let is_code = stem.len() == 5
                        && stem.starts_with('P')
                        && stem[1..].bytes().all(|b| b.is_ascii_digit());
                    is_code.then_some((stem, p))
                })
                .collect()
        })
        .unwrap_or_default();
    pages.sort();
    let mut out = String::from("[\n");
    for (code, path) in pages {
        let path = path.canonicalize().unwrap();
        let _ = writeln!(
            out,
            "    ({code:?}, include_str!({:?})),",
            path.display().to_string()
        );
    }
    out.push(']');
    let dest = PathBuf::from(std::env::var("OUT_DIR").unwrap()).join("pages.rs");
    std::fs::write(dest, out).unwrap();
}

// Frontend snapshots include successful source proofs and test registration.
// Hash their complete local implementation closure, including the embedded std.
fn frontend_revision() {
    let mut inputs = vec![
        "../syntax/src",
        "../syntax/Cargo.toml",
        "../syntax/build.rs",
        "../resolve/src",
        "../resolve/Cargo.toml",
        "../types/src",
        "../types/Cargo.toml",
        "../core/src",
        "../core/Cargo.toml",
        "../core/build.rs",
        "../target_config/src",
        "../target_config/Cargo.toml",
        "../std/src",
        "../std/Cargo.toml",
        "../std/build.rs",
        "../../../std",
    ];
    stage_revision::emit(
        "Proverb module signatures and typed bodies v1",
        "PROVERB_TYPED_REVISION",
        &["src/cache.rs"],
        &inputs,
    );
    inputs.extend(["../elab/src", "../elab/Cargo.toml"]);
    stage_revision::emit(
        "Proverb lowered bodies and source proofs v1",
        "PROVERB_LOWERED_REVISION",
        &["src/cache.rs"],
        &inputs,
    );
    inputs.extend(["../package/src", "../package/Cargo.toml"]);
    stage_revision::emit(
        "Proverb selected frontend snapshot v1",
        "PROVERB_FRONTEND_REVISION",
        &[
            "src/build_options.rs",
            "src/cache.rs",
            "src/dependency_trust.rs",
            "src/manifest.rs",
            "src/manifest",
            "src/package_graph.rs",
            "src/pipeline.rs",
            "src/testing.rs",
        ],
        &inputs,
    );
}

fn native_revision() {
    stage_revision::emit(
        "Proverb Cranelift object and stencil v1",
        "PROVERB_NATIVE_REVISION",
        &[
            "src/build.rs",
            "src/build_options.rs",
            "src/cache.rs",
            "src/native_inputs.rs",
        ],
        &[
            "../backend_cranelift/src",
            "../backend_cranelift/Cargo.toml",
            "../codegen/src",
            "../codegen/Cargo.toml",
            "../erase/src",
            "../erase/Cargo.toml",
            "../core/src",
            "../core/Cargo.toml",
            "../core/build.rs",
            "../target_config/src",
            "../target_config/Cargo.toml",
        ],
    );
}
