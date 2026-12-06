//! Collects the pages of `diagnostics/` so that `proverb explain` can print them.

use std::fmt::Write;
use std::path::PathBuf;

fn main() {
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux")
        && std::env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("x86_64")
    {
        let source = "src/test_start_x86_64.S";
        println!("cargo::rerun-if-changed={source}");
        let objects = cc::Build::new()
            .cargo_metadata(false)
            .debug(false)
            .file(source)
            .compile_intermediates();
        let out = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());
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
