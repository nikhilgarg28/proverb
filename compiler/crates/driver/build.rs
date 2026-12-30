//! Collects the pages of `diagnostics/` so that `proverb explain` can print them,
//! and says where Jitter runs.

use std::fmt::Write;
use std::path::PathBuf;

fn main() {
    println!("cargo::rustc-check-cfg=cfg(jit)");
    let target = |fact: &str| std::env::var(format!("CARGO_CFG_TARGET_{fact}")).unwrap();
    if target("OS") == "linux" && target("ARCH") == "x86_64" {
        println!("cargo::rustc-cfg=jit");
    }
    if target("OS") == "linux" {
        // Each command starts this program. At a fixed address it has no
        // relocations to apply first, which took a millisecond.
        println!("cargo::rustc-link-arg-bins=-no-pie");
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
                        && (stem.starts_with('P') || stem.starts_with('W'))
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
