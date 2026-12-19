//! Embed the source of the standard library, `std/` at the top of the
//! repository, and of the crate below it, `foundation/`, so that the
//! compiler carries the libraries it was built with.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

fn visit(dir: &Path, prefix: &str, out: &mut Vec<(String, PathBuf)>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", dir.display()))
        .map(|e| e.expect("a directory entry"))
        .collect();
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        let path = entry.path();
        let name = entry.file_name().to_string_lossy().to_string();
        if path.is_dir() {
            visit(&path, &format!("{prefix}{name}/"), out);
        } else if path.extension().is_some_and(|e| e == "prvb") {
            out.push((format!("{prefix}{name}"), path));
        }
    }
}

/// The `.prvb` files under `dir` at the top of the repository, as a static
/// table named `name`.
fn embed(here: &Path, dir: &str, name: &str, out: &mut String) {
    let root = here.join("../../..").join(dir);
    let root = root
        .canonicalize()
        .unwrap_or_else(|e| panic!("cannot find {dir} at {}: {e}", root.display()));
    println!("cargo:rerun-if-changed={}", root.display());
    let mut files = Vec::new();
    visit(&root, "", &mut files);
    writeln!(out, "pub static {name}: &[(&str, &str)] = &[").expect("writing to a string");
    for (rel, path) in &files {
        writeln!(
            out,
            "    ({rel:?}, include_str!({:?})),",
            path.display().to_string()
        )
        .expect("writing to a string");
    }
    out.push_str("];\n");
}

fn main() {
    let here = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").expect("set by cargo"));
    let mut out = String::new();
    embed(&here, "std", "FILES", &mut out);
    // `foundation` (RFC 0082), the crate below `std`.
    embed(&here, "foundation", "FOUNDATION_FILES", &mut out);
    let dest = PathBuf::from(std::env::var("OUT_DIR").expect("set by cargo")).join("files.rs");
    std::fs::write(&dest, out).unwrap_or_else(|e| panic!("cannot write {}: {e}", dest.display()));
}
