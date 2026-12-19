//! Embed the source of the standard library, `std/` at the top of the
//! repository, and of the crate below it, `foundation/`, so that the
//! compiler carries the libraries it was built with.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

fn visit(dir: &Path, prefix: &str, out: &mut Vec<String>) {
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
            out.push(format!("{prefix}{name}"));
        }
    }
}

// Cargo runs build scripts from the package root. Keep watched paths
// relative so sharing a target between worktrees cannot pin one checkout.
fn embed(dir: &str, name: &str, out: &mut String) {
    let root = Path::new("../../..").join(dir);
    println!("cargo:rerun-if-changed={}", root.display());
    let mut files = Vec::new();
    visit(&root, "", &mut files);
    writeln!(out, "pub static {name}: &[(&str, &str)] = &[").expect("writing to a string");
    for rel in files {
        let source = format!("/../../../{dir}/{rel}");
        writeln!(
            out,
            r#"    ({rel:?}, include_str!(concat!(env!("CARGO_MANIFEST_DIR"), {source:?}))),"#
        )
        .expect("writing to a string");
    }
    out.push_str("];\n");
}

fn main() {
    let mut out = String::new();
    embed("std", "FILES", &mut out);
    // `foundation` (RFC 0082), the crate below `std`.
    embed("foundation", "FOUNDATION_FILES", &mut out);
    let dest = PathBuf::from(std::env::var("OUT_DIR").expect("set by cargo")).join("files.rs");
    std::fs::write(&dest, out).unwrap_or_else(|e| panic!("cannot write {}: {e}", dest.display()));
}
