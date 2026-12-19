//! Embed the source of the standard library, `std/` at the top of the
//! repository, so that the compiler carries the library it was built with.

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

fn main() {
    // Cargo runs build scripts from the package root. A shared target
    // directory may have last been built in a different worktree.
    // Keep the watched directory relative to the current manifest and
    // let rustc resolve each source path when it compiles the library.
    let root = Path::new("../../../std");
    println!("cargo:rerun-if-changed={}", root.display());
    let mut files = Vec::new();
    visit(root, "", &mut files);
    let mut out = String::from("pub static FILES: &[(&str, &str)] = &[\n");
    for rel in files {
        let source = format!("/{}/{rel}", root.display());
        writeln!(
            out,
            r#"    ({rel:?}, include_str!(concat!(env!("CARGO_MANIFEST_DIR"), {source:?}))),"#
        )
        .expect("writing to a string");
    }
    out.push_str("];\n");
    let dest = PathBuf::from(std::env::var("OUT_DIR").expect("set by cargo")).join("files.rs");
    std::fs::write(&dest, out).unwrap_or_else(|e| panic!("cannot write {}: {e}", dest.display()));
}
