//! The stamp of the checked standard library: a digest of everything that
//! can change what `proverb_sysroot::build` makes. That is the standard
//! library's source (`std/` and `foundation/`), every compiler crate whose code runs to make
//! it, and `Cargo.lock`. A library stored under another stamp is rebuilt,
//! never used; a change elsewhere (code generation, the driver) keeps it.
//!
//! The crates downstream of the library are listed to be left out, so a
//! new crate is in the stamp until it is listed here: a forgotten entry
//! rebuilds the library more often than needed, never less.

use std::path::{Path, PathBuf};

/// Crates no part of the library's making runs. Each reads the library or
/// is unrelated to it.
const DOWNSTREAM: &[&str] = &[
    "backend_c",
    "backend_cranelift",
    "backend_llvm",
    "codegen",
    "driver",
    "erase",
    "package",
    "testkit",
];

fn files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", dir.display()))
        .map(|e| e.expect("a directory entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            files(&path, out);
        } else {
            out.push(path);
        }
    }
}

fn main() {
    let here = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").expect("set by cargo"));
    let compiler = here
        .join("../..")
        .canonicalize()
        .expect("the compiler workspace");
    let repository = compiler.parent().expect("the repository");
    let sources = repository.join("std");
    let mut roots = vec![
        sources.clone(),
        repository.join("foundation"),
        repository.join("litmus-chapter13/prelude.json"),
        compiler.join("Cargo.toml"),
        compiler.join("Cargo.lock"),
    ];
    let mut crates: Vec<_> = std::fs::read_dir(compiler.join("crates"))
        .expect("the compiler's crates")
        .map(|e| e.expect("a directory entry").path())
        .filter(|p| p.is_dir())
        .filter(|p| {
            !DOWNSTREAM
                .iter()
                .any(|d| p.file_name().is_some_and(|n| n == *d))
        })
        .collect();
    crates.sort();
    roots.extend(crates);
    let mut hash = blake3::Hasher::new();
    for root in &roots {
        println!("cargo:rerun-if-changed={}", root.display());
        let mut all = Vec::new();
        if root.is_dir() {
            files(root, &mut all);
        } else {
            all.push(root.clone());
        }
        // of `std/`, only what `proverb-std` embeds: its documentation
        // changes no library
        if root == &sources {
            all.retain(|f| {
                f.extension()
                    .is_some_and(|e| e == "prvb" || e == "template")
            });
        }
        for file in all {
            let name = file
                .strip_prefix(repository)
                .expect("inside the repository");
            let bytes = std::fs::read(&file)
                .unwrap_or_else(|e| panic!("cannot read {}: {e}", file.display()));
            // name and contents, each with its length: no two trees collide
            for part in [name.to_string_lossy().as_bytes(), &bytes] {
                hash.update(&(part.len() as u64).to_le_bytes());
                hash.update(part);
            }
        }
    }
    let out = PathBuf::from(std::env::var("OUT_DIR").expect("set by cargo"));
    std::fs::write(
        out.join("stamp.rs"),
        format!("{:?}", hash.finalize().as_bytes()),
    )
    .expect("the stamp is written");
}
