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

/// Hash the compiler inputs relative to the checkout. The caller registers
/// the same roots with Cargo so a new file also triggers recomputation.
pub fn compute(repository: &Path, mut watch: impl FnMut(&Path)) -> [u8; 32] {
    let compiler = repository.join("compiler");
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
        watch(root);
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
    *hash.finalize().as_bytes()
}
