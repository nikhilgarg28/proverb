//! Compute a build-time revision for a compiler stage with a known set of inputs.
use std::{env, fs, path::Path, process::Command};

fn field(hash: &mut blake3::Hasher, bytes: &[u8]) {
    hash.update(&(bytes.len() as u64).to_le_bytes());
    hash.update(bytes);
}

fn tree(hash: &mut blake3::Hasher, path: &Path) {
    println!("cargo::rerun-if-changed={}", path.display());
    if path.is_dir() {
        let mut children: Vec<_> = fs::read_dir(path)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        children.sort();
        for child in children {
            tree(hash, &child);
        }
    } else {
        field(hash, path.as_os_str().as_encoded_bytes());
        field(hash, &fs::read(path).unwrap());
    }
}

pub fn emit(domain: &str, variable: &str, extra: &[&str]) {
    emit_with_sources(domain, variable, &["src"], extra)
}

pub fn emit_with_sources(domain: &str, variable: &str, sources: &[&str], extra: &[&str]) {
    // Custom code generators or rustc flags may add inputs outside the crate.
    // Use the executing tool identity for those builds.
    for name in [
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
        "CARGO_ENCODED_RUSTFLAGS",
    ] {
        println!("cargo::rerun-if-env-changed={name}");
        if env::var_os(name).is_some_and(|v| !v.is_empty()) {
            return;
        }
    }
    let mut hash = blake3::Hasher::new_derive_key(domain);
    for path in [
        "../../stage_revision.rs",
        "build.rs",
        "Cargo.toml",
        "../../Cargo.toml",
        "../../Cargo.lock",
    ]
    .into_iter()
    .chain(sources.iter().copied())
    .chain(extra.iter().copied())
    {
        tree(&mut hash, Path::new(path));
    }
    let version = Command::new(env::var_os("RUSTC").unwrap())
        .arg("-vV")
        .output()
        .unwrap();
    assert!(version.status.success());
    field(&mut hash, &version.stdout);
    let mut config: Vec<_> = env::vars_os()
        .filter(|(key, _)| {
            let Some(key) = key.to_str() else {
                return false;
            };
            key.starts_with("CARGO_CFG_")
                || key.starts_with("CARGO_FEATURE_")
                || matches!(key, "PROFILE" | "OPT_LEVEL" | "DEBUG" | "TARGET")
        })
        .collect();
    config.sort();
    for (key, value) in config {
        field(&mut hash, key.as_encoded_bytes());
        field(&mut hash, value.as_encoded_bytes());
    }
    println!("cargo::rustc-env={variable}={}", hash.finalize().to_hex());
}
