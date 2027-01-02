//! Change one input at a time without editing the checkout.
#[path = "../stamp.rs"]
mod stamp;
use std::{fs, path::Path};

const INPUTS: &[&str] = &[
    "std/prim.prvb",
    "foundation/lib.prvb",
    "std/prim.template",
    "litmus-chapter13/prelude.json",
    "compiler/Cargo.toml",
    "compiler/Cargo.lock",
    "compiler/crates/core/src/lib.rs",
    "compiler/crates/elab/src/from_typed.rs",
    "compiler/crates/erase/src/ir.rs",
    "compiler/crates/types/Cargo.toml",
    "compiler/crates/sysroot/build.rs",
    "compiler/crates/std/build.rs",
    "compiler/crates/resolve/src/lib.rs",
    "compiler/crates/store/src/lib.rs",
    "compiler/crates/target_config/src/lib.rs",
    "compiler/crates/syntax/src/lib.rs",
    "compiler/crates/new_dependency/src/lib.rs",
];

fn key(root: &Path) -> [u8; 32] {
    stamp::compute(root, |_| {})
}

#[test]
fn library_stamp_tracks_inputs_and_only_inputs() {
    let first = tempfile::tempdir().unwrap();
    let second = tempfile::tempdir().unwrap();
    let root = first.path();
    for (a, b) in INPUTS.iter().zip(INPUTS.iter().rev()) {
        for path in [root.join(a), second.path().join(b)] {
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, "one").unwrap();
        }
    }
    let mut watched = Vec::new();
    let original = stamp::compute(root, |p| watched.push(p.to_owned()));
    assert_eq!(key(second.path()), original, "location and creation order");
    for name in INPUTS {
        let path = root.join(name);
        assert!(
            watched.iter().any(|p| path.starts_with(p)),
            "Cargo missed {name}"
        );
        fs::write(&path, "two").unwrap();
        assert_ne!(key(root), original, "{name}");
        fs::write(path, "one").unwrap();
    }
    for name in [
        "std/README.md",
        "compiler/crates/driver/src/main.rs",
        "compiler/crates/backend_c/src/lib.rs",
    ] {
        let path = root.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, "two").unwrap();
        assert_eq!(key(root), original, "{name}");
    }
    let extra = root.join("std/extra.prvb");
    fs::write(&extra, "one").unwrap();
    let added = key(root);
    assert_ne!(added, original);
    fs::rename(extra, root.join("std/other.prvb")).unwrap();
    assert_ne!(key(root), added);
}
