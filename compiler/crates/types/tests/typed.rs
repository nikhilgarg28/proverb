//! The typed trees handed to elaboration (`proverb-typed`).

use proverb_resolve::{PackageSource, resolve};
use proverb_types::{check_with_locals, typed_out};
use std::fs;
use std::path::PathBuf;

fn here() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// Each `tests/typed/*.prvb` is one package; its trees, or why a
/// declaration has none, are recorded beside it as `.json`. Run with
/// `BLESS=1` to record what is produced now.
#[test]
fn typed_trees_are_as_recorded() {
    let mut wrong = Vec::new();
    let mut cases: Vec<PathBuf> = fs::read_dir(here().join("tests/typed"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "prvb"))
        .collect();
    cases.sort();
    assert!(!cases.is_empty());
    for case in cases {
        // A file is a package of one module, as a script is (RFC 0026).
        let resolved = resolve(vec![PackageSource::read(&case).unwrap()]);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let mut out = String::new();
        for (_, tree) in typed_out::emit_all(&resolved, &checked) {
            match tree {
                Ok(decl) => out += &serde_json::to_string_pretty(&decl).unwrap(),
                Err(why) => out += &format!("no tree: node {}: {}", why.node, why.what),
            }
            out.push('\n');
        }
        let recorded = case.with_extension("json");
        if std::env::var_os("BLESS").is_some() {
            fs::write(&recorded, &out).unwrap();
        } else if fs::read_to_string(&recorded).unwrap_or_default() != out {
            wrong.push(format!("{}: differs; produced:\n{out}", recorded.display()));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
