//! The examples of bounds on associated types (RFC 0099), by what the type
//! checker says of each.

use proverb_resolve::{PackageSource, resolve};
use proverb_types::check;

/// The examples whose error a later stage finds: an implementation whose
/// law is built from itself is well typed (`core.check.trait.acyclic`).
const LATER: &[&str] = &[
    "law-from-each-other",
    "law-from-item-bound",
    "law-from-itself",
    "law-through-helper",
];

#[test]
fn examples_are_judged_as_the_rules_say() {
    let dir = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../litmus-packages/projected-bounds"
    );
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    paths.sort();
    assert!(!paths.is_empty());
    let mut wrong = Vec::new();
    for path in paths {
        let name = path.file_stem().unwrap().to_str().unwrap();
        let case: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
        let text = case["files"]["app/src/lib.prvb"].as_str().unwrap();
        let resolved = resolve(PackageSource::from_example(text));
        let checked = check(&resolved, 1);
        let errors = resolved.errors() + checked.errors();
        let shown = resolved.render() + &checked.render(&resolved);
        let right = match name.strip_suffix(".reject") {
            Some(name) if !LATER.contains(&name) => {
                errors > 0 && shown.contains(case["error"]["contains"].as_str().unwrap())
            }
            _ => errors == 0,
        };
        if !right {
            wrong.push(format!("{name}:\n{shown}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
