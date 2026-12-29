//! RFC 0183. Run each package in a separate scope with one standard library.
use proverb_resolve::{PackageSource, resolve};
use proverb_types::check;
#[test]
fn decided_cases() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../litmus-packages/guarded-methods");
    let mut programs = String::new();
    let mut cases = Vec::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let v: serde_json::Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        let name = format!("case{}", cases.len());
        let code = v["files"]["app/src/lib.prvb"].as_str().unwrap();
        programs.push_str(&format!("// file: {name}/lib.prvb\n{code}\n"));
        cases.push((name, path, v));
    }
    assert_eq!(cases.len(), 19);
    let resolved = resolve(PackageSource::from_example(&programs));
    let checked = check(&resolved, 1);
    let rendered = resolved.render() + &checked.render(&resolved);
    let mut failed = vec![];
    for (name, path, v) in cases {
        let errors: Vec<_> = rendered
            .split("error[")
            .skip(1)
            .filter(|d| d.contains(&format!("{name}/lib.prvb:")))
            .collect();
        match v["error"]["contains"].as_str() {
            Some(reason) if errors.iter().any(|e| e.contains(reason)) => (),
            None if errors.is_empty() => (),
            _ => failed.push(path),
        }
    }
    assert!(failed.is_empty(), "{failed:?}\n{rendered}");
}
