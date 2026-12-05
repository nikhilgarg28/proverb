//! Compare parsed configuration predicates with the executable Lean reference.

use proverb_syntax::configuration::{Atom, Configuration, parse_predicate};
use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};

fn atom_json(a: &Atom) -> Value {
    match a {
        Atom::Flag(name) => json!({"flag": {"name": name}}),
        Atom::Value(key, value) => json!({"value": {"key": key, "value": value}}),
    }
}

fn next(seed: &mut u64) -> usize {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
    (*seed >> 32) as usize
}

// Generate text and the independent typed input without reading the Rust parser's
// result. Each generated atom can be undeclared, declared-but-unset, or enabled.
fn predicate(seed: &mut u64, atoms: &[(String, Atom)], depth: usize) -> (String, Value) {
    match if depth == 0 {
        next(seed) % 3
    } else {
        next(seed) % 6
    } {
        0 => ("true".into(), json!({"literal": {"value": true}})),
        1 => ("false".into(), json!({"literal": {"value": false}})),
        2 => {
            let (name, atom) = &atoms[next(seed) % atoms.len()];
            (name.clone(), json!({"atom": {"option": atom_json(atom)}}))
        }
        3 => {
            let (text, child) = predicate(seed, atoms, depth - 1);
            (format!("not({text},)"), json!({"not": {"child": child}}))
        }
        n => {
            let name = if n == 4 { "all" } else { "any" };
            let children: Vec<_> = (0..next(seed) % 4)
                .map(|_| predicate(seed, atoms, depth - 1))
                .collect();
            let (texts, values): (Vec<_>, Vec<_>) = children.into_iter().unzip();
            (
                format!("{name}({})", texts.join(", ")),
                json!({name: {"children": values}}),
            )
        }
    }
}

pub fn compare(root: &Path) -> bool {
    let exe = root.join("lean/.lake/build/bin/reference");
    if !exe.is_file() {
        eprintln!("error: build the Lean reference with `cd lean && lake build reference`");
        return false;
    }
    let dir = root.join("compiler/target/reference");
    let result = (|| -> Result<(), Box<dyn std::error::Error>> {
        fs::create_dir_all(&dir)?;
        let input = dir.join("configuration.in.json");
        let output = dir.join("configuration.out.json");
        let atoms = [
            ("test".into(), Atom::Flag("test".into())),
            ("unix".into(), Atom::Flag("unix".into())),
            ("unknown".into(), Atom::Flag("unknown".into())),
            (
                "feature = r#\"fast\"#".into(),
                Atom::Value("feature".into(), "fast".into()),
            ),
            (
                "feature = \"missing\"".into(),
                Atom::Value("feature".into(), "missing".into()),
            ),
        ];
        let mut seed = 20261204;
        let mut requests = Vec::new();
        let mut expected = Vec::new();
        for _ in 0..1024 {
            let mut c = Configuration::default();
            for (_, a) in &atoms {
                let standing = next(&mut seed) % 3;
                if standing > 0 {
                    c.declared.insert(a.clone());
                }
                if standing == 2 {
                    c.enabled.insert(a.clone());
                }
            }
            let (text, p) = predicate(&mut seed, &atoms, 4);
            let parsed = parse_predicate(&text)?;
            expected.push((
                text,
                match c.evaluate(&parsed) {
                    Ok(selected) => json!({"selected": selected}),
                    Err(a) => json!({"error": {"unknown": {"option": atom_json(a)}}}),
                },
            ));
            requests.push(json!({
                "configuration": {
                    "declared": c.declared.iter().map(atom_json).collect::<Vec<_>>(),
                    "enabled": c.enabled.iter().map(atom_json).collect::<Vec<_>>(),
                },
                "predicate": p,
            }));
        }
        fs::write(&input, serde_json::to_vec(&requests)?)?;
        if !Command::new(exe)
            .arg("configuration")
            .arg(&input)
            .arg(&output)
            .status()?
            .success()
        {
            return Err("Lean configuration reference exited unsuccessfully".into());
        }
        let actual: Vec<Value> = serde_json::from_slice(&fs::read(output)?)?;
        if actual.len() != expected.len() {
            return Err("Lean configuration reference returned a different case count".into());
        }
        for (i, ((text, expected), actual)) in expected.into_iter().zip(actual).enumerate() {
            if expected != actual {
                return Err(format!("case {i} `{text}`: Rust {expected}, Lean {actual}").into());
            }
        }
        println!(
            "configuration: {} predicates, 0 disagreements",
            requests.len()
        );
        Ok(())
    })();
    if let Err(error) = result {
        eprintln!("configuration comparison: {error}");
        false
    } else {
        true
    }
}
