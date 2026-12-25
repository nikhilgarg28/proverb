//! Compare module/receiver body authority on resolved identities. This is a
//! policy comparison, not proof of source-to-core preservation.
use proverb_resolve::{ModuleId, PackageSource, resolve};
use proverb_types::logical_access::{Constructor, Context, access};
use serde_json::json;
use std::{fs, path::Path, process::Command};

pub fn compare(root: &Path) -> bool {
    let resolved = resolve(PackageSource::from_example(
        "// file: first/root.prvb\n// file: first/child/a.prvb\n// file: first/child/grandchild/b.prvb\n// file: first/sibling/c.prvb\n// file: second/root.prvb\n// file: second/child/a.prvb\n",
    ));
    let world = &resolved.world;
    let mut parents = vec![None; world.modules.len()];
    for (id, module) in world.modules.iter().enumerate() {
        for child in module.children.values() {
            parents[child.0 as usize] = Some(id);
        }
    }
    let modules = world
        .modules
        .iter()
        .enumerate()
        .map(|(i, m)| json!({"unit": m.package.0, "parent": parents[i]}))
        .collect::<Vec<_>>();
    let receivers = [
        None,
        Some(Constructor::Declaration(7)),
        Some(Constructor::Declaration(8)),
        Some(Constructor::StructuralModel(7)),
        Some(Constructor::StructuralModel(8)),
        Some(Constructor::Integer(proverb_types::IntTy::Usize)),
        Some(Constructor::Float(32)),
        Some(Constructor::Tuple(0)),
        Some(Constructor::Tuple(2)),
    ];
    let receiver = |r: Option<Constructor>| match r {
        None => serde_json::Value::Null,
        Some(Constructor::Declaration(id)) => json!({"declaration":{"id":id}}),
        Some(Constructor::StructuralModel(id)) => json!({"structuralModel":{"id":id}}),
        Some(Constructor::Tuple(arity)) => json!({"tuple":{"arity":arity}}),
        // The reference needs only distinct identities within this sample.
        Some(primitive) => {
            let id = receivers
                .iter()
                .position(|r| *r == Some(primitive))
                .unwrap();
            json!({"primitive":{"id":id}})
        }
    };
    let mut requests = vec![];
    let mut expected = vec![];
    for owner in 0..modules.len() {
        for caller in 0..modules.len() {
            for o in receivers {
                for c in receivers {
                    requests.push(json!({"modules": modules,
                "caller":{"module":caller,"receiver":receiver(c)},
                "owner":{"module":owner,"receiver":receiver(o)},
                "explicitBody":true,"checkedPure":true,"namedCall":true}));
                    expected.push(
                        access(
                            world,
                            Context {
                                module: ModuleId(caller as u32),
                                receiver: c,
                            },
                            Context {
                                module: ModuleId(owner as u32),
                                receiver: o,
                            },
                        )
                        .is_ok(),
                    );
                }
            }
        }
    }
    let directory = root.join("compiler/target/unfolding-reference");
    let result = (|| -> Result<(), Box<dyn std::error::Error>> {
        fs::create_dir_all(&directory)?;
        let input = directory.join("requests.json");
        let output = directory.join("results.json");
        fs::write(&input, serde_json::to_vec(&requests)?)?;
        let status = Command::new(root.join("lean/.lake/build/bin/reference"))
            .arg("unfolding")
            .arg(&input)
            .arg(&output)
            .status()?;
        if !status.success() {
            return Err("build the Lean reference with `lake build reference`".into());
        }
        let actual: Vec<bool> = serde_json::from_slice(&fs::read(output)?)?;
        if actual != expected {
            for (i, (a, b)) in actual.iter().zip(&expected).enumerate() {
                if a != b {
                    eprintln!("unfolding case {i}: Lean {a}, Rust {b}");
                }
            }
            return Err("logical body access differs from the reference".into());
        }
        println!(
            "logical unfolding: {} module/receiver access cases, 0 disagreements",
            expected.len()
        );
        Ok(())
    })();
    if let Err(error) = result {
        eprintln!("{error}");
        return false;
    }
    true
}
