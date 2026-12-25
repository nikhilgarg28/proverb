//! Give Lean's kernel every logical declaration std is admitted with, proofs
//! included (`lean/Proverb/ProofLibrary.lean`, run as `proof-library`).
//!
//! `diff-proof` compares verdicts on small terms, each in a new environment.
//! Here Lean checks what one environment ends up with after all the
//! library's definitions, whichever worker checked them and whatever the
//! kernel remembered on the way: a wrong proof that got in is refused.
//!
//! The proofs inside function bodies are not here: the kernel checks those
//! one at a time and keeps none.
use proverb_core::chapter13 as c;
use proverb_core::proof_kernel::{Declarations, Definition, Term, stored};
use proverb_store::terms::Store;
use proverb_target::Target;
use serde_json::{Value, json};
use std::fs;
use std::path::Path;
use std::process::Command;

pub fn compare(root: &Path) -> bool {
    match run(root) {
        Ok(accepted) => accepted,
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}

fn run(root: &Path) -> Result<bool, String> {
    let lean = root.join("lean");
    let executable = lean.join(".lake/build/bin/proof-library");
    if !executable.is_file() {
        return Err("build the Lean side first: cd lean && lake build proof-library".to_string());
    }
    let dir = root.join("compiler/target/proof-library");
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let (_, _, logic) = proverb_sysroot::elaborated(&mut c::new_store(), Target::LITTLE_64, 0)?;
    let (terms, declarations) = written(&logic.declarations())?;
    let paths = [dir.join("std.terms"), dir.join("std.json")];
    fs::write(&paths[0], terms).map_err(|e| e.to_string())?;
    fs::write(&paths[1], declarations.to_string()).map_err(|e| e.to_string())?;
    // `lake env`, for Lean to find its own library
    let status = Command::new("lake")
        .current_dir(&lean)
        .arg("env")
        .arg(&executable)
        .args(&paths)
        .status()
        .map_err(|e| format!("lake: {e}"))?;
    Ok(status.success())
}

/// The declarations' terms as one stored store, and the declarations with
/// each term as its id there.
fn written(declarations: &Declarations<'_>) -> Result<(Vec<u8>, Value), String> {
    let mut st = Store::new();
    let mut put = |t: &Term| stored::intern(&mut st, t).map(|id| id.0);
    let mut inductives = vec![];
    for i in declarations.inductives {
        let ty = put(&i.r#type)?;
        let mut ctors = vec![];
        for c in &i.ctors {
            ctors.push(json!({"name": c.name, "type": put(&c.r#type)?}));
        }
        inductives.push(json!({
            "name": i.name, "params": i.params, "type": ty, "ctors": ctors, "after": i.after,
        }));
    }
    let mut definition = |d: &Definition| -> Result<Value, String> {
        Ok(json!({
            "name": d.name,
            "type": put(&d.r#type)?,
            "value": put(&d.value)?,
            "opaqueBody": d.opaque_body,
        }))
    };
    let mut definitions = vec![];
    for d in declarations.definitions {
        definitions.push(definition(d)?);
    }
    // `False`, from a proof of something else: of `True`, and the library's
    // last one
    let last = declarations.definitions.iter().rev();
    let last = last.map(|d| &d.name).next().ok_or("std defines nothing")?;
    let mut wrong = vec![];
    for (name, proof) in [("wrong.True", "True.intro"), ("wrong.last", last)] {
        wrong.push(definition(&Definition {
            name: name.into(),
            r#type: constant("False").into(),
            value: constant(proof).into(),
            opaque_body: true,
        })?);
    }
    let all = json!({
        "inductives": inductives,
        "definitions": definitions,
        "reserved": declarations.reserved,
        "wrong": wrong,
    });
    Ok((st.write(), all))
}

fn constant(name: &str) -> Term {
    Term::Constant {
        name: name.into(),
        levels: vec![],
    }
}
