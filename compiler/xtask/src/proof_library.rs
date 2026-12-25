//! Give Lean's kernel every logical declaration std is admitted with, proofs
//! included, and every judgement that checking std's function bodies and
//! implementations rests on (`lean/Proverb/ProofLibrary.lean`, run as
//! `proof-library`).
//!
//! `diff-proof` compares verdicts on small terms, each in a new environment.
//! Here Lean checks what one environment ends up with after all the
//! library's definitions, whichever worker checked them and whatever the
//! kernel remembered on the way: a wrong proof that got in is refused.
//!
//! Bodies are checked once more here, from the finished library, since a
//! build keeps no judgements. What the kernel denies is not recorded.
use proverb_core::chapter13 as c;
use proverb_core::proof_kernel::{Declarations, Definition, Judgements, Term, stored};
use proverb_target::Target;
use serde_json::{Value, json};
use std::fs;
use std::path::Path;
use std::process::Command;

/// The declarations with a judgement that Lean's kernel doesn't finish: it
/// refuses none of them. See `issues/lean-unfinished-judgements.md`.
const UNFINISHED: &[&str] = &[
    "std::prim::impl#7401e0184f7628d95be906d7eae1c41fdec4a89c700894bebd441c1c9bd39f36::negative",
    "std::prim::impl#ea9a8141b57fc2e77b5554e58a3766db12e789213d10f3aff0bf51f44d1b86e8::negative",
    "std::prim::impl#fe67bbe80216210a786e07b89bd2ce17c847f65eee4873db0510cb62dd6cc9df::negative",
    "std::prim::impl#e2822ea62fa27715df08c8b938b015ef2dbe3a6d7b2429eae9fdc3bc3ae769d0::negative",
    "std::prim::impl#14467380913d0c930bbbfaa22e802b2b2ca38af2a07f07c5dc0b0f2440daea83::wrapping_sub",
    "std::prim::impl#14467380913d0c930bbbfaa22e802b2b2ca38af2a07f07c5dc0b0f2440daea83::overflowing_sub",
    "std::prim::impl#35b8c9854fe7912357b437c1542912dcccec30ccc33b5231c2ac7f0b86c4659f::not",
    "std::prim::impl#8a0ebd363ef26a1f95475216d15b4441a471af4e9e3fade3566bb0950a3fddcf::wrapping_sub",
    "std::prim::impl#8a0ebd363ef26a1f95475216d15b4441a471af4e9e3fade3566bb0950a3fddcf::overflowing_sub",
    "std::prim::impl#d1a7e8fb5b894992589f69d65eeb5075d13630243dd5fe8f6836779a77490fc3::not",
    "std::prim::impl#1e7882394ea4f2a5a51eedfbf5cf4e1f95e591f1533416c27b0df7e20135f41a::wrapping_sub",
    "std::prim::impl#1e7882394ea4f2a5a51eedfbf5cf4e1f95e591f1533416c27b0df7e20135f41a::overflowing_sub",
    "std::prim::impl#de7037d38e4fab0d00b27c54c5eb7f09d07eab8cbd504ee343d81d0b9400efd5::not",
    "std::prim::impl#3002f72b271c535156bf817bdfe6815e3a211ae9bf966f8a53741d314cfac338::wrapping_sub",
    "std::prim::impl#3002f72b271c535156bf817bdfe6815e3a211ae9bf966f8a53741d314cfac338::overflowing_sub",
    "std::prim::impl#6a7f198495270c50359d58dc7f3ac4062cfc345632f6dbac7c96236ef3cd176f::not",
    "std::prim::impl#0bcaef23b7126b9e6040b2ecc317a637388e4299ef5e19f484a4b2a35ab9e9ac::not",
];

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
    let mut st = c::new_store();
    let (program, _, logic) = proverb_sysroot::elaborated(&mut st, Target::LITTLE_64, 0)?;
    let judgements =
        c::check::judgements(&mut st, &program, logic.fork()).map_err(|e| e.to_string())?;
    let (terms, declarations) = written(&logic.declarations(), judgements)?;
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

/// The declarations' and judgements' terms as one stored store, and both
/// with each term as its id there.
fn written(
    declarations: &Declarations<'_>,
    judgements: Judgements,
) -> Result<(Vec<u8>, Value), String> {
    let mut st = judgements.store;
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
    let judgements: Vec<_> = judgements
        .list
        .iter()
        .map(|j| json!({"at": j.at, "term": j.term.0, "type": j.r#type.0}))
        .collect();
    let all = json!({
        "inductives": inductives,
        "definitions": definitions,
        "reserved": declarations.reserved,
        "wrong": wrong,
        "judgements": judgements,
        "unfinished": UNFINISHED,
    });
    Ok((st.write(), all))
}

fn constant(name: &str) -> Term {
    Term::Constant {
        name: name.into(),
        levels: vec![],
    }
}
