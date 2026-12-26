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
//!
//! `diff-programs` does the same for each example program that checks, after
//! std's declarations: its own ones and its own judgements.
use proverb_core::chapter13 as c;
use proverb_core::proof_kernel::{Declarations, Definition, Inductive, Judgements, Term, stored};
use proverb_store::terms::{Copying, Store};
use proverb_target::Target;
use serde_json::{Value, json};
use std::fs;
use std::path::{Path, PathBuf};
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

/// Where the example programs are.
const PROGRAMS: [&str; 2] = ["litmus", "examples"];

pub fn compare(root: &Path) -> bool {
    reported(library(root))
}

/// The example programs whose path has `only` in it, or all.
pub fn compare_programs(root: &Path, only: Option<&str>) -> bool {
    reported(programs(root, only))
}

fn reported(result: Result<bool, String>) -> bool {
    result.unwrap_or_else(|e| {
        eprintln!("error: {e}");
        false
    })
}

fn library(root: &Path) -> Result<bool, String> {
    let mut st = c::new_store();
    let (program, _, logic) = proverb_sysroot::elaborated(&mut st, Target::LITTLE_64, 0)?;
    let judgements =
        c::check::judgements(&mut st, &program, logic.fork()).map_err(|e| e.to_string())?;
    let mut out = Output::default();
    let library = out.library(&logic.declarations(), Some(&judgements))?;
    checked_by_lean(root, "std", &out, &library)
}

fn programs(root: &Path, only: Option<&str>) -> Result<bool, String> {
    let target = Target::LITTLE_64;
    let mut st = c::new_store();
    let (_, _, logic) = proverb_sysroot::elaborated(&mut st, target, 0)?;
    let library = proverb_sysroot::ensure(target, &mut |w| eprintln!("{w}"))?;
    let kernel = library.kernel.as_ref().ok_or("std was not admitted")?;
    let mut paths = vec![];
    for dir in PROGRAMS {
        crate::instances::programs(&root.join(dir), &mut paths).map_err(|e| e.to_string())?;
    }
    paths.sort();
    let named = |path: &PathBuf| {
        let path = path.strip_prefix(root).unwrap_or(path);
        path.to_string_lossy().into_owned()
    };
    let names: Vec<String> = paths.iter().map(named).collect();
    let chosen: Vec<&String> = names
        .iter()
        .filter(|name| only.is_none_or(|only| name.contains(only)))
        .collect();
    // A program that does not check has nothing to compare. Other tests say
    // which ones do.
    let recorded = proverb_resolve::in_parallel(chosen.len(), 0, |i| {
        let text = fs::read_to_string(root.join(chosen[i])).ok()?;
        let (mut st, program) = proverb_testkit::checked::finished(&text, target, &library).ok()?;
        Some(
            c::check::judgements_over(&mut st, &program, kernel)
                .map_err(|e| format!("{}: checks once, but not again: {e}", chosen[i])),
        )
    });
    let mut out = Output::default();
    let std = logic.declarations();
    let mut written = out.library(&std, None)?;
    let mut programs = vec![];
    for (name, recorded) in chosen.iter().zip(recorded) {
        let Some(recorded) = recorded else { continue };
        let (logic, judgements) = recorded?;
        programs.push(out.program(name, &std, &logic.declarations(), &judgements)?);
    }
    if programs.is_empty() {
        return Err("no program checks".into());
    }
    println!(
        "{} programs, and {} left out that do not check",
        programs.len(),
        chosen.len() - programs.len()
    );
    written["programs"] = programs.into();
    checked_by_lean(root, "programs", &out, &written)
}

/// Runs `proof-library` on the terms of `out` and the declarations.
fn checked_by_lean(
    root: &Path,
    name: &str,
    out: &Output,
    declarations: &Value,
) -> Result<bool, String> {
    let lean = root.join("lean");
    let executable = lean.join(".lake/build/bin/proof-library");
    if !executable.is_file() {
        return Err("build the Lean side first: cd lean && lake build proof-library".to_string());
    }
    let dir = root.join("compiler/target/proof-library");
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let paths = [
        dir.join(format!("{name}.terms")),
        dir.join(format!("{name}.json")),
    ];
    fs::write(&paths[0], out.terms.write()).map_err(|e| e.to_string())?;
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

/// The terms of everything written, as one stored store. The rest is written
/// with each term as its id there.
#[derive(Default)]
struct Output {
    terms: Store,
}

impl Output {
    fn term(&mut self, t: &Term) -> Result<u32, String> {
        stored::intern(&mut self.terms, t).map(|id| id.0)
    }

    fn inductive(&mut self, i: &Inductive) -> Result<Value, String> {
        let ty = self.term(&i.r#type)?;
        let mut ctors = vec![];
        for c in &i.ctors {
            ctors.push(json!({"name": c.name, "type": self.term(&c.r#type)?}));
        }
        Ok(json!({
            "name": i.name, "params": i.params, "type": ty, "ctors": ctors, "after": i.after,
            "group": i.group,
        }))
    }

    fn definition(&mut self, d: &Definition) -> Result<Value, String> {
        Ok(json!({
            "name": d.name,
            "type": self.term(&d.r#type)?,
            "value": self.term(&d.value)?,
            "opaqueBody": d.opaque_body,
        }))
    }

    fn judgements(&mut self, judgements: &Judgements) -> Value {
        let mut copying = Copying::new(&judgements.store, &self.terms);
        let mut copy = |id| {
            let id = self.terms.copy(&judgements.store, id, &mut copying);
            id.0
        };
        judgements
            .list
            .iter()
            .map(|j| json!({"at": j.at, "term": copy(j.term), "type": copy(j.r#type)}))
            .collect()
    }

    /// What `all` declares after the first `inductives` and `definitions`.
    fn declarations(
        &mut self,
        all: &Declarations<'_>,
        (inductives, definitions): (usize, usize),
    ) -> Result<Value, String> {
        let inductives = (all.inductives.iter().skip(inductives))
            .map(|i| self.inductive(i))
            .collect::<Result<Vec<_>, _>>()?;
        let definitions = (all.definitions.iter().skip(definitions))
            .map(|d| self.definition(d))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(json!({
            "inductives": inductives,
            "definitions": definitions,
            "reserved": all.reserved,
        }))
    }

    /// Std's declarations, with its judgements if they are to be checked.
    fn library(
        &mut self,
        std: &Declarations<'_>,
        judgements: Option<&Judgements>,
    ) -> Result<Value, String> {
        let mut library = self.declarations(std, (0, 0))?;
        // `False`, from a proof of something else: of `True`, and the
        // library's last one
        let last = std.definitions.iter().last().ok_or("std defines nothing")?;
        let mut wrong = vec![];
        for (name, proof) in [("wrong.True", "True.intro"), ("wrong.last", &last.name)] {
            wrong.push(self.definition(&Definition {
                name: name.into(),
                r#type: constant("False").into(),
                value: constant(proof).into(),
                opaque_body: true,
            })?);
        }
        library["wrong"] = wrong.into();
        library["judgements"] = match judgements {
            Some(judgements) => self.judgements(judgements),
            None => json!([]),
        };
        library["unfinished"] = match judgements {
            Some(_) => json!(UNFINISHED),
            None => json!([]),
        };
        library["programs"] = json!([]);
        Ok(library)
    }

    /// A program's own declarations and judgements, after `std`.
    fn program(
        &mut self,
        name: &str,
        std: &Declarations<'_>,
        all: &Declarations<'_>,
        judgements: &Judgements,
    ) -> Result<Value, String> {
        let inductives = std.inductives.iter().map(|i| &i.name);
        let definitions = std.definitions.iter().map(|d| &d.name);
        let count = (inductives.len(), definitions.len());
        if !inductives.eq(all.inductives.iter().map(|i| &i.name).take(count.0))
            || !definitions.eq(all.definitions.iter().map(|d| &d.name).take(count.1))
        {
            return Err(format!("{name}: std is not its prefix"));
        }
        let mut program = self.declarations(all, count)?;
        program["name"] = name.into();
        program["judgements"] = self.judgements(judgements);
        Ok(program)
    }
}

fn constant(name: &str) -> Term {
    Term::Constant {
        name: name.into(),
        levels: vec![],
    }
}
