//! `cargo xtask pipeline`: the source programs of the litmus corpus and
//! `examples/` taken through the chapter 13 pipeline (resolution, type
//! checking, typed trees, elaboration, the chapter 13 checker, erasure under
//! both policies), counting how far each gets and why it stops there.
//!
//! The programs that erase and have a `main` with no parameters are written
//! as a chapter 13 corpus (`target/pipeline-corpus/`), so that
//! `diff-run --core --corpus target/pipeline-corpus` runs them on the Lean
//! model and every backend.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use proverb_core::chapter13 as c;
use proverb_elab::from_typed::{Env, elaborate, elaborate_program};
use proverb_erase::chapter13::{Checked13, erase_with, share_all, specialize_all};
use proverb_resolve::{PackageSource, resolve};
use proverb_types::{check_with_locals, typed_out};

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            walk(&path, out);
        } else {
            let name = path.to_string_lossy();
            if name.ends_with(".accept.prvb")
                || ((name.contains("/examples/") || name.contains("/source-runs/"))
                    && name.ends_with(".prvb"))
            {
                out.push(path);
            }
        }
    }
}

/// The program's elaboration, or the stage it stops at and why.
fn elaborate_source(text: &str) -> Result<c::Program, (&'static str, String)> {
    let resolved = resolve(PackageSource::from_example(text));
    if resolved.errors() > 0 {
        return Err(("resolution", "rejected".into()));
    }
    let checked = check_with_locals(&resolved, 1);
    if checked.errors() > 0 {
        return Err(("type checking", "rejected".into()));
    }
    let mut decls = vec![];
    for (_, tree) in typed_out::emit_all(&resolved, &checked) {
        match tree {
            Ok(d) => decls.push(d),
            Err(why) => return Err(("typed trees", why.what)),
        }
    }
    // The standard library's declarations that have trees and elaborate
    // today; operators and trait members name them.
    let package = decls.len();
    decls.extend(typed_out::emit_std(&resolved, &checked).into_iter().filter_map(|t| t.1.ok()));
    let env = Env::of(64, &decls);
    let mut kept = decls[..package].to_vec();
    kept.extend(decls[package..].iter().filter(|d| elaborate(&env, d).is_ok()).cloned());
    let env = Env::of(64, &kept);
    elaborate_program(&env, &kept).map_err(|e| ("elaboration", e.to_string()))
}

/// The general shape of a reason: its text up to a colon or a name in
/// backticks, so that one gap counts once.
fn shape(why: &str) -> String {
    let why = why.lines().next().unwrap_or("");
    // Leave out the function's name, which differs per program.
    let mut why = why;
    while let Some(i) = why.find(": ") {
        if why[..i].contains(' ') || !why[..i].contains("::") {
            break;
        }
        why = &why[i + 2..];
    }
    why.chars().take(100).collect()
}

pub fn pipeline(root: &Path) -> bool {
    let mut programs = vec![];
    walk(&root.join("litmus"), &mut programs);
    walk(&root.join("examples"), &mut programs);
    walk(
        &root.join("compiler/crates/testkit/tests/source-runs"),
        &mut programs,
    );
    let prelude: c::Program = match fs::read_to_string(root.join("litmus-chapter13/prelude.json"))
        .map_err(|e| e.to_string())
        .and_then(|t| serde_json::from_str(&t).map_err(|e| e.to_string()))
    {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: litmus-chapter13/prelude.json: {e}");
            return false;
        }
    };
    let out_dir = root.join("target/pipeline-corpus");
    let _ = fs::remove_dir_all(&out_dir);
    if let Err(e) = fs::create_dir_all(&out_dir).and_then(|_| {
        fs::copy(
            root.join("litmus-chapter13/prelude.json"),
            out_dir.join("prelude.json"),
        )
    }) {
        eprintln!("error: {}: {e}", out_dir.display());
        return false;
    }
    let mut stops: BTreeMap<(&str, String), usize> = BTreeMap::new();
    let (mut erased, mut runnable) = (0, 0);
    for path in &programs {
        let Ok(text) = fs::read_to_string(path) else {
            continue;
        };
        let rel = path
            .strip_prefix(root)
            .unwrap_or(path)
            .to_string_lossy()
            .to_string();
        let result = elaborate_source(&text).and_then(|p| {
            let joined = p.clone().after(&prelude);
            let checked =
                Checked13::new(&joined).map_err(|e| ("the chapter 13 checker", e.to_string()))?;
            for (policy, label) in [
                (
                    &specialize_all as proverb_erase::chapter13::Policy<'_>,
                    "erasure",
                ),
                (&share_all, "erasure through shared bodies"),
            ] {
                erase_with(&checked, policy, 1).map_err(|e| (label, e.to_string()))?;
            }
            Ok(p)
        });
        match result {
            Err((stage, why)) => {
                // The programs written for this pipeline are expected to
                // run: name each one that does not.
                if (rel.contains("source-runs") && !text.contains("//~ pending:"))
                    || std::env::var_os("PIPELINE_VERBOSE").is_some()
                {
                    println!("{rel}: stops at {stage}: {why}");
                }
                *stops.entry((stage, shape(&why))).or_default() += 1
            }
            Ok(mut p) => {
                erased += 1;
                // The entry point is `main` in the package's root module.
                let Some(entry) = p
                    .fns
                    .iter()
                    .map(|f| f.0.clone())
                    .find(|n| n.ends_with("::main"))
                else {
                    continue;
                };
                let sig = &p.fns.iter().find(|f| f.0 == entry).unwrap().1;
                if !sig.params.is_empty() || !sig.type_params.is_empty() {
                    continue;
                }
                for f in &mut p.fns {
                    if f.0 == entry {
                        f.0 = "main".into();
                    }
                }
                for b in &mut p.bodies {
                    if b.0 == entry {
                        b.0 = "main".into();
                    }
                }
                runnable += 1;
                let fixture = c::Fixture {
                    name: rel.clone(),
                    accept: true,
                    error: None,
                    program: p,
                };
                let file = out_dir.join(format!("{}.accept.json", rel.replace(['/', '.'], "-")));
                if let Err(e) = fs::write(&file, serde_json::to_string(&fixture).unwrap()) {
                    eprintln!("error: {}: {e}", file.display());
                    return false;
                }
            }
        }
    }
    let mut by_count: Vec<_> = stops.into_iter().collect();
    by_count.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    for ((stage, why), n) in &by_count {
        println!("{n:4}  {stage}: {why}");
    }
    println!(
        "pipeline: {} programs, {erased} erase under both policies, {runnable} with a runnable main written to {}",
        programs.len(),
        out_dir.display()
    );
    true
}
