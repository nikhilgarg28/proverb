//! `cargo xtask pipeline`: the source programs of the litmus corpus and
//! `examples/` taken through the chapter 13 pipeline (resolution, type
//! checking, typed trees, elaboration, the chapter 13 checker, erasure under
//! each specialization policy), counting how far each gets and why it stops there.
//!
//! The programs that erase and have a `main` with no parameters are written
//! as a chapter 13 corpus (`target/pipeline-corpus/`), and so is each
//! `//~ run:` line of a program with no `main`, as an entry that returns
//! whether the call gives the line's value (`<name>.expect` holds the
//! outcome it must have), so that
//! `diff-run --core --corpus target/pipeline-corpus` runs them on the Lean
//! model and every backend.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use crate::lean_erase::compared_policies;
use proverb_core::chapter13 as c;
use proverb_elab::from_source::chapter13_program;
use proverb_erase::chapter13::{Checked13, Specialization, erase_with};
use proverb_resolve::{PackageSource, resolve};
use proverb_types::check_with_locals;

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
fn elaborate_source(
    st: &mut proverb_store::terms::Store,
    text: &str,
) -> Result<c::Program, (&'static str, String)> {
    let resolved = resolve(PackageSource::from_example(text));
    // The first error, which names what the stage refused.
    let first = |text: String| {
        text.lines()
            .find(|l| l.starts_with("error"))
            .unwrap_or("rejected")
            .to_string()
    };
    if resolved.errors() > 0 {
        return Err(("resolution", first(resolved.render())));
    }
    let checked = check_with_locals(&resolved, 1);
    if checked.errors() > 0 {
        return Err(("type checking", first(checked.render(&resolved))));
    }
    if let Some((_, d)) = proverb_types::typed_out::declaration_errors(&resolved, &checked)
        .into_iter()
        .next()
    {
        return Err(("typed trees", format!("{}: {}", d.code, d.message)));
    }
    chapter13_program(st, &resolved, &checked, 64)
        .map(|(p, _)| p)
        .map_err(|s| {
            if s.stage != "typed trees" {
                return (s.stage, s.why);
            }
            // The source the typed trees refused, for the census.
            let at = proverb_types::typed_out::emit_all(&resolved, &checked)
                .into_iter()
                .find_map(|(file, tree)| tree.err().map(|e| (file, e)))
                .map(|(file, e)| {
                    let f = &resolved.world.files[file as usize];
                    let text = f.parsed.tree.node(e.node).text(&f.text);
                    let text: String = text.split_whitespace().collect::<Vec<_>>().join(" ");
                    text.chars().take(60).collect::<String>()
                });
            match at {
                Some(text) if std::env::var_os("PIPELINE_VERBOSE").is_some() => {
                    (s.stage, format!("{} (at `{text}`)", s.why))
                }
                _ => (s.stage, s.why),
            }
        })
}

/// The stage name of erasure under a policy.
fn stage(policy: Specialization) -> &'static str {
    match policy {
        Specialization::AlwaysSpecialize => "erasure",
        Specialization::AlwaysShare => "erasure through shared bodies",
        Specialization::Threshold(_) => "erasure under the size threshold",
    }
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

/// The program elaborated, checked with its holes filled and erased under
/// every policy, or the stage it stops at and why. The program returned holds
/// its bodies as checked.
fn erase_source(
    st: &mut proverb_store::terms::Store,
    text: &str,
    prelude: &c::Program,
) -> Result<c::Program, (&'static str, String)> {
    let mut p = elaborate_source(st, text)?;
    let mut joined = p.clone().after(prelude);
    if let Some(growth) = proverb_core::generics::chapter13::growing_call(&joined, 1) {
        return Err((
            "generic growth",
            format!("P0237: unbounded type argument for `{}`", growth.parameter),
        ));
    }
    let checked = Checked13::filling(st, &mut joined, &proverb_elab::from_typed::FactSearch)
        .map_err(|e| ("the chapter 13 checker", e.to_string()))?;
    for (policy, _, _, _) in compared_policies() {
        erase_with(&checked, proverb_target::Target::LITTLE_64, policy, 1)
            .map_err(|e| (stage(policy), e.to_string()))?;
    }
    for i in 0..p.bodies.len() {
        let bodies = &checked.program().bodies;
        if let Some(filled) = bodies.names().position(|f| f == p.bodies.name(i)) {
            p.bodies.set(i, bodies.shared(filled));
        }
    }
    Ok(p)
}

/// The `//~ run: <call> => <value>` lines of a litmus program
/// ([litmus/README.md](../../litmus/README.md)), each as the source of an
/// entry that returns whether the call produces the value. A call that
/// aborts needs the `Abort` root, which no generated entry is given, so
/// those lines are left out.
fn run_entries(text: &str) -> Vec<String> {
    text.lines()
        .filter_map(|l| l.trim().strip_prefix("//~ run:"))
        .filter_map(|run| run.rsplit_once("=>"))
        .map(|(call, value)| (call.trim(), value.trim()))
        .filter(|(_, value)| *value != "abort")
        .map(|(call, value)| {
            if value == "()" {
                format!("fn main() -> bool {{ {call}; true }}")
            } else {
                format!("fn main() -> bool {{ ({call}) == ({value}) }}")
            }
        })
        .collect()
}

/// The program as a corpus fixture whose entry is `entry`, renamed `main`.
fn fixture(name: String, mut p: c::Program, entry: &str) -> c::Fixture {
    for f in &mut p.fns {
        if f.0 == entry {
            f.0 = "main".into();
        }
    }
    for i in 0..p.bodies.len() {
        if p.bodies.name(i) == entry {
            let main = c::SharedBody::new("main".into(), &p.bodies.read(i));
            p.bodies.set(i, main);
        }
    }
    c::Fixture {
        name,
        accept: true,
        error: None,
        program: p,
        fills: None,
    }
}

/// The entry point: `main` in the package's root module, with no parameters.
fn entry_of(p: &c::Program) -> Result<String, &'static str> {
    let entry = p
        .fns
        .iter()
        .map(|f| f.0.clone())
        .find(|n| n.ends_with("::main"))
        .ok_or("no main")?;
    let sig = &p.fns.iter().find(|f| f.0 == entry).unwrap().1;
    if !sig.params.is_empty() || !sig.type_params.is_empty() {
        return Err("main takes parameters");
    }
    Ok(entry)
}

pub fn pipeline(root: &Path) -> bool {
    let mut programs = vec![];
    walk(&root.join("litmus"), &mut programs);
    walk(&root.join("examples"), &mut programs);
    walk(
        &root.join("compiler/crates/testkit/tests/source-runs"),
        &mut programs,
    );
    // one store for every program: the fixtures are written from it
    let st = &mut c::new_store();
    let prelude: c::Program = match fs::read_to_string(root.join("litmus-chapter13/prelude.json"))
        .map_err(|e| e.to_string())
        .and_then(|t| {
            c::terms::with_store(st, || serde_json::from_str(&t)).map_err(|e| e.to_string())
        }) {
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
        let result = erase_source(st, &text, &prelude);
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
            Ok(p) => {
                erased += 1;
                let verbose = std::env::var_os("PIPELINE_VERBOSE").is_some();
                // A program with no entry of its own runs through its `run`
                // lines, each an entry that must return true.
                let runs: Vec<(String, c::Fixture, Option<&str>)> = match entry_of(&p) {
                    Ok(entry) => vec![(rel.clone(), fixture(rel.clone(), p, &entry), None)],
                    Err(why) => {
                        let entries = run_entries(&text);
                        if entries.is_empty() && verbose {
                            println!("{rel}: erases, {why}");
                        }
                        let mut out = vec![];
                        for (i, main) in entries.iter().enumerate() {
                            let name = format!("{rel} run {}", i + 1);
                            let ran = erase_source(st, &format!("{text}\n{main}\n"), &prelude)
                                .map_err(|(stage, why)| format!("{stage}: {why}"))
                                .and_then(|p| {
                                    let entry = entry_of(&p).map_err(str::to_string)?;
                                    Ok(fixture(name.clone(), p, &entry))
                                });
                            match ran {
                                Ok(f) => out.push((name, f, Some("returns true"))),
                                Err(why) if verbose => {
                                    println!("{name}: its entry stops at {why}")
                                }
                                Err(_) => {}
                            }
                        }
                        out
                    }
                };
                if !runs.is_empty() {
                    runnable += 1;
                }
                for (name, fixture, expect) in runs {
                    let file = out_dir.join(format!(
                        "{}.accept.json",
                        name.replace(['/', '.', ' '], "-")
                    ));
                    let json =
                        c::terms::with_store(st, || serde_json::to_string(&fixture)).unwrap();
                    let written = fs::write(&file, json).and_then(|_| match expect {
                        Some(want) => fs::write(file.with_extension("expect"), want),
                        None => Ok(()),
                    });
                    if let Err(e) = written {
                        eprintln!("error: {}: {e}", file.display());
                        return false;
                    }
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
        "pipeline: {} programs, {erased} erase under every policy, {runnable} with a runnable main written to {}",
        programs.len(),
        out_dir.display()
    );
    true
}
