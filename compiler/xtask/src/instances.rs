//! `lean-compare instances`: the instances that the compiler finds a program
//! to need (`gen.recursion`, `core/src/generics/instances.rs`) against those
//! that the model finds (`CoreSpec.Instances`), function by function, and
//! the error of a program that needs one at a type that nests too deep. The
//! programs are those of `litmus-chapter13`, and source programs after all
//! of std.
use crate::chapter13_corpus::from_json;
use proverb_core::chapter13::{self as c, Fixture, Program, terms};
use proverb_core::generics::instances::{Instances, Library, TooDeep};
use proverb_store::terms::Store;
use serde_json::Value as J;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::{fs, io, process};

const RUNS: &str = "compiler/crates/testkit/tests/source-runs";
const SOURCES: [&str; 2] = ["litmus", RUNS];

/// The model keeps each type as a tree, and writes it out to tell it apart.
/// The first of these needs a type with 2^128 parts before it nests too deep,
/// the second a million types.
const TOO_LARGE: [&str; 2] = [
    "gen-recursion/drop-grows.reject.prvb",
    "gen-recursion/small-types-without-end.reject.prvb",
];

pub fn compare(root: &Path, only: Option<&str>, verbose: bool) -> bool {
    let corpus = root.join("litmus-chapter13");
    let sources = root.join("target/instances");
    let chosen = |path: &str| match only {
        Some(text) => path.contains(text),
        None => path.contains("litmus/gen-recursion/") || path.contains(RUNS),
    };
    let compared = write_sources(root, &sources, &chosen, verbose).and_then(|n| {
        let (core, mut differ) = match only {
            Some(_) => (0, vec![]),
            None => directory(root, &corpus)?,
        };
        let (source, more) = directory(root, &sources)?;
        if source != n || core + source == 0 {
            return Err(format!("{n} source programs, but {source} compared"));
        }
        differ.extend(more);
        Ok((core, source, differ))
    });
    match compared {
        Ok((core, source, differ)) => {
            for line in differ.iter().take(if verbose { usize::MAX } else { 20 }) {
                println!("{line}");
            }
            println!(
                "instances: {core} core programs and {source} source programs compared with the Lean model, {} disagreements",
                differ.len()
            );
            differ.is_empty()
        }
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}

/// The source programs with a `chosen` path that elaborate, each a fixture
/// after std. What the check does not read is left out: the terms of
/// a program with all of std are far larger than its types.
fn write_sources(
    root: &Path,
    out: &Path,
    chosen: &(dyn Fn(&str) -> bool + Sync),
    verbose: bool,
) -> Result<usize, String> {
    let error = |path: &Path| {
        let path = path.display().to_string();
        move |e: io::Error| format!("{path}: {e}")
    };
    if out.exists() {
        fs::remove_dir_all(out).map_err(error(out))?;
    }
    fs::create_dir_all(out).map_err(error(out))?;
    let target = proverb_target::Target::LITTLE_64;
    let library = proverb_sysroot::ensure(target, &mut |w| eprintln!("{w}"))?;
    let write = |name: &str, st: &mut Store, value: &dyn Fn() -> serde_json::Result<String>| {
        let path = out.join(name);
        let text = terms::with_store(st, value).map_err(|e| format!("{name}: {e}"))?;
        fs::write(&path, text).map_err(error(&path))
    };
    let mut st = library.new_store();
    let std = types_only(library.program.clone(), &mut st);
    write("prelude.json", &mut st, &|| serde_json::to_string(&std))?;
    let mut paths = vec![];
    for dir in SOURCES {
        programs(&root.join(dir), &mut paths).map_err(error(&root.join(dir)))?;
    }
    paths.retain(|path| chosen(&path.to_string_lossy()));
    paths.sort();
    let written = proverb_resolve::in_parallel(paths.len(), 0, |i| {
        let path = &paths[i];
        let text = fs::read_to_string(path).map_err(error(path))?;
        let name = path.strip_prefix(root).unwrap_or(path);
        let name = name.to_string_lossy().replace('/', "-");
        let left_out = |why: &str| {
            if verbose {
                println!("{name}: left out: {}", why.lines().next().unwrap_or(""));
            }
            Ok(0)
        };
        if TOO_LARGE.iter().any(|large| path.ends_with(large)) {
            return left_out("the model needs too much memory");
        }
        let (mut st, program) = match proverb_testkit::checked::elaborated(&text, target) {
            Ok(elaborated) => elaborated,
            Err(why) => return left_out(&why),
        };
        let own = program.declarations_after(&library.program);
        let own = own.ok_or_else(|| format!("{name}: std is not its prefix"))?;
        let fixture = Fixture {
            name: name.clone(),
            accept: true,
            error: None,
            program: types_only(own, &mut st),
            fills: None,
        };
        let file = format!("{name}.json");
        write(&file, &mut st, &|| serde_json::to_string(&fixture))?;
        Ok(1)
    });
    written.into_iter().sum()
}

/// Every `.prvb` file in a directory.
pub fn programs(dir: &Path, out: &mut Vec<PathBuf>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            programs(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "prvb") {
            out.push(path);
        }
    }
    Ok(())
}

/// The program without the terms and the logical signatures.
fn types_only(p: Program, st: &mut Store) -> Program {
    let mut p = p.without_body_terms(st);
    let unit = terms::mk::sort(st, 0);
    let sig = |sig: &mut c::FnSig| {
        sig.generic.clear();
        sig.needs.clear();
        sig.gives.clear();
        sig.results = 0;
    };
    p.inductives = Default::default();
    p.definitions = Default::default();
    p.bound = Default::default();
    p.fns.iter_mut().for_each(|(_, s)| sig(s));
    p.erased_fns.iter_mut().for_each(|(_, (s, body))| {
        sig(s);
        *body = None;
    });
    p.traits.iter_mut().for_each(|t| {
        t.interface = unit;
        t.members.iter_mut().for_each(|(_, s)| sig(s));
    });
    p.impls.iter_mut().for_each(|i| i.witness = unit);
    p
}

/// How many programs of a directory were compared, and what differs.
fn directory(root: &Path, dir: &Path) -> Result<(usize, Vec<String>), String> {
    let model = root.join("lean/.lake/build/bin/core-instances");
    if !model.is_file() {
        return Err("this comparison requires `cd lean && lake build core-instances`".into());
    }
    // The model finds its Lean sysroot through `lean`, which elan resolves by
    // lean/lean-toolchain: run it from there.
    let output = process::Command::new(model)
        .current_dir(root.join("lean"))
        .arg(dir)
        .output()
        .map_err(|e| format!("core-instances: {e}"))?;
    if !output.status.success() {
        let why = String::from_utf8_lossy(&output.stderr);
        return Err(format!("core-instances failed: {why}"));
    }
    let mut rows: BTreeMap<String, J> = BTreeMap::new();
    for line in String::from_utf8_lossy(&output.stdout).lines() {
        let row: J = from_json(line).map_err(|e| format!("core-instances: {e}"))?;
        let name = row["name"].as_str().ok_or("a row has no name")?.to_string();
        rows.insert(name, row);
    }
    let read =
        |path: &Path| fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()));
    let mut st = Store::new();
    let prelude = read(&dir.join("prelude.json"))?;
    let mut prelude: Program = terms::with_store(&mut st, || from_json(&prelude))
        .map_err(|e| format!("prelude.json: {e}"))?;
    prelude.freeze();
    let mut paths: Vec<PathBuf> = fs::read_dir(dir)
        .and_then(|d| d.map(|e| e.map(|e| e.path())).collect())
        .map_err(|e| format!("{}: {e}", dir.display()))?;
    paths.retain(|p| p.extension().is_some_and(|e| e == "json") && !p.ends_with("prelude.json"));
    paths.sort();
    let (mut n, mut differ) = (0, vec![]);
    for path in paths {
        let text = read(&path)?;
        let f: Fixture = terms::with_store(&mut st, || from_json(&text))
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if f.error
            .as_ref()
            .is_some_and(|e| e.rule.id() != "gen.recursion")
        {
            continue;
        }
        n += 1;
        let row = rows.remove(&f.name);
        let row = row.ok_or_else(|| format!("no answer of the model for {}", f.name))?;
        let program = f.program.after(&prelude);
        let mut instances = Instances::default();
        let found = instances.check(&program, Library::Follow).too_deep;
        if let Some(e) = found.map(TooDeep::error) {
            let here = format!("{}: {}", e.decl, e.detail);
            if row["error"] != here {
                differ.push(format!(
                    "{}: here {here}, the model {}",
                    f.name, row["error"]
                ));
            }
            continue;
        }
        let model: BTreeMap<String, u32> = serde_json::from_value(row["instances"].clone())
            .map_err(|_| format!("{}: the model refuses it: {}", f.name, row["error"]))?;
        let here = instances.counts();
        for g in model
            .keys()
            .chain(here.keys().filter(|g| !model.contains_key(*g)))
        {
            let (a, b) = (model.get(g).unwrap_or(&0), here.get(g).unwrap_or(&0));
            if a != b {
                differ.push(format!(
                    "{}: {g} has {b} instances here, {a} in the model",
                    f.name
                ));
            }
        }
    }
    match rows.first_key_value() {
        Some((name, _)) => Err(format!("an answer of the model for no program: {name}")),
        None => Ok((n, differ)),
    }
}
