//! The compiler's stages against their Lean references
//! (`design/lean-references.md`).
//!
//! `cargo xtask lean-compare resolve` gathers the programs compared, writes
//! what the stage reads (here, the parse trees) as JSON, runs the Lean
//! reference on it, and compares what it answers with what the compiler's
//! stage makes of the same trees. The answers are compared in one written
//! form, the same for both sides:
//!
//! - for each file, each name the stage resolved: the index of its token
//!   in the file's tree and what it refers to;
//! - for each file, each error: its code and line.
//!
//! The standard library's own files are compared once, in the case that
//! holds nothing else.

use crate::repo;
use proverb_resolve::names::{BUILTIN, PLANNED, Standing};
use proverb_resolve::{Def, LocalKind, PackageSource, Resolved};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::Command;

/// One program compared: a name, and its packages beside the standard
/// library.
struct Case {
    name: String,
    packages: Vec<PackageSource>,
}

/// What a stage answered for one case: by file, `(package, path)`, its
/// names and its errors.
#[derive(Default, PartialEq, Debug)]
struct Answer {
    files: BTreeMap<(String, String), FileAnswer>,
    /// constructs the reference does not cover yet, as it names them
    unsupported: Vec<String>,
}

#[derive(Default, PartialEq, Debug)]
struct FileAnswer {
    uses: BTreeMap<u32, String>,
    errors: BTreeSet<(String, u32)>,
}

/// The programs compared: the litmus programs, the test cases of the
/// stages after parsing and the examples of the diagnostic pages, each with
/// no syntax error, and the standard library alone.
fn corpus(root: &Path) -> Vec<Case> {
    let mut cases = vec![Case {
        name: "std".to_string(),
        packages: Vec::new(),
    }];
    for path in repo::files(&root.join("litmus"), "prvb") {
        let text = fs::read_to_string(&path).unwrap_or_default();
        cases.push(Case {
            name: repo::rel(root, &path),
            packages: PackageSource::from_example(&text),
        });
    }
    // the test cases of the stages, each a directory of packages
    for stage in ["resolve", "types", "elab"] {
        let ui = root.join(format!("compiler/crates/{stage}/tests/ui"));
        let mut dirs: Vec<_> = fs::read_dir(&ui)
            .map(|d| {
                d.flatten()
                    .map(|e| e.path())
                    .filter(|p| p.is_dir())
                    .collect()
            })
            .unwrap_or_default();
        dirs.sort();
        for dir in dirs {
            let mut pkgs: Vec<_> = fs::read_dir(&dir)
                .map(|d| {
                    d.flatten()
                        .map(|e| e.path())
                        .filter(|p| p.is_dir())
                        .collect()
                })
                .unwrap_or_default();
            pkgs.sort();
            let packages = pkgs
                .iter()
                .filter_map(|p| PackageSource::read(p).ok())
                .collect();
            cases.push(Case {
                name: repo::rel(root, &dir),
                packages,
            });
        }
    }
    for path in repo::files(&root.join("diagnostics"), "md") {
        let text = fs::read_to_string(&path).unwrap_or_default();
        for (i, (_, code)) in crate::page_examples(&text).into_iter().enumerate() {
            cases.push(Case {
                name: format!("{}#{}", repo::rel(root, &path), i + 1),
                packages: PackageSource::from_example(code),
            });
        }
    }
    // the reference reads trees without syntax errors
    cases.retain(|c| {
        c.packages
            .iter()
            .flat_map(|p| &p.files)
            .all(|(_, text)| proverb_syntax::parse(text).diags.is_empty())
    });
    cases
}

/// A package, its files with their trees, as the reference reads them.
fn package_json(p: &PackageSource, kinds: &mut Vec<(&'static str, bool)>) -> Value {
    let files: Vec<Value> = p
        .files
        .iter()
        .map(|(path, text)| {
            let parsed = proverb_syntax::parse(text);
            let mut elems = Vec::with_capacity(parsed.tree.len() * 4);
            for n in parsed.tree.all() {
                let name = n.kind().name();
                let k = match kinds.iter().position(|(k, _)| *k == name) {
                    Some(k) => k,
                    None => {
                        kinds.push((name, n.is_token()));
                        kinds.len() - 1
                    }
                };
                let span = n.span();
                elems.extend([k as u32, span.start, span.end, n.end_index()]);
            }
            json!({ "path": path, "text": text, "elems": elems })
        })
        .collect();
    json!({ "name": p.name, "standard": p.standard, "files": files })
}

fn standing(s: Standing) -> &'static str {
    match s {
        Standing::Type => "type",
        Standing::Interface => "interface",
        Standing::Family => "family",
        Standing::Function => "function",
        Standing::Value => "value",
    }
}

/// What the reference reads: the standard library once, and each case's
/// own packages.
fn input(cases: &[Case]) -> Value {
    let mut kinds: Vec<(&'static str, bool)> = Vec::new();
    let std = package_json(&proverb_resolve::standard(), &mut kinds);
    let cases: Vec<Value> = cases
        .iter()
        .map(|c| {
            let packages: Vec<Value> = c
                .packages
                .iter()
                .map(|p| package_json(p, &mut kinds))
                .collect();
            json!({ "name": c.name, "packages": packages })
        })
        .collect();
    let tokens: Vec<bool> = kinds.iter().map(|(_, t)| *t).collect();
    let kinds: Vec<&str> = kinds.iter().map(|(k, _)| *k).collect();
    // names of `std` still to be written are part of the library as the
    // compiler has it, and are given to the reference with its source
    let planned: Vec<Value> = PLANNED
        .iter()
        .map(|(n, m, s)| json!([n, m, standing(*s)]))
        .collect();
    json!({
        "kinds": kinds,
        "tokens": tokens,
        "planned": planned,
        "std": std,
        "cases": cases,
    })
}

fn local_kind(k: LocalKind) -> &'static str {
    match k {
        LocalKind::Let => "let",
        LocalKind::Param => "param",
        LocalKind::Generic => "generic",
        LocalKind::Field => "field",
        LocalKind::Held => "held",
        LocalKind::Result => "result",
        LocalKind::Associated => "associated",
        LocalKind::Nested => "nested",
        LocalKind::SelfValue => "self",
    }
}

/// The compiler's resolver on one case, in the written form.
fn ours(case: &Case) -> Answer {
    let alone = case.packages.is_empty();
    let resolved = proverb_resolve::resolve(case.packages.clone());
    answer_of(&resolved, alone)
}

fn answer_of(r: &Resolved, alone: bool) -> Answer {
    let w = &r.world;
    // a file by its package and its path from the package's root
    let file_key = |f: proverb_resolve::FileId| {
        let file = w.file(f);
        let m = w.module(file.module);
        let pkg = &w.packages[m.package.0 as usize].name;
        let base = file.path.rsplit('/').next().unwrap_or(&file.path);
        let mut parts: Vec<&str> = m.path[1..].iter().map(|s| s.as_str()).collect();
        parts.push(base);
        (pkg.clone(), parts.join("/"))
    };
    let item = |id: proverb_resolve::ItemId| {
        let it = w.item(id);
        let (pkg, path) = file_key(it.file);
        format!("{pkg}/{path}#{}", it.node)
    };
    let mut out = Answer::default();
    for (i, names) in r.files.iter().enumerate() {
        let f = proverb_resolve::FileId(i as u32);
        if w.beside_std(f) && !alone {
            continue;
        }
        let file = w.file(f);
        let source = proverb_syntax::Source::new(&file.path, &file.text);
        let mut fa = FileAnswer::default();
        for u in &names.uses {
            let def = match u.def {
                Def::Item(id) => format!("item {}", item(id)),
                Def::Variant(id, v) => format!("variant {}#{v}", item(id)),
                Def::Module(m) => format!("module {}", w.module(m).path.join("::")),
                Def::Local(l) => format!("local {} {}", l.decl, local_kind(l.kind)),
                Def::Builtin(b) => {
                    let (n, m, _) = BUILTIN[b as usize];
                    format!("builtin {m}::{n}")
                }
                Def::Planned(p) => {
                    let (n, m, _) = PLANNED[p as usize];
                    format!("planned {m}::{n}")
                }
                Def::SelfType => "Self".to_string(),
                Def::Member => "member".to_string(),
                Def::Unresolved => "unresolved".to_string(),
            };
            fa.uses.insert(u.at, def);
        }
        for d in &names.diags {
            let (line, _) = source.line_col(d.primary.span.start);
            fa.errors.insert((d.code.to_string(), line as u32));
        }
        out.files.insert(file_key(f), fa);
    }
    out
}

/// The error codes the reference reports. Others are left out of the
/// comparison until it does.
fn covered(v: &Value) -> BTreeSet<String> {
    v["codes"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|c| c.as_str().map(str::to_string))
        .collect()
}

/// A token of a case, for a message: its text and its line.
fn token_text(case: &Case, key: &(String, String), at: u32) -> String {
    let std = proverb_resolve::standard();
    let file = case
        .packages
        .iter()
        .chain(std::iter::once(&std))
        .filter(|p| p.name == key.0)
        .flat_map(|p| &p.files)
        .find(|(path, _)| *path == key.1);
    let Some((path, text)) = file else {
        return String::new();
    };
    let parsed = proverb_syntax::parse(text);
    if at as usize >= parsed.tree.len() {
        return String::new();
    }
    let span = parsed.tree.node(at).span();
    let (line, _) = proverb_syntax::Source::new(path, text).line_col(span.start);
    format!(
        " `{}` (line {line})",
        &text[span.start as usize..span.end as usize]
    )
}

/// The reference's answers, read from what it wrote.
fn theirs(v: &Value) -> BTreeMap<String, Answer> {
    let mut out = BTreeMap::new();
    for c in v["cases"].as_array().into_iter().flatten() {
        let mut a = Answer::default();
        for f in c["files"].as_array().into_iter().flatten() {
            let key = (
                f["package"].as_str().unwrap_or("").to_string(),
                f["path"].as_str().unwrap_or("").to_string(),
            );
            let mut fa = FileAnswer::default();
            for u in f["uses"].as_array().into_iter().flatten() {
                if let (Some(at), Some(def)) = (u[0].as_u64(), u[1].as_str()) {
                    fa.uses.insert(at as u32, def.to_string());
                }
            }
            for e in f["errors"].as_array().into_iter().flatten() {
                if let (Some(code), Some(line)) = (e[0].as_str(), e[1].as_u64()) {
                    fa.errors.insert((code.to_string(), line as u32));
                }
            }
            a.files.insert(key, fa);
        }
        for u in c["unsupported"].as_array().into_iter().flatten() {
            if let Some(s) = u.as_str() {
                a.unsupported.push(s.to_string());
            }
        }
        out.insert(c["name"].as_str().unwrap_or("").to_string(), a);
    }
    out
}

/// Compare the stage with its reference. `filter` keeps only the cases
/// whose name contains it.
pub fn compare(root: &Path, stage: &str, filter: Option<&str>, verbose: bool) -> bool {
    if stage != "resolve" {
        eprintln!("error: only `resolve` has a reference yet");
        return false;
    }
    let exe = root.join("lean/.lake/build/bin/reference");
    if !exe.is_file() {
        eprintln!("error: build the reference first: `cd lean && lake build reference`");
        return false;
    }
    let mut cases = corpus(root);
    if let Some(f) = filter {
        cases.retain(|c| c.name.contains(f));
    }
    let dir = root.join("compiler/target/lean-compare");
    let _ = fs::create_dir_all(&dir);
    let (inp, outp) = (dir.join("resolve-in.json"), dir.join("resolve-out.json"));
    if let Err(e) = fs::write(&inp, input(&cases).to_string()) {
        eprintln!("error: cannot write {}: {e}", inp.display());
        return false;
    }
    let status = Command::new(&exe)
        .arg("resolve")
        .arg(&inp)
        .arg(&outp)
        .status();
    if !status.is_ok_and(|s| s.success()) {
        eprintln!("error: the reference failed");
        return false;
    }
    let text = fs::read_to_string(&outp).unwrap_or_default();
    let Ok(v) = serde_json::from_str::<Value>(&text) else {
        eprintln!("error: the reference wrote something that is not JSON");
        return false;
    };
    let theirs = theirs(&v);
    let codes = covered(&v);
    let (mut uses, mut errors, mut bad_cases, mut skipped) = (0usize, 0usize, 0usize, 0usize);
    let mut unsupported: BTreeMap<String, usize> = BTreeMap::new();
    let mut shown = 0usize;
    for case in &cases {
        let mut ours = ours(case);
        for f in ours.files.values_mut() {
            f.errors.retain(|(code, _)| codes.contains(code));
        }
        let Some(t) = theirs.get(&case.name) else {
            bad_cases += 1;
            eprintln!("disagreement: {}: the reference gave no answer", case.name);
            continue;
        };
        if !t.unsupported.is_empty() {
            // not compared: the reference does not cover the case yet
            skipped += 1;
            for u in &t.unsupported {
                *unsupported.entry(u.clone()).or_default() += 1;
            }
            continue;
        }
        let mut lines = Vec::new();
        let keys: BTreeSet<&(String, String)> = ours.files.keys().chain(t.files.keys()).collect();
        let empty = FileAnswer::default();
        for key in keys {
            let a = ours.files.get(key).unwrap_or(&empty);
            let b = t.files.get(key).unwrap_or(&empty);
            uses += a.uses.len();
            errors += a.errors.len();
            let ats: BTreeSet<&u32> = a.uses.keys().chain(b.uses.keys()).collect();
            for at in ats {
                let (x, y) = (a.uses.get(at), b.uses.get(at));
                if x != y {
                    lines.push(format!(
                        "  {}/{} token {at}{}: compiler {}, reference {}",
                        key.0,
                        key.1,
                        token_text(case, key, *at),
                        x.map_or("nothing", |s| s.as_str()),
                        y.map_or("nothing", |s| s.as_str())
                    ));
                }
            }
            for e in a.errors.symmetric_difference(&b.errors) {
                let who = if a.errors.contains(e) {
                    "compiler"
                } else {
                    "reference"
                };
                lines.push(format!(
                    "  {}/{} line {}: only the {who} reports {}",
                    key.0, key.1, e.1, e.0
                ));
            }
        }
        if !lines.is_empty() {
            bad_cases += 1;
            if verbose || shown < 10 {
                shown += 1;
                eprintln!("disagreement: {}", case.name);
                for l in lines.iter().take(if verbose { usize::MAX } else { 8 }) {
                    eprintln!("{l}");
                }
            }
        }
    }
    println!(
        "resolve: {} programs, {} compared ({uses} names, {errors} errors), {bad_cases} disagree",
        cases.len(),
        cases.len() - skipped
    );
    if !unsupported.is_empty() {
        println!("not covered by the reference yet, programs not compared:");
        for (what, n) in &unsupported {
            println!("  {what}: {n}");
        }
    }
    bad_cases == 0
}
