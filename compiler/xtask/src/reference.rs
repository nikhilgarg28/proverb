//! The compiler's stages against their Lean references
//! (`design/lean-references.md`).
//!
//! `cargo xtask lean-compare <stage>` gathers the programs compared, writes
//! what the stage reads as JSON, runs the Lean reference on it, and
//! compares what it answers with what the compiler's stage makes of the
//! same input. Each reference reads the compiler's output of the stage
//! before: name resolution reads the expanded trees, and type checking reads
//! them with what the compiler's resolver made of them. The answers are
//! compared in one written form, the same for both sides, element by
//! element of each file's tree:
//!
//! - `resolve`: each name, by its token, and what it refers to;
//! - `types`: each function's signature, by its declaration, and in each
//!   body the type of each expression and of each local;
//!
//! and for each file its errors, by code and line, of the codes the
//! reference reports. What the reference does not check yet it says, and
//! that is left out and counted. The standard library's own files are
//! compared once, in the case that holds nothing else.

use crate::fixture;
use crate::repo;
use proverb_resolve::names::{BUILTIN, PLANNED, Standing};
use proverb_resolve::{Def, FileId, ItemId, LocalKind, PackageSource, Resolved, World};
use proverb_target::{AsmArch, PointerWidth, Target};
use proverb_types::ty::Interner;
use proverb_types::{Kind, Mode, Ty, View};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::Command;

/// One program compared: a name, and its packages beside the standard
/// library.
#[derive(Clone)]
struct Case {
    pointer_bits: u32,
    name: String,
    packages: Vec<PackageSource>,
    /// The architecture whose asm code its type check is for, if not the
    /// host's (`target.txt`).
    asm: Option<AsmArch>,
}

impl Case {
    /// The target that its types are checked for.
    fn target(&self) -> Target {
        let target = target_of(self.pointer_bits);
        match self.asm {
            Some(_) if self.pointer_bits == 64 => target.with_asm(self.asm),
            _ => target,
        }
    }
}

/// The host, but with pointers of so many bits.
fn target_of(pointer_bits: u32) -> Target {
    let width = PointerWidth::from_bits(pointer_bits).expect("32 or 64");
    Target::host().with_pointer_width(width)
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
    trust_sites: BTreeMap<u32, Option<u32>>,
    owned_assumptions: BTreeMap<u32, (u32, u32)>,
    errors: BTreeMap<(String, u32), usize>,
    /// parts of the file the reference did not check, and why: from and to
    /// in the tree, and the first and last line
    skipped: Vec<Skipped>,
}

#[derive(Clone, PartialEq, Debug)]
struct Skipped {
    include_root: bool,
    from: u32,
    to: u32,
    lines: (u32, u32),
    why: String,
}

impl FileAnswer {
    /// An import token may name both a type and a value. Compare every
    /// binding instead of silently overwriting one namespace's answer.
    fn bind(&mut self, at: u32, def: String) {
        match self.uses.get_mut(&at) {
            None => {
                self.uses.insert(at, def);
            }
            Some(old) => {
                let mut choices: BTreeSet<String> = old.split(" | ").map(str::to_string).collect();
                choices.insert(def);
                *old = choices.into_iter().collect::<Vec<_>>().join(" | ");
            }
        }
    }

    /// Body omissions retain the root signature. Only an explicit
    /// include_root omission removes a signature the reference cannot model.
    fn without(&mut self, skipped: &[Skipped]) {
        self.uses.retain(|at, _| {
            !skipped
                .iter()
                .any(|s| (s.from < *at || (s.include_root && s.from == *at)) && *at < s.to)
        });
        self.errors.retain(|(_, line), _| {
            !skipped
                .iter()
                .any(|s| s.lines.0 <= *line && *line <= s.lines.1)
        });
    }
}

/// The programs compared: the litmus programs, the test cases of the
/// stages after parsing and the examples of the diagnostic pages, each with
/// no syntax error, and the standard library alone.
fn corpus(root: &Path) -> Vec<Case> {
    let mut cases = vec![Case {
        pointer_bits: 64,
        asm: None,
        name: "std".to_string(),
        packages: Vec::new(),
    }];
    for path in repo::files(&root.join("litmus"), "prvb") {
        let text = fs::read_to_string(&path).unwrap_or_default();
        cases.push(Case {
            pointer_bits: 64,
            asm: None,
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
            let packages = pkgs.iter().filter_map(|p| fixture::read(p).ok()).collect();
            let triple = fs::read_to_string(dir.join("target.txt")).ok();
            let target = triple.and_then(|t| Target::from_triple(t.trim()).ok());
            cases.push(Case {
                pointer_bits: 64,
                name: repo::rel(root, &dir),
                packages,
                asm: target.and_then(Target::asm),
            });
        }
    }
    // RFC 0244 has both one-file examples and a client of a library.
    // Fixture paths supply module membership to both type checkers.
    // The driver tests load the same cases with the manifest loader.
    for path in repo::files(&root.join("litmus-packages/blanket"), "json") {
        let case: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        let mut text = String::new();
        let files = case["files"].as_object().unwrap();
        let mut sources: Vec<_> = files.iter().filter(|(p, _)| p.ends_with(".prvb")).collect();
        sources.sort_by_key(|(p, _)| (p.starts_with("app/"), !p.ends_with("/lib.prvb")));
        for (p, source) in sources {
            let (package, file) = p.split_once("/src/").unwrap();
            let file = match file {
                "lib.prvb" => "main.prvb".to_owned(),
                file => format!("{}/{file}", file.trim_end_matches(".prvb")),
            };
            text.push_str(&format!("// file: {package}/{file}\n"));
            for line in source.as_str().unwrap().lines() {
                // A fixture declares modules by directory. A qualified
                // import in its root starts with the package name.
                if let Some(module) = line.strip_prefix("mod ").and_then(|m| m.strip_suffix(';')) {
                    assert!(files.contains_key(&format!("{package}/src/{module}.prvb")));
                } else if let Some(import) = line.strip_prefix("use self::") {
                    text.push_str(&format!("use {package}::{import}"));
                } else {
                    text.push_str(line);
                }
                text.push('\n');
            }
        }
        cases.push(Case {
            pointer_bits: 64,
            name: repo::rel(root, &path),
            packages: PackageSource::from_example(&text),
            asm: None,
        });
    }
    // the examples of these topics are packages of one crate
    for topic in [
        "bytes-class",
        "coerce",
        "deref",
        "ignored-let-fields",
        "ignored-match-fields",
        "layout-repr",
        "linear-parts-in-place",
        "projected-bounds",
        "representation-change",
        "transmute",
    ] {
        let topic = root.join("litmus-packages").join(topic);
        for path in repo::files(&topic, "json") {
            let case: serde_json::Value =
                serde_json::from_str(&fs::read_to_string(&path).unwrap_or_default())
                    .unwrap_or_default();
            // written as one example that names its files
            let text: String = case["files"]
                .as_object()
                .into_iter()
                .flatten()
                .filter_map(|(path, text)| {
                    let path = path.strip_prefix("app/")?;
                    Some((path.strip_prefix("src/").unwrap_or(path), text.as_str()?))
                })
                .filter(|(path, _)| path.ends_with(".prvb"))
                .map(|(path, text)| format!("// file: {path}\n{text}\n"))
                .collect();
            cases.push(Case {
                pointer_bits: 64,
                asm: None,
                name: repo::rel(root, &path),
                packages: PackageSource::from_example(&text),
            });
        }
    }
    for path in repo::files(&root.join("diagnostics"), "md") {
        let text = fs::read_to_string(&path).unwrap_or_default();
        for (i, (_, code)) in crate::page_examples(&text).into_iter().enumerate() {
            cases.push(Case {
                pointer_bits: 64,
                asm: None,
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

/// Resolution supplies trait names and their lexical regions. The
/// reference selects methods itself, including the case where an
/// unimported library trait would otherwise make a call ambiguous.
fn method_scopes(r: &Resolved, file: FileId) -> Vec<((u32, u32), String)> {
    use proverb_resolve::package::ItemKind;
    let w = &r.world;
    let f = w.file(file);
    let all = f.parsed.tree.root().span();
    let mut scopes = Vec::new();
    let mut add = |range, id| {
        if w.item(id).kind == ItemKind::Interface {
            scopes.push((range, item_key(w, id)));
        }
    };
    for &id in w.module(f.module).names.values().flatten() {
        add((all.start, all.end), id);
    }
    for def in w.prelude.values().flatten().flatten() {
        if let Def::Item(id) = def {
            add((all.start, all.end), *id);
        }
    }
    r.trait_imports(file, all, |block, traits| {
        let span = block.unwrap_or(all);
        for &id in traits {
            add((span.start, span.end), id);
        }
    });
    scopes.sort_unstable();
    scopes.dedup();
    scopes
}

/// A package, its files with their trees, as the reference reads them.
fn package_json(
    p: &PackageSource,
    kinds: &mut Vec<(&'static str, bool)>,
    resolved: Option<&Resolved>,
    stage: Stage,
) -> Value {
    let files: Vec<Value> = p
        .files
        .iter()
        .enumerate()
        .map(|(index, (physical, text))| {
            // The reference wire format keys files by logical module and
            // basename, including paired spec and implementation blocks.
            use proverb_resolve::package::Layout;
            let module = match &p.layout {
                Layout::Embedded(input, _) => Some(&input.modules[index].logical_path),
                Layout::Fixture(paths) => paths.get(physical),
                Layout::Root => None,
            };
            let base = physical.rsplit('/').next().unwrap();
            let path = module
                .into_iter()
                .flatten()
                .map(String::as_str)
                .chain(std::iter::once(base))
                .collect::<Vec<_>>()
                .join("/");
            // A token index only has meaning in the tree that assigned it.
            // Share syntax after selection and expansion, never the answers
            // of the stage under comparison.
            let selected = resolved.and_then(|resolved| {
                let w = &resolved.world;
                w.files.iter().enumerate().find_map(|(i, f)| {
                    let module = w.module(f.module);
                    if w.is_library(module.package) != p.standard
                        || w.packages[module.package.0 as usize].name != p.name
                        || file_key(w, FileId(i as u32)).1 != path
                    {
                        return None;
                    }
                    let expansion = f.expansion.as_ref();
                    let derives: Vec<_> = expansion
                        .into_iter()
                        .flat_map(|e| &e.origins)
                        .filter(|o| {
                            f.expanded_derives
                                .iter()
                                .any(|&n| f.parsed.tree.node(n).span() == o.at)
                        })
                        .map(|o| ((o.generated.start, o.generated.end), o.at.start))
                        .collect();
                    let scopes = if stage == Stage::Types {
                        method_scopes(resolved, FileId(i as u32))
                    } else {
                        Vec::new()
                    };
                    Some((
                        f.text.as_str(),
                        &f.parsed,
                        expansion.map(|e| e.written),
                        derives,
                        scopes,
                    ))
                })
            });
            let raw;
            let (text, parsed, generated_from, derives, scopes) = match selected {
                Some(selected) => selected,
                None => {
                    raw = proverb_syntax::parse(text);
                    (text.as_str(), &raw, None, Vec::new(), Vec::new())
                }
            };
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
            // Share the loader's source blocks. Name lookup and pairing
            // are performed independently by the reference.
            let block = match &p.layout {
                Layout::Embedded(input, _) => {
                    input.modules[index].block.as_ref().map(|b| match b.kind {
                        proverb_resolve::organization::BlockKind::Spec => "spec",
                        proverb_resolve::organization::BlockKind::Implementation => "impl",
                    })
                }
                _ => None,
            };
            json!({ "path": path, "text": text, "elems": elems, "block": block,
                    "generatedFrom": generated_from, "deriveItems": derives,
                    "methodScopes": scopes, "syntaxErrors": parsed.diags.len() })
        })
        .collect();
    json!({ "name": p.name, "standard": p.standard, "files": files })
}

fn standing(s: Standing) -> &'static str {
    match s {
        Standing::Type => "type",
        Standing::Trait => "trait",
        Standing::Family => "family",
        Standing::Function => "function",
        Standing::Value => "value",
        Standing::TypeAndConstructor => "type-and-constructor",
    }
}

/// The stages that have a reference.
#[derive(Clone, Copy, PartialEq)]
enum Stage {
    Resolve,
    Types,
}

impl Stage {
    fn name(self) -> &'static str {
        match self {
            Stage::Resolve => "resolve",
            Stage::Types => "types",
        }
    }
}

/// What the reference reads: the standard library once, and each case's
/// own packages. For type checking, each case also carries what the
/// compiler's resolver made of every file of it, the standard library's
/// included: each stage's reference reads the compiler's output of the
/// stage before.
fn input(cases_in: &[Case], resolved: &[Resolved], stage: Stage) -> Value {
    let cases = cases_in;
    let mut kinds: Vec<(&'static str, bool)> = Vec::new();
    let standard_for = |bits| {
        proverb_resolve::with_std_for_target(vec![], target_of(bits))
            .pop()
            .unwrap()
    };
    let standard = standard_for(if stage == Stage::Types {
        64
    } else {
        usize::BITS
    });
    let standard32 = standard_for(32);
    // Standard-library closure parameters expand before resolution too.
    // Serialize the selected syntax once per target, as for client files.
    let mut library_json = |library: &PackageSource| {
        let selected = proverb_resolve::resolve(vec![library.clone()]);
        package_json(library, &mut kinds, Some(&selected), stage)
    };
    let std = library_json(&standard);
    let std32 = library_json(&standard32);
    // the crate below it (RFC 0082). A target of another shape has no asm code,
    // and its cases bring their own.
    let shipped_foundation = proverb_resolve::foundation();
    let foundation = library_json(&shipped_foundation);
    let cases: Vec<Value> = cases
        .iter()
        .zip(resolved)
        .map(|(c, r)| {
            let packages: Vec<Value> = c
                .packages
                .iter()
                .filter(|p| {
                    let shared = if c.pointer_bits == 32 { &standard32 } else { &standard };
                    // Deduplicate only the selected shipped library. A fixture's
                    // replacement must remain the input to both implementations.
                    let shipped = |s: &proverb_resolve::PackageSource| {
                        p.standard && p.name == s.name && p.files == s.files
                    };
                    // the shipped foundation crate is given once, beside the cases
                    !shipped(&shipped_foundation) && (stage != Stage::Types || !shipped(shared))
                })
                .map(|p| package_json(p, &mut kinds, Some(r), stage))
                .collect();
            let mut case =
                json!({ "name": c.name, "packages": packages, "pointer_bits": c.pointer_bits, "alone": c.packages.is_empty() || c.packages.iter().all(|p| p.standard) });
            if stage == Stage::Types {
                // the shipped library's names are given once, beside the cases
                let shared = packages
                    .iter()
                    .all(|p| !p["standard"].as_bool().unwrap_or(false));
                case["names"] = names_json(answer_of(r, !shared));
                let unresolved: Vec<_> = r.files.iter().enumerate()
                    .filter(|(_, f)| f.diags.iter().any(|d| !d.is_warning()))
                    .map(|(i, _)| {
                        let (pkg, path) = file_key(&r.world, FileId(i as u32));
                        format!("{pkg}/{path}")
                    }).collect();
                case["unresolved"] = json!(unresolved);
            }
            case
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
    let mut out = json!({
        "kinds": kinds,
        "tokens": tokens,
        "planned": planned,
        "foundation": foundation,
        "std": std,
        "std32": std32,
        "cases": cases,
    });
    if stage == Stage::Types {
        // What the compiler's resolver made of the shipped library: the same
        // in every case that has it, so given once. The case of the library
        // alone has it; when a filter left that case out, it is resolved here.
        let names = match cases_in.iter().position(|c| c.name.starts_with("std@")) {
            Some(i) => answer_of(&resolved[i], true),
            None => {
                let bits = cases_in.first().map_or(64, |c| c.pointer_bits);
                let target = target_of(bits);
                let alone = proverb_resolve::with_std_for_target(Vec::new(), target);
                answer_of(&proverb_resolve::resolve(alone), true)
            }
        };
        out["std_names"] = names_json(names);
    }
    out
}

/// A resolver's answer as the reference reads it: by file, each use.
fn names_json(a: Answer) -> Value {
    Value::Array(
        a.files
            .into_iter()
            .map(|((pkg, path), fa)| {
                let uses: Vec<Value> = fa.uses.into_iter().map(|(at, d)| json!([at, d])).collect();
                json!({ "package": pkg, "path": path, "uses": uses })
            })
            .collect(),
    )
}

fn local_kind(k: LocalKind) -> &'static str {
    match k {
        LocalKind::Let => "let",
        LocalKind::Param => "param",
        LocalKind::Generic => "generic",
        LocalKind::Field => "field",
        LocalKind::Held => "held",
        LocalKind::Result => "result",
        LocalKind::Component => "component",
        LocalKind::Associated => "associated",
        LocalKind::Nested => "nested",
        LocalKind::SelfValue => "self",
        LocalKind::Register => "register",
        LocalKind::Label => "label",
        LocalKind::Binder => "binder",
        LocalKind::Hidden => "hidden",
    }
}

/// A file by its package and its path from the package's root.
fn file_key(w: &World, f: FileId) -> (String, String) {
    let file = w.file(f);
    let m = w.module(file.module);
    let pkg = &w.packages[m.package.0 as usize].name;
    let base = file.path.rsplit('/').next().unwrap_or(&file.path);
    let mut parts: Vec<&str> = m.path[1..].iter().map(|s| s.as_str()).collect();
    parts.push(base);
    (pkg.clone(), parts.join("/"))
}

/// A declaration by its file and the element of the file's tree that
/// declares it.
fn item_key(w: &World, id: ItemId) -> String {
    let it = w.item(id);
    let (pkg, path) = file_key(w, it.file);
    format!("{pkg}/{path}#{}", it.node)
}

/// What the compiler's resolver made of a case, in the written form.
fn answer_of(r: &Resolved, alone: bool) -> Answer {
    let w = &r.world;
    let mut out = Answer::default();
    for (i, names) in r.files.iter().enumerate() {
        let f = FileId(i as u32);
        if w.in_std(w.file(f).module) && !alone {
            continue;
        }
        let file = w.file(f);
        let source = proverb_syntax::Source::new(&file.path, &file.text);
        let mut fa = FileAnswer::default();
        for u in &names.uses {
            let def = match u.def {
                Def::Item(id) => format!("item {}", item_key(w, id)),
                Def::Variant(id, v) => format!("variant {}#{v}", item_key(w, id)),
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
            fa.bind(u.at, def);
        }
        for site in &names.owned_assumptions {
            fa.owned_assumptions
                .insert(site.expression, (site.declaration, site.marker));
        }
        for d in &names.diags {
            if d.code == proverb_resolve::codes::TRUSTED_DECLARATION {
                fa.trust_sites.insert(
                    d.primary.span.start,
                    d.secondary.first().map(|label| label.span.start),
                );
            }
            let (line, _) = source.line_col(d.primary.span.start);
            *fa.errors
                .entry((d.code.to_string(), line as u32))
                .or_default() += 1;
        }
        out.files.insert(file_key(w, f), fa);
    }
    out
}

/// A type in the written form both sides use.
fn ty_text(v: View<'_>, w: &World, sigs: &proverb_types::items::Sigs, t: Ty) -> String {
    let list = |l| -> Vec<String> { v.list(l).iter().map(|t| ty_text(v, w, sigs, *t)).collect() };
    let args = |l| -> String {
        let parts = list(l);
        if parts.is_empty() {
            String::new()
        } else {
            format!("<{}>", parts.join(", "))
        }
    };
    match v.kind(t) {
        Kind::Int(i) => i.name().to_string(),
        Kind::Float(32) => "f32".to_string(),
        Kind::Float(_) => "f64".to_string(),
        Kind::Bool => "bool".to_string(),
        Kind::Char => "char".to_string(),
        Kind::Str => "str".to_string(),
        Kind::Tuple(l) => {
            let parts = list(l);
            if parts.len() == 1 {
                format!("({},)", parts[0])
            } else {
                format!("({})", parts.join(", "))
            }
        }
        Kind::Array(e, n) => format!("[{}; {}]", ty_text(v, w, sigs, e), ty_text(v, w, sigs, n)),
        Kind::Slice(e) => format!("[{}]", ty_text(v, w, sigs, e)),
        Kind::Adt(id, l) => format!("{}{}", item_key(w, id), args(l)),
        Kind::Std(s, l) => format!("{}{}", s.name(), args(l)),
        // the Lean reference does not represent an associated type's own
        // index arguments yet, so they are not compared
        Kind::Associated(id, member, l, _) => {
            let tr = w.item(id);
            let file = w.file(tr.file);
            let member = file.parsed.tree.node(member).text(&file.text);
            format!("assoc {}::{member}{}", item_key(w, id), args(l))
        }
        Kind::Param(p) => format!("param {p}"),
        Kind::ScopedIndex(scope, _) => format!("scope {scope}"),
        Kind::ScopeKey(using) => format!("scope key {using}"),
        Kind::KeyPart(key, i) => format!("{}.{i}", ty_text(v, w, sigs, key)),
        Kind::LocalIndex(decl, _) => format!("logical binder {decl}"),
        Kind::Never => "!".to_string(),
        Kind::Var(_) => "_".to_string(),
        Kind::Unknown => "unknown".to_string(),
        Kind::Error => "error".to_string(),
        Kind::Nat => "Nat".to_string(),
        Kind::LogicInt => "Int".to_string(),
        Kind::Prop => "Prop".to_string(),
        Kind::Proof => "proof".to_string(),
        Kind::Arrow(a, b) => format!("({} -> {})", ty_text(v, w, sigs, a), ty_text(v, w, sigs, b)),
        Kind::Some(l, body) => format!(
            "Some<|{}| -> {}>",
            list(l).join(", "),
            ty_text(v, w, sigs, body)
        ),
        Kind::Opaque(f, k, l) => {
            let f = &sigs.fns[f.0 as usize];
            let (pkg, path) = file_key(w, f.file);
            format!("opaque {pkg}/{path}#{}.{k}{}", f.node, args(l))
        }
        Kind::Any(l, body) => format!(
            "Any<|{}| -> {}>",
            list(l).join(", "),
            ty_text(v, w, sigs, body)
        ),
        Kind::Hidden(l, flags) => {
            let mut parts = list(l);
            for (bit, name) in [
                (proverb_types::HIDDEN_LINEAR, "linear"),
                (proverb_types::HIDDEN_COPY, "copy"),
                (proverb_types::HIDDEN_LOGICAL, "logical"),
            ] {
                if flags & bit != 0 {
                    parts.push(name.to_string());
                }
            }
            format!("hidden({})", parts.join(" + "))
        }
        Kind::HiddenValue(t) => format!("value {}", ty_text(v, w, sigs, t)),
        Kind::Trait(id, l) => format!("trait {}{}", item_key(w, id), args(l)),
        Kind::Equal(a, b) => format!("{} = {}", ty_text(v, w, sigs, a), ty_text(v, w, sigs, b)),
        Kind::BoundVar(depth, i) => format!("bound {depth}.{i}"),
        Kind::FnPtr(l, r, ext) => format!(
            "{}fn({}) -> {}",
            if ext { "extern " } else { "" },
            list(l).join(", "),
            ty_text(v, w, sigs, r)
        ),
        Kind::Lent(t, m) => format!(
            "{}{}",
            if m { "&mut " } else { "&" },
            ty_text(v, w, sigs, t)
        ),
        Kind::Entry(t, gives) => {
            let word = if gives { "gives" } else { "needs" };
            format!("{word} {}", ty_text(v, w, sigs, t))
        }
        Kind::Numeral(n) => n.to_string(),
        Kind::ValueParam(i) => format!("param{i}"),
        Kind::FieldParam(i) => format!("field{i}"),
        Kind::Component(d, i) => format!("component{d}.{i}"),
        Kind::LocalTerm(_) | Kind::ArgTerm(_) | Kind::FieldOf(..) | Kind::Constant(_) => {
            "_".to_string()
        }
    }
}

fn mode_text(m: Mode) -> &'static str {
    match m {
        Mode::Val => "",
        Mode::Shr => "&",
        Mode::Mut => "&mut ",
    }
}

/// What the compiler's type checker made of a case: for each function its
/// signature, and for each body it checked the type of each expression and
/// of each local; and the errors.
fn types_of(r: &Resolved, alone: bool, target: Target) -> Answer {
    let w = &r.world;
    // the library's own bodies are compared in the case of it alone
    let checked = if alone {
        proverb_types::check_for_target(r, 1, true, target)
    } else {
        proverb_types::check_beside_checked_std(r, 1, true, target)
    };
    let sigs = &checked.sigs;
    let none = Interner::default();
    let mut out = Answer::default();
    for (i, f) in sigs.fns.iter().enumerate() {
        if w.beside_std(f.file) && !alone {
            continue;
        }
        // the reference reads no run-time constant's initializer, nor the
        // function the compiler makes of one with parts
        let made_of_constant =
            !f.logic && w.file(f.file).parsed.tree.node(f.node).kind().name() == "ConstItem";
        if made_of_constant {
            continue;
        }
        let fa = out.files.entry(file_key(w, f.file)).or_default();
        let v = View {
            global: &sigs.interner,
            local: &none,
        };
        let mut params: Vec<String> = Vec::new();
        if let Some((m, _)) = f.receiver {
            let mut receiver = format!("{}self", mode_text(m));
            if let Some(ty) = f.written_receiver {
                receiver.push(':');
                receiver.push_str(&ty_text(v, w, sigs, ty));
            }
            params.push(receiver);
        }
        for p in &f.params {
            params.push(format!(
                "{}{}",
                mode_text(p.mode),
                ty_text(v, w, sigs, p.ty)
            ));
        }
        fa.uses.insert(
            f.node,
            format!(
                "fn{} {}<{}>({}) -> {}{}",
                if f.logic { " logic" } else { "" },
                f.name,
                f.generics.len(),
                params.join(", "),
                mode_text(f.ret_mode),
                ty_text(v, w, sigs, f.ret)
            ),
        );
        let Some(body) = checked.bodies[i].as_ref().or(checked.logical[i].as_ref()) else {
            continue;
        };
        let v = View {
            global: &sigs.interner,
            local: &body.local,
        };
        for (n, t) in &body.exprs {
            fa.uses
                .insert(*n, format!("expr {}", ty_text(v, w, sigs, *t)));
        }
        for (d, l) in &body.locals {
            fa.uses.insert(
                *d,
                format!(
                    "local {}{}{}",
                    if l.mutable { "mut " } else { "" },
                    mode_text(l.mode),
                    ty_text(v, w, sigs, l.ty)
                ),
            );
        }
    }
    // the logical code of declarations other than functions: struct field
    // types, statics' types and associated values with indices
    let written = checked
        .written_types
        .iter()
        .map(|(item, body)| (w.item(*item).file, body));
    let associated = sigs
        .impls
        .iter()
        .zip(&checked.associated)
        .flat_map(|(imp, bodies)| bodies.iter().flatten().map(move |body| (imp.file, body)));
    for (file, body) in written.chain(associated) {
        if w.beside_std(file) && !alone {
            continue;
        }
        let fa = out.files.entry(file_key(w, file)).or_default();
        let v = View {
            global: &sigs.interner,
            local: &body.local,
        };
        for (n, t) in &body.exprs {
            fa.uses
                .insert(*n, format!("expr {}", ty_text(v, w, sigs, *t)));
        }
    }
    for (i, ft) in checked.files.iter().enumerate() {
        let f = FileId(i as u32);
        if w.beside_std(f) && !alone {
            continue;
        }
        let file = w.file(f);
        let source = proverb_syntax::Source::new(&file.path, &file.text);
        let fa = out.files.entry(file_key(w, f)).or_default();
        for d in &ft.diags {
            let (line, _) = source.line_col(d.primary.span.start);
            *fa.errors
                .entry((d.code.to_string(), line as u32))
                .or_default() += 1;
        }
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
fn token_text(world: &World, key: &(String, String), at: u32) -> String {
    let Some(file) = world
        .files
        .iter()
        .enumerate()
        .find_map(|(i, file)| (file_key(world, FileId(i as u32)) == *key).then_some(file))
    else {
        return String::new();
    };
    let (parsed, path, text) = (&file.parsed, &file.path, &file.text);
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
                    fa.bind(at as u32, def.to_string());
                }
            }
            for e in f["errors"].as_array().into_iter().flatten() {
                if let (Some(code), Some(line)) = (e[0].as_str(), e[1].as_u64()) {
                    *fa.errors
                        .entry((code.to_string(), line as u32))
                        .or_default() += 1;
                }
            }
            if let Some(sites) = f.get("owned_assumptions") {
                for [expression, declaration, marker] in
                    serde_json::from_value::<Vec<[u32; 3]>>(sites.clone())
                        .expect("each owned assumption has three syntax nodes")
                {
                    fa.owned_assumptions
                        .insert(expression, (declaration, marker));
                }
            }
            if let Some(sites) = f.get("trust_sites") {
                for (at, owner) in serde_json::from_value::<Vec<(u32, Option<u32>)>>(sites.clone())
                    .expect("reference trust sites must contain byte offsets")
                {
                    fa.trust_sites.insert(at, owner);
                }
            }
            for k in f["skipped"].as_array().into_iter().flatten() {
                let n = |i: usize| k[i].as_u64().unwrap_or(0) as u32;
                fa.skipped.push(Skipped {
                    include_root: k.get(5).and_then(Value::as_bool).unwrap_or(false),
                    from: n(0),
                    to: n(1),
                    lines: (n(2), n(3)),
                    why: k[4].as_str().unwrap_or("").to_string(),
                });
            }
            fa.without(&fa.skipped.clone());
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

/// Export only the compiler trees. The shared rule model derives its
/// own binding IDs and types, and runs independently of compiler answers.
pub fn shared_input(
    root: &Path,
    out: &Path,
    filter: Option<&str>,
    fixtures: bool,
    generated: Option<&Path>,
) -> bool {
    let mut kinds = Vec::new();
    let mut cases = Vec::new();
    let directory = if fixtures {
        "lean/Reference/finish"
    } else {
        "litmus"
    };
    let directory = generated
        .map(Path::to_path_buf)
        .unwrap_or_else(|| root.join(directory));
    for path in repo::files(&directory, "prvb") {
        let name = repo::rel(generated.unwrap_or(root), &path);
        if filter.is_some_and(|needle| !name.contains(needle)) {
            continue;
        }
        let source = match fs::read_to_string(&path) {
            Ok(source) => source,
            Err(e) => {
                eprintln!("cannot read {name}: {e}");
                return false;
            }
        };
        let packages = PackageSource::from_example(&source);
        let packages: Vec<_> = packages
            .iter()
            .map(|package| package_json(package, &mut kinds, None, Stage::Resolve))
            .collect();
        cases.push(json!({ "name": name, "packages": packages }));
    }
    let value = json!({
        "kinds": kinds.iter().map(|(name, _)| name).collect::<Vec<_>>(),
        "tokens": kinds.iter().map(|(_, token)| token).collect::<Vec<_>>(),
        "cases": cases,
    });
    if let Err(e) = fs::write(out, value.to_string()) {
        eprintln!("cannot write {}: {e}", out.display());
        return false;
    }
    true
}

/// Export the structural prefix and its separately checked proof declarations.
pub fn shared_library(out: &Path) -> bool {
    let export = || -> Result<(), Box<dyn std::error::Error>> {
        crate::proof_library::export_declarations(out)?;
        let library = proverb_sysroot::ensure(proverb_target::Target::LITTLE_64, &mut |warning| {
            eprintln!("{warning}");
        })?;
        let mut store = library.new_store();
        let json = proverb_core::chapter13::terms::with_store(&mut store, || {
            serde_json::to_vec(&library.program)
        })?;
        fs::write(out, json)?;
        Ok(())
    };
    if let Err(error) = export() {
        eprintln!("shared-library: {error}");
        return false;
    }
    true
}

/// Check generated single-file programs through the compiler's Core checker.
pub fn shared_check(list: &Path, out: &Path, jobs: usize) -> bool {
    let run = || -> Result<(), Box<dyn std::error::Error>> {
        let paths: Vec<String> = serde_json::from_slice(&fs::read(list)?)?;
        let target = proverb_target::Target::LITTLE_64;
        let library = proverb_sysroot::ensure(target, &mut |warning| eprintln!("{warning}"))?;
        let rows = proverb_resolve::in_parallel(paths.len(), jobs, |i| {
            let (verdict, detail) = match fs::read_to_string(&paths[i]) {
                Err(error) => ("unavailable", vec![error.to_string()]),
                Ok(source) => match proverb_testkit::checked::finished(&source, target, &library) {
                    Ok(_) => ("accept", vec![]),
                    Err(error) => ("reject", vec![error]),
                },
            };
            serde_json::json!({ "verdict": verdict, "detail": detail })
        });
        fs::write(out, serde_json::to_vec(&rows)?)?;
        Ok(())
    };
    if let Err(error) = run() {
        eprintln!("shared-check: {error}");
        return false;
    }
    true
}

/// Run the compiler through source elaboration, stopping before Core
/// checking or hole filling. The input lists the cases the model read.
pub fn shared_lower(root: &Path, list: &Path, out: &Path) -> bool {
    fn answers(root: &Path, list: &Path) -> Result<Value, Box<dyn std::error::Error>> {
        let names: Vec<String> = serde_json::from_str(&fs::read_to_string(list)?)?;
        let mut replies = BTreeMap::new();
        for name in names {
            let source = fs::read_to_string(root.join(&name))?;
            let result = match proverb_testkit::checked::elaborated(
                &source,
                proverb_target::Target::LITTLE_64,
            ) {
                Ok(_) => json!({ "verdict": "accept", "detail": [] }),
                Err(why) => json!({ "verdict": "reject", "detail": [why.trim_end()] }),
            };
            replies.insert(name, result);
        }
        Ok(json!(replies))
    }
    match answers(root, list).and_then(|value| {
        fs::write(out, value.to_string())?;
        Ok(())
    }) {
        Ok(()) => true,
        Err(e) => {
            eprintln!("shared-lower: {e}");
            false
        }
    }
}

/// Whether one of the changed files, given from the repository's root, is
/// part of the case: its file, a file under its folder, or for the standard
/// library alone, a file of `std`.
fn from_one_of(case: &str, changed: &[String]) -> bool {
    let path = case.split('#').next().unwrap_or(case);
    changed.iter().any(|file| {
        file.strip_prefix(path)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
    })
}

/// Compare the stage with its reference. `filter` keeps only the cases
/// whose name contains it, `changed` only those one of these files is part
/// of, and `pointer_bits` one of the two widths that
/// type checking is compared for.
pub fn compare(
    root: &Path,
    stage: &str,
    filter: Option<&str>,
    verbose: bool,
    pointer_bits: Option<u32>,
    changed: Option<&[String]>,
) -> bool {
    if stage == "configuration" {
        return crate::configuration_reference::compare(root);
    }
    if stage == "parse" {
        return crate::parse_reference::compare(root, filter, verbose);
    }
    if stage == "types" {
        // Drop one target's resolved corpus before building the other. This
        // keeps independent-width coverage without doubling peak memory.
        let mut agree = true;
        for bits in [32, 64] {
            if pointer_bits.is_none_or(|only| only == bits) {
                agree &= compare_target(root, stage, filter, verbose, bits, changed);
            }
        }
        agree
    } else {
        compare_target(root, stage, filter, verbose, 64, changed)
    }
}

/// How many programs are resolved and given to the reference at once: each
/// takes up to 250 MB for the types.
const CHUNK: usize = 32;

fn compare_target(
    root: &Path,
    stage: &str,
    filter: Option<&str>,
    verbose: bool,
    pointer_bits: u32,
    changed: Option<&[String]>,
) -> bool {
    let stage = match stage {
        "resolve" => Stage::Resolve,
        "types" => Stage::Types,
        _ => {
            eprintln!("error: the stages with a reference are `resolve` and `types`");
            return false;
        }
    };
    let exe = root.join("lean/.lake/build/bin/reference");
    if !exe.is_file() {
        eprintln!("error: build the reference first: `cd lean && lake build reference`");
        return false;
    }
    let mut cases = corpus(root);
    if let Some(changed) = changed {
        cases.retain(|c| from_one_of(&c.name, changed));
    }
    if let Some(f) = filter {
        cases.retain(|c| c.name.contains(f));
    }
    if stage == Stage::Types {
        for c in &mut cases {
            c.name.push_str(&format!("@{pointer_bits}"));
            c.pointer_bits = pointer_bits;
        }
    }
    let dir = root.join("compiler/target/lean-compare");
    let _ = fs::create_dir_all(&dir);
    let (inp, outp) = (
        dir.join(format!("{}-{pointer_bits}-in.json", stage.name())),
        dir.join(format!("{}-{pointer_bits}-out.json", stage.name())),
    );
    let (mut uses, mut errors, mut bad_cases, mut skipped) = (0usize, 0usize, 0usize, 0usize);
    let mut unsupported: BTreeMap<String, usize> = BTreeMap::new();
    let mut not_checked: BTreeMap<String, usize> = BTreeMap::new();
    let mut shown = 0usize;
    // Some of the programs at a time: a resolved program holds its own
    // copy of the standard library, so the whole corpus at once takes
    // more memory than a CI machine has.
    let compared = cases.len();
    let mut rest = cases.into_iter();
    loop {
        let mut cases: Vec<Case> = rest.by_ref().take(CHUNK).collect();
        if cases.is_empty() {
            break;
        }
        if stage == Stage::Types {
            // Include the selected std sources in the serialized input too,
            // of these programs alone: each gets its own copy.
            for c in &mut cases {
                let target = c.target();
                let packages = std::mem::take(&mut c.packages);
                c.packages = proverb_resolve::with_std_for_target(packages, target);
            }
        }
        // each case resolved once, by the compiler
        let resolved: Vec<Resolved> = proverb_resolve::in_parallel(cases.len(), 0, |i| {
            proverb_resolve::resolve(cases[i].packages.clone())
        });
        if let Err(e) = fs::write(&inp, input(&cases, &resolved, stage).to_string()) {
            eprintln!("error: cannot write {}: {e}", inp.display());
            return false;
        }
        // Lean can otherwise return an inhabited fallback after a panic
        // and write a plausible answer with a successful exit status.
        let status = Command::new(&exe)
            .env("LEAN_ABORT_ON_PANIC", "1")
            .arg(stage.name())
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
        // the compiler's answers, each case on its own: in parallel
        let answers = proverb_resolve::in_parallel(cases.len(), 0, |i| {
            let (case, r) = (&cases[i], &resolved[i]);
            let alone = case.packages.is_empty() || case.packages.iter().all(|p| p.standard);
            match stage {
                Stage::Resolve => answer_of(r, alone),
                Stage::Types => types_of(r, alone, case.target()),
            }
        });
        for ((case, resolved_case), mut ours) in cases.iter().zip(&resolved).zip(answers) {
            for f in ours.files.values_mut() {
                f.errors.retain(|(code, _), _| codes.contains(code));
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
            // what the reference did not check is not compared, and is counted
            for (key, f) in &t.files {
                for k in &f.skipped {
                    *not_checked.entry(k.why.clone()).or_default() += 1;
                }
                if let Some(o) = ours.files.get_mut(key) {
                    o.without(&f.skipped);
                }
            }
            let mut lines = Vec::new();
            let keys: BTreeSet<&(String, String)> =
                ours.files.keys().chain(t.files.keys()).collect();
            let empty = FileAnswer::default();
            for key in keys {
                let a = ours.files.get(key).unwrap_or(&empty);
                let b = t.files.get(key).unwrap_or(&empty);
                uses += a.uses.len();
                errors += a.errors.values().sum::<usize>();
                let ats: BTreeSet<&u32> = a.uses.keys().chain(b.uses.keys()).collect();
                for at in ats {
                    let (x, y) = (a.uses.get(at), b.uses.get(at));
                    if x != y {
                        lines.push(format!(
                            "  {}/{} token {at}{}: compiler {}, reference {}",
                            key.0,
                            key.1,
                            token_text(&resolved_case.world, key, *at),
                            x.map_or("nothing", |s| s.as_str()),
                            y.map_or("nothing", |s| s.as_str())
                        ));
                    }
                }
                if a.owned_assumptions != b.owned_assumptions {
                    lines.push(format!(
                        "{} {} owned assumptions: compiler {:?}, Lean {:?}",
                        key.0, key.1, a.owned_assumptions, b.owned_assumptions
                    ));
                }
                if a.trust_sites != b.trust_sites {
                    lines.push(format!(
                        "  {}/{} trust sites and their owners (byte offsets): compiler {:?}, reference {:?}",
                        key.0, key.1, a.trust_sites, b.trust_sites
                    ));
                }
                let diagnostic_keys: BTreeSet<_> = a.errors.keys().chain(b.errors.keys()).collect();
                for e in diagnostic_keys {
                    let ours = a.errors.get(e).copied().unwrap_or(0);
                    let theirs = b.errors.get(e).copied().unwrap_or(0);
                    if ours != theirs {
                        lines.push(format!(
                            "  {}/{} line {}: {} reported {ours} time(s) by the compiler, {theirs} by the reference",
                            key.0, key.1, e.1, e.0
                        ));
                    }
                }
            }
            if !lines.is_empty() {
                bad_cases += 1;
                // the first few in full, the rest by name
                eprintln!("disagreement: {}", case.name);
                if verbose || shown < 10 {
                    shown += 1;
                    for l in lines.iter().take(if verbose { usize::MAX } else { 8 }) {
                        eprintln!("{l}");
                    }
                }
            }
        }
    }
    println!(
        "{}: {} programs, {} compared ({uses} {}, {errors} errors), {bad_cases} disagree",
        stage.name(),
        compared,
        compared - skipped,
        match stage {
            Stage::Resolve => "names",
            Stage::Types => "types",
        }
    );
    if !not_checked.is_empty() {
        println!("not covered by the reference yet, functions not compared:");
        for (what, n) in &not_checked {
            println!("  {what}: {n}");
        }
    }
    if !unsupported.is_empty() {
        println!("not covered by the reference yet, programs not compared:");
        for (what, n) in &unsupported {
            println!("  {what}: {n}");
        }
    }
    bad_cases == 0
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn references_see_the_expanded_declaration_indices() {
        let source = "#[derive(PartialEq)] struct Tag { id: u32 }";
        let packages = PackageSource::from_example(source);
        let r = proverb_resolve::resolve(packages.clone());
        let file = r
            .world
            .files
            .iter()
            .find(|f| f.expansion.is_some() && f.text.starts_with(source))
            .expect("the fixture should expand an implementation");
        let cases = [Case {
            name: "derived".into(),
            pointer_bits: 64,
            packages,
            asm: None,
        }];
        for stage in [Stage::Resolve, Stage::Types] {
            let input = input(&cases, std::slice::from_ref(&r), stage);
            let trees = input["cases"][0]["packages"].as_array().unwrap();
            let app = trees.iter().find(|p| p["standard"] == false).unwrap();
            let tree = &app["files"][0];
            assert_eq!(
                tree["elems"].as_array().unwrap().len(),
                file.parsed.tree.len() * 4
            );
            assert_eq!(tree["text"], file.text.as_str());

            // The shared std tree is serialized separately from each
            // client. Closure bounds add tokens before later declarations.
            let (index, expanded) = r
                .world
                .files
                .iter()
                .enumerate()
                .find(|(_, f)| f.text.contains("$Closure"))
                .expect("the standard library has a closure parameter");
            let (_, path) = file_key(&r.world, FileId(index as u32));
            let shared = input["std"]["files"]
                .as_array()
                .unwrap()
                .iter()
                .find(|f| f["path"] == path)
                .unwrap();
            assert_eq!(shared["text"], expanded.text.as_str());
            assert_eq!(
                shared["elems"].as_array().unwrap().len(),
                expanded.parsed.tree.len() * 4
            );
        }
    }

    #[test]
    fn comparison_keeps_replacement_standard_sources() {
        let custom = PackageSource {
            layout: Default::default(),
            name: "std".into(),
            standard: true,
            shown_under: String::new(),
            files: vec![("custom.prvb".into(), "pub struct Custom {}".into())],
        };
        let cases = vec![Case {
            name: "replacement".into(),
            pointer_bits: 64,
            packages: vec![custom.clone()],
            asm: None,
        }];
        let resolved = vec![proverb_resolve::resolve(vec![custom])];
        let serialized = input(&cases, &resolved, Stage::Types);
        assert_eq!(
            serialized["cases"][0]["packages"].as_array().unwrap().len(),
            1
        );
        assert_eq!(serialized["cases"][0]["alone"], true);
    }
}

#[cfg(test)]
mod changed_tests {
    use super::from_one_of;

    #[test]
    fn a_case_is_selected_by_its_file_or_one_under_its_folder() {
        let changed = |file: &str| vec![file.to_string()];
        assert!(from_one_of("litmus/a.prvb", &changed("litmus/a.prvb")));
        assert!(from_one_of("litmus/a.md#2", &changed("litmus/a.md")));
        assert!(from_one_of(
            "c/ui/one",
            &changed("c/ui/one/app/src/main.prvb")
        ));
        assert!(from_one_of("std", &changed("std/src/any.prvb")));
        assert!(!from_one_of(
            "c/ui/one",
            &changed("c/ui/one-more/app/src/main.prvb")
        ));
        assert!(!from_one_of("litmus/a.prvb", &[]));
    }
}
