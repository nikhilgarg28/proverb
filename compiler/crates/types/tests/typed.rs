//! The typed trees handed to elaboration (`proverb-typed`).

use proverb_resolve::{PackageSource, resolve};
use proverb_types::{check_beside_checked_std, check_with_locals, typed_out};
use std::fs;
use std::path::PathBuf;

fn here() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// Each `tests/typed/*.prvb` is one package; its trees, or why a
/// declaration has none, are recorded beside it as `.json`. Run with
/// `BLESS=1` to record what is produced now.
#[test]
fn typed_trees_are_as_recorded() {
    let mut wrong = Vec::new();
    let mut cases: Vec<PathBuf> = fs::read_dir(here().join("tests/typed"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "prvb"))
        .collect();
    cases.sort();
    assert!(!cases.is_empty());
    for case in cases {
        // A file is a package of one module, as a script is (RFC 0026).
        let resolved = resolve(vec![PackageSource::read(&case).unwrap()]);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        // the library's own trees are `std_coverage_is_as_recorded`'s
        let checked = check_beside_checked_std(&resolved, 1, true, proverb_target::Target::host());
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let mut out = String::new();
        for (_, tree) in typed_out::emit_all(&resolved, &checked) {
            match tree {
                Ok(decl) => out += &serde_json::to_string_pretty(&decl).unwrap(),
                Err(why) => out += &format!("no tree: node {}: {}", why.node, why.what),
            }
            out.push('\n');
        }
        let recorded = case.with_extension("json");
        if std::env::var_os("BLESS").is_some() {
            fs::write(&recorded, &out).unwrap();
        } else if fs::read_to_string(&recorded).unwrap_or_default() != out {
            wrong.push(format!("{}: differs; produced:\n{out}", recorded.display()));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// How much of the accepted litmus corpus has trees: the count of
/// declarations with one, then each reason a declaration has none with
/// its count, recorded in `tests/typed/coverage.txt`. It moves as the
/// emitter grows; record with `BLESS=1`.
#[test]
fn litmus_coverage_is_as_recorded() {
    let mut programs = Vec::new();
    fn walk(dir: &std::path::Path, out: &mut Vec<PathBuf>) {
        let mut entries: Vec<PathBuf> = fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        entries.sort();
        for path in entries {
            if path.is_dir() {
                walk(&path, out);
            } else if path.to_string_lossy().ends_with(".accept.prvb") {
                out.push(path);
            }
        }
    }
    walk(&here().join("../../../litmus"), &mut programs);
    let mut trees = 0usize;
    let mut reasons = std::collections::BTreeMap::<String, usize>::new();
    for path in programs {
        let text = fs::read_to_string(&path).unwrap();
        let resolved = resolve(PackageSource::from_example(&text));
        if resolved.errors() > 0 {
            continue;
        }
        let checked = check_beside_checked_std(&resolved, 1, true, proverb_target::Target::host());
        if checked.errors() > 0 {
            continue;
        }
        for (_, tree) in typed_out::emit_all(&resolved, &checked) {
            match tree {
                Ok(_) => trees += 1,
                Err(why) => {
                    // `TYPED_WHY=<reason>` prints where each declaration with that reason stops
                    if std::env::var("TYPED_WHY").is_ok_and(|w| w == why.what) {
                        eprintln!("{}: node {}", path.display(), why.node);
                    }
                    *reasons.entry(why.what).or_default() += 1
                }
            }
        }
    }
    let mut out = format!("trees: {trees}\n");
    let mut by_count: Vec<_> = reasons.into_iter().collect();
    by_count.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    for (what, n) in by_count {
        out += &format!("{n}: {what}\n");
    }
    let recorded = here().join("tests/typed/coverage.txt");
    if std::env::var_os("BLESS").is_some() {
        fs::write(&recorded, &out).unwrap();
    } else {
        assert_eq!(fs::read_to_string(&recorded).unwrap_or_default(), out);
    }
}

/// What of the standard library has a typed tree, and why the rest has
/// none. Elaboration takes the standard library's trees once.
#[test]
fn std_coverage_is_as_recorded() {
    let resolved = resolve(PackageSource::from_example("fn main() {}"));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let mut trees = 0usize;
    let mut reasons = std::collections::BTreeMap::<String, Vec<String>>::new();
    for (file, name, tree) in typed_out::emit_std_named(&resolved, &checked) {
        match tree {
            Ok(_) => trees += 1,
            Err(why) => {
                // `TYPED_WHY=<reason>` prints each declaration with it, and where it stops
                if std::env::var("TYPED_WHY").is_ok_and(|w| w == why.what) {
                    let f = resolved.world.file(proverb_resolve::FileId(file));
                    let at = f.parsed.tree.node(why.node);
                    eprintln!("{name}: {}", at.text(&f.text).lines().next().unwrap_or(""));
                }
                reasons.entry(why.what).or_default().push(String::new())
            }
        }
    }
    let mut out = format!("trees: {trees}\n");
    let mut by_count: Vec<_> = reasons.into_iter().map(|(w, v)| (w, v.len())).collect();
    by_count.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    for (what, n) in by_count {
        out += &format!("{n}: {what}\n");
    }
    let recorded = here().join("tests/typed/std-coverage.txt");
    if std::env::var_os("BLESS").is_some() {
        fs::write(&recorded, &out).unwrap();
    } else {
        assert_eq!(fs::read_to_string(&recorded).unwrap_or_default(), out);
    }
}

/// A typed tree as text in which nothing depends on how its tables are
/// numbered: each type, path and term is written out where it is named,
/// each local is numbered by where it is first met, and syntax nodes are
/// left out.
/// `text` with the mark of each implementation (`impl#1a2b3c4d`) left out.
fn unmarked(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find("impl#") {
        out.push_str(&rest[..at + 5]);
        rest = &rest[at + 5..];
        let n = rest
            .find(|c: char| !c.is_ascii_hexdigit())
            .unwrap_or(rest.len());
        rest = &rest[n..];
    }
    out.push_str(rest);
    out
}

fn written_out(decl: &proverb_typed::TypedDecl, text: &str, locals: &mut Vec<u32>) -> String {
    let proverb_typed::DeclKind::Fn(f) = &decl.kind else {
        panic!("not a function");
    };
    let mut out = String::new();
    let mut rest = text;
    'scan: while !rest.is_empty() {
        for kind in ["TyId(", "PathId(", "TermId(", "NodeId(", "LocalId("] {
            let Some(after) = rest.strip_prefix(kind) else {
                continue;
            };
            let digits = after.chars().take_while(char::is_ascii_digit).count();
            if digits == 0 || !after[digits..].starts_with(')') {
                continue;
            }
            let n: u32 = after[..digits].parse().unwrap();
            rest = &after[digits + 1..];
            out += &match kind {
                "TyId(" => written_out(decl, &format!("{:?}", decl.tys[n as usize]), locals),
                "PathId(" => format!("{:?}", decl.paths[n as usize]),
                "TermId(" => written_out(decl, &format!("{:?}", decl.terms[n as usize]), locals),
                "NodeId(" => "_".to_string(),
                _ => match locals.iter().position(|l| *l == n) {
                    Some(at) => format!("local {at}"),
                    None => {
                        locals.push(n);
                        let l = &f.locals[n as usize];
                        let ty = written_out(decl, &format!("{:?}", l.ty), locals);
                        format!(
                            "local {} ({}{}: {ty})",
                            locals.len() - 1,
                            if l.mutable { "mut " } else { "" },
                            l.name
                        )
                    }
                },
            };
            continue 'scan;
        }
        let c = rest.chars().next().unwrap();
        out.push(c);
        rest = &rest[c.len_utf8()..];
    }
    out
}

/// Placing a macro's template gives the tree of the code written by hand
/// (`macro.use.expansion`): for each `tests/placed/NAME.prvb`, every
/// function of `NAME.hand.prvb`, the same program with each use of a
/// macro written out, has the same tree up to numbering. The hand-written
/// program goes through none of the placement code.
#[test]
fn placed_templates_are_the_code_written_by_hand() {
    let trees = |path: &PathBuf| {
        let resolved = resolve(vec![PackageSource::read(path).unwrap()]);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let mut out = std::collections::BTreeMap::new();
        for (_, tree) in typed_out::emit_all(&resolved, &checked) {
            let decl = tree.unwrap_or_else(|why| panic!("no tree: {}", why.what));
            let proverb_typed::DeclKind::Fn(f) = &decl.kind else {
                continue;
            };
            // the package is named after its file
            let name = decl.paths[decl.path.0 as usize]
                .split_once("::")
                .map_or(String::new(), |(_, rest)| rest.to_string());
            let text = format!("{:?} -> {:?} {:?}", f.params, f.ret, f.body);
            // a path without the name of its package
            let package = decl.paths[decl.path.0 as usize]
                .split_once("::")
                .map_or(String::new(), |(package, _)| format!("\"{package}::"));
            let text = written_out(&decl, &text, &mut Vec::new()).replace(&package, "\"");
            // an implementation's mark is its identity in its module, which
            // differs between the two programs
            out.insert(unmarked(&name), unmarked(&text));
        }
        out
    };
    let mut cases: Vec<PathBuf> = fs::read_dir(here().join("tests/placed"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.to_string_lossy().ends_with(".hand.prvb"))
        .collect();
    cases.sort();
    assert!(!cases.is_empty());
    for hand in cases {
        let placed = PathBuf::from(hand.to_string_lossy().replace(".hand.prvb", ".prvb"));
        let (hand, placed) = (trees(&hand), trees(&placed));
        assert!(!hand.is_empty());
        for (name, by_hand) in &hand {
            assert_eq!(placed.get(name), Some(by_hand), "`{name}`");
        }
    }
}
