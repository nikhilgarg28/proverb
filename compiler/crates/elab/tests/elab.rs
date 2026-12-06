//! Elaboration against packages written for it, and against the litmus
//! programs.

use proverb_elab::{check_core, codes, elaborate};
use proverb_resolve::{PackageSource, resolve};
use proverb_syntax::Source;
use proverb_types::check_with_locals;
use std::fs;
use std::path::{Path, PathBuf};

fn here() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn sorted(dir: &Path) -> Vec<PathBuf> {
    let mut all: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|e| e.unwrap().path())
        .collect();
    all.sort();
    all
}

fn recorded(path: &Path, produced: &str, wrong: &mut Vec<String>) {
    if std::env::var_os("BLESS").is_some() {
        fs::write(path, produced).unwrap();
    } else if fs::read_to_string(path).unwrap_or_default() != produced {
        wrong.push(format!(
            "== {}: recorded and produced differ; produced:\n{produced}",
            path.display()
        ));
    }
}

/// Elaborate packages and check the core: what is reported, as text, and
/// the core program.
fn run(sources: Vec<PackageSource>) -> (String, String, Vec<proverb_syntax::Code>) {
    let resolved = resolve(sources);
    let checked = check_with_locals(&resolved, 1);
    let mut out = format!("{}{}", resolved.render(), checked.render(&resolved));
    let mut codes = Vec::new();
    if resolved.errors() + checked.errors() > 0 {
        return (out, String::new(), codes);
    }
    let elaborated = elaborate(&resolved, &checked, 0);
    out.push_str(&elaborated.render(&resolved));
    codes.extend(elaborated.diags.iter().map(|(_, d)| d.code));
    match check_core(&resolved, &elaborated) {
        Some((file, d)) => {
            let f = resolved.world.file(file);
            out.push_str(&proverb_syntax::render_text(
                &Source::new(&f.path, &f.text),
                &d,
            ));
            out.push('\n');
            codes.push(d.code);
        }
        None => out.push_str("the core checker accepts the program\n"),
    }
    let core = serde_json::to_string_pretty(&elaborated.program).unwrap() + "\n";
    (out, core, codes)
}

#[test]
fn same_named_file_helpers_keep_their_identity_after_an_insertion() {
    let fixture = "// file: a.prvb\nfn helper() -> u32 { 1u32 }\nfn one() -> u32 { helper() }\n// file: b.prvb\nfn helper() -> u32 { 2u32 }\nfn two() -> u32 { helper() }";
    let build = |text: &str, directory: &str| {
        let mut packages = PackageSource::from_example(text);
        packages[0].shown_under = directory.into();
        let (diagnostics, core, _) = run(packages);
        assert_eq!(diagnostics, "the core checker accepts the program\n");
        let program: serde_json::Value = serde_json::from_str(&core).unwrap();
        program["fns"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|f| {
                let name = f["name"].as_str().unwrap();
                (name.starts_with("helper#") || matches!(name, "one" | "two"))
                    .then(|| (name.to_owned(), f.clone()))
            })
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    let before = build(fixture, "checkout-a");
    assert_eq!(before.len(), 4);
    let after = build(
        &format!("// file: first.prvb\nfn other() {{}}\n{fixture}"),
        "checkout-b",
    );
    assert_eq!(before, after);
}

/// Each directory of `tests/ui` holds one or more packages. What is
/// reported is recorded in `result.txt`, and the core program in
/// `core.json`. Run with `BLESS=1` to record what is produced now.
#[test]
fn packages_elaborate_as_recorded() {
    let mut wrong = Vec::new();
    let mut seen = Vec::new();
    for case in sorted(&here().join("tests/ui")) {
        let sources: Vec<PackageSource> = sorted(&case)
            .into_iter()
            .filter(|p| p.is_dir())
            .map(|dir| {
                let mut s = PackageSource::read(&dir).unwrap();
                s.shown_under = s.name.clone();
                s
            })
            .collect();
        let (out, core, codes) = run(sources);
        seen.extend(codes);
        recorded(&case.join("result.txt"), &out, &mut wrong);
        recorded(&case.join("core.json"), &core, &mut wrong);
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    for code in codes::ALL {
        assert!(seen.contains(code), "no case in tests/ui produces {code}");
    }
}

fn litmus() -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        for path in sorted(dir) {
            if path.is_dir() {
                walk(&path, out);
            } else if path.extension().is_some_and(|e| e == "prvb") {
                out.push(path);
            }
        }
    }
    let mut out = Vec::new();
    walk(&here().join("../../../litmus"), &mut out);
    out
}

/// `tests/litmus.txt` records, for each litmus program the front end
/// accepts, what elaboration and the core checker make of it: the codes of
/// the errors elaboration reports, else how many declarations it leaves
/// out, else `core accepts` or `core rejects`. Programs leave the second
/// kind as elaboration grows.
#[test]
fn the_litmus_programs_elaborate_as_recorded() {
    let mut out = String::new();
    for path in litmus() {
        let text = fs::read_to_string(&path).unwrap();
        let resolved = resolve(PackageSource::from_example(&text));
        let checked = check_with_locals(&resolved, 1);
        if resolved.errors() + checked.errors() > 0 {
            continue;
        }
        let elaborated = elaborate(&resolved, &checked, 0);
        let name = path.strip_prefix(here().join("../../../litmus")).unwrap();
        let errors: Vec<String> = elaborated
            .diags
            .iter()
            .filter(|(_, d)| d.code != codes::NOT_YET)
            .map(|(_, d)| d.code.to_string())
            .collect();
        let verdict = if !errors.is_empty() {
            errors.join(" ")
        } else if !elaborated.diags.is_empty() {
            format!("{} left out", elaborated.diags.len())
        } else if check_core(&resolved, &elaborated).is_some() {
            "core rejects".to_string()
        } else {
            "core accepts".to_string()
        };
        out.push_str(&format!("{}: {verdict}\n", name.display()));
    }
    let mut wrong = Vec::new();
    recorded(&here().join("tests/litmus.txt"), &out, &mut wrong);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
