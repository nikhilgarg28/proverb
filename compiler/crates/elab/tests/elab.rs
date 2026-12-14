//! Elaboration against packages written for it. Decided source programs
//! run through the driver verdict sweeps and testkit diagnostic marks.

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
