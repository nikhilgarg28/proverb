//! Macro uses, expanded and then checked by every stage after: against
//! packages written for it in `tests/ui`.

use proverb_elab::{check_core, elaborate};
use proverb_resolve::{PackageSource, resolve};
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

/// The expanded text of each file expansion changed, then what each stage
/// reports, as text, up to the core checker's verdict.
fn run(sources: Vec<PackageSource>) -> (String, Vec<proverb_syntax::Code>) {
    let resolved = resolve(sources);
    let mut out = String::new();
    for f in &resolved.world.files {
        if f.shown.is_some() {
            // a line blanked by expansion is shown empty
            let text: Vec<&str> = f.text.trim_end().lines().map(str::trim_end).collect();
            out.push_str(&format!("== expanded {}\n{}\n", f.path, text.join("\n")));
        }
    }
    out.push_str("== reported\n");
    let mut codes: Vec<proverb_syntax::Code> = resolved
        .files
        .iter()
        .flat_map(|f| f.diags.iter().map(|d| d.code))
        .collect();
    out.push_str(&resolved.render());
    if resolved.errors() > 0 {
        return (out, codes);
    }
    let checked = check_with_locals(&resolved, 1);
    out.push_str(&checked.render(&resolved));
    codes.extend(
        checked
            .files
            .iter()
            .flat_map(|f| f.diags.iter().map(|d| d.code)),
    );
    if checked.errors() > 0 {
        return (out, codes);
    }
    let elaborated = elaborate(&resolved, &checked, 0);
    out.push_str(&elaborated.render(&resolved));
    codes.extend(elaborated.diags.iter().map(|(_, d)| d.code));
    if !elaborated.diags.is_empty() {
        return (out, codes);
    }
    match check_core(&resolved, &elaborated) {
        Some((file, d)) => {
            let f = resolved.world.file(file);
            out.push_str(&proverb_syntax::render_text(&f.source(), &d));
            out.push('\n');
            codes.push(d.code);
        }
        None => out.push_str("the core checker accepts the program\n"),
    }
    (out, codes)
}

/// Each directory of `tests/ui` holds packages, each a directory. What
/// expansion and the stages after it give is recorded in `expected.txt`.
/// A case whose name ends in `.accept` must be accepted by every stage, and
/// one ending in `.reject` must not. Run with `BLESS=1` to record.
#[test]
fn macro_uses_expand_and_check_as_recorded() {
    // every spliced tree is compared with a parse of its text
    // SAFETY: set before any thread of this test reads the environment
    unsafe { std::env::set_var("PROVERB_VERIFY_SPLICES", "1") };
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
        let (out, codes) = run(sources);
        let name = case.file_name().unwrap().to_string_lossy().to_string();
        if name.ends_with(".accept") && !codes.is_empty() {
            wrong.push(format!("{name}: rejected with {codes:?}"));
        }
        if name.ends_with(".reject") && codes.is_empty() {
            wrong.push(format!("{name}: accepted"));
        }
        seen.extend(codes);
        recorded(&case.join("expected.txt"), &out, &mut wrong);
    }
    for code in proverb_macros::codes::ALL {
        if !seen.contains(code) {
            wrong.push(format!("no case in tests/ui produces {code}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
