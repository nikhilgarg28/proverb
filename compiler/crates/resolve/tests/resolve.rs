//! Name resolution against packages written for it, against the litmus
//! programs, and against damaged programs.

use proverb_resolve::{PackageSource, codes, resolve};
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

fn bless() -> bool {
    std::env::var_os("BLESS").is_some()
}

/// Compare what was produced with what is recorded, or record it.
fn recorded(path: &Path, produced: &str, wrong: &mut Vec<String>) {
    if bless() {
        fs::write(path, produced).unwrap();
    } else if fs::read_to_string(path).unwrap_or_default() != produced {
        wrong.push(format!(
            "== {}: recorded and produced differ; produced:\n{produced}",
            path.display()
        ));
    }
}

/// Each directory of `tests/ui` holds one or more packages, each a
/// directory. Its errors are recorded in `errors.txt`, and if there is a
/// `names.txt`, what every name refers to. Run with `BLESS=1` to record
/// what is produced now; read the difference before committing it.
#[test]
fn packages_resolve_as_recorded() {
    let mut wrong = Vec::new();
    let mut seen = Vec::new();
    for case in sorted(&here().join("tests/ui")) {
        let sources: Vec<PackageSource> = sorted(&case)
            .into_iter()
            .filter(|p| p.is_dir())
            .map(|dir| {
                let mut source = PackageSource::read(&dir).unwrap();
                // as the packages would be named from where they are kept
                source.shown_under = source.name.clone();
                source
            })
            .collect();
        assert!(!sources.is_empty(), "{} has no package", case.display());
        let resolved = resolve(sources);
        for f in &resolved.files {
            seen.extend(f.diags.iter().map(|d| d.code));
        }
        recorded(&case.join("errors.txt"), &resolved.render(), &mut wrong);
        let names = case.join("names.txt");
        if names.exists() {
            recorded(&names, &resolved.dump(), &mut wrong);
        }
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
    assert!(out.len() >= 110);
    out
}

/// Each litmus program is a package, of one file unless it marks others
/// with `// file:`. Most resolve with no
/// error. `tests/litmus.txt` records the rest: the names each uses and
/// never declares, and any other error. A program leaves the list when it
/// is completed; none should join it.
#[test]
fn the_litmus_programs_resolve_as_recorded() {
    let mut out = String::new();
    for path in litmus() {
        // a program of several files marks each with `// file:`
        let text = fs::read_to_string(&path).unwrap();
        let resolved = resolve(PackageSource::from_example(&text));
        let mut found: Vec<String> = Vec::new();
        for d in resolved.files.iter().flat_map(|f| &f.diags) {
            found.push(if d.code == codes::UNRESOLVED {
                d.message.split('`').nth(1).unwrap_or("?").to_string()
            } else {
                d.code.to_string()
            });
        }
        if !found.is_empty() {
            let name = path.strip_prefix(here().join("../../../litmus")).unwrap();
            out.push_str(&format!("{}: {}\n", name.display(), found.join(" ")));
        }
    }
    let mut wrong = Vec::new();
    recorded(&here().join("tests/litmus.txt"), &out, &mut wrong);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A program cut short anywhere is still resolved to the end.
#[test]
fn damaged_programs_are_resolved() {
    let mut seed = 3u64;
    let mut below = |n: usize| {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((seed >> 33) as usize) % n.max(1)
    };
    for path in litmus() {
        let text = fs::read_to_string(&path).unwrap();
        for _ in 0..12 {
            let mut cut = below(text.len());
            while !text.is_char_boundary(cut) {
                cut -= 1;
            }
            // the start, and the end moved to the front
            for damaged in [
                text[..cut].to_string(),
                format!("{}{}", &text[cut..], &text[..cut]),
            ] {
                let resolved = resolve(vec![PackageSource {
                    name: "p".to_string(),
                    shown_under: String::new(),
                    files: vec![("f.prvb".to_string(), damaged)],
                }]);
                // every error can be shown
                let _ = resolved.render();
                let _ = resolved.dump();
            }
        }
    }
}
