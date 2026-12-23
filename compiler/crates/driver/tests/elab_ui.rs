//! Each directory of `tests/elab-ui` holds one package (`app` or
//! `example`) checked as a single-file package. What it reports and the
//! exit status are recorded in `result.txt`. Run with `BLESS=1` to record
//! what is produced now.

#[path = "common/workspace.rs"]
#[allow(dead_code)]
mod workspace;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn sorted(dir: &Path) -> Vec<PathBuf> {
    let mut all: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|e| e.unwrap().path())
        .collect();
    all.sort();
    all
}

/// The package's report: the exit status, then what the compiler wrote.
fn check(case: &Path) -> String {
    let package = sorted(case)
        .into_iter()
        .find(|p| p.is_dir())
        .unwrap_or_else(|| panic!("{}: no package directory", case.display()));
    let cache = workspace::Workspace::new();
    let output = Command::new(env!("CARGO_BIN_EXE_proverb"))
        .current_dir(case)
        .env("PROVERB_CACHE_DIR", &cache.0)
        .args(["check", "--threads", "1"])
        .arg(package.strip_prefix(case).unwrap().join("main.prvb"))
        .output()
        .unwrap();
    format!(
        "exit: {}\n{}{}",
        output
            .status
            .code()
            .map_or("signal".into(), |c| c.to_string()),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
    .replace(&format!("{}/", case.display()), "")
}

#[test]
fn packages_check_as_recorded() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/elab-ui");
    let cases: Vec<PathBuf> = sorted(&root).into_iter().filter(|p| p.is_dir()).collect();
    let produced = proverb_resolve::in_parallel(cases.len(), 0, |i| check(&cases[i]));
    let mut wrong = Vec::new();
    for (case, produced) in cases.iter().zip(produced) {
        let path = case.join("result.txt");
        if std::env::var_os("BLESS").is_some() {
            fs::write(&path, &produced).unwrap();
        } else if fs::read_to_string(&path).unwrap_or_default() != produced {
            wrong.push(format!(
                "== {}: recorded and produced differ; produced:\n{produced}",
                path.display()
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
