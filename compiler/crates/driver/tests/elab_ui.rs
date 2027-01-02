//! Each directory of `tests/elab-ui` holds one package (`app` or
//! `example`), checked with its manifest if it has one and as a
//! single-file package otherwise. What it reports and the exit status are
//! recorded in `result.txt`. Run with `BLESS=1` to record what is produced
//! now.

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
/// The cases of asm code are x86-64's, whatever machine runs the test.
fn target_of(case: &Path) -> &'static [&'static str] {
    let name = case.file_name().unwrap().to_str().unwrap();
    if name.starts_with("asm-") || name == "integer-read-back" {
        &["--target", "x86_64-unknown-linux-gnu"]
    } else {
        &[]
    }
}

fn check(case: &Path) -> String {
    let package = sorted(case)
        .into_iter()
        .find(|p| p.is_dir())
        .unwrap_or_else(|| panic!("{}: no package directory", case.display()));
    let work = workspace::Workspace::new();
    let manifest = package.join("Proverb.toml").exists();
    let (output, directory) = if manifest {
        // A package writes its build output beside its manifest.
        copy(&package, &work.0);
        let mut args = vec!["check", "--threads", "1"];
        args.extend_from_slice(target_of(case));
        (work.run(&args), &*work.0)
    } else {
        let output = Command::new(env!("CARGO_BIN_EXE_proverb"))
            .current_dir(case)
            .env("PROVERB_CACHE_DIR", &work.0)
            .args(["check", "--threads", "1"])
            .args(target_of(case))
            .arg(package.strip_prefix(case).unwrap().join("main.prvb"))
            .output()
            .unwrap();
        (output, case)
    };
    format!(
        "exit: {}\n{}{}",
        output
            .status
            .code()
            .map_or("signal".into(), |c| c.to_string()),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
    .replace(&format!("{}/", directory.display()), "")
}

fn copy(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for path in sorted(from) {
        let to = to.join(path.file_name().unwrap());
        if path.is_dir() {
            copy(&path, &to);
        } else {
            fs::copy(&path, &to).unwrap();
        }
    }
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

#[test]
fn a_stale_proof_at_an_asm_label_reports_p0292() {
    let fixture: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../litmus-packages/asm-code/label-with-a-stale-kept-fact.reject.json"
    ))
    .unwrap();
    let work = workspace::Workspace::new();
    work.write(
        "main.prvb",
        fixture["files"]["app/src/lib.prvb"].as_str().unwrap(),
    );
    let output = work.run(&["check", "--target", "x86_64-unknown-linux-gnu", "main.prvb"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let expected = fixture["error"]["contains"].as_str().unwrap();
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.contains(&format!("error[P0292]: {expected}")),
        "{stderr}"
    );
}

/// An editor applies a suggested change by its byte offsets. Expansion
/// moves and copies code near closures, and the offsets are in the file as
/// it is written.
#[test]
fn suggested_changes_near_closures_apply_to_the_file() {
    let source = "\
fn twice(f: |&u32| -> u32, n: u32) -> u32 {
    let spare = n;
    f(n).wrapping_add(f(&n))
}
fn main() -> i32 {
    let k = 4u32; let limit = 9u32;
    let a = twice([&k] |x| { let kept = x; k }, &limit); let b = k;
    let _c = twice([limit] |x| { let more = 1u32; x }, limit); let d = 'é'; let e = k;
    0i32
}
";
    let work = workspace::Workspace::new();
    fs::create_dir(work.0.join("src")).unwrap();
    work.write("Proverb.toml", "[package]\nname = \"changes\"\n");
    work.write("src/main.prvb", source);
    let output = work.run(&["check", "--json"]);
    let mut edits = Vec::new();
    for line in String::from_utf8(output.stdout).unwrap().lines() {
        let diagnostic: serde_json::Value = serde_json::from_str(line).unwrap();
        for help in diagnostic["help"].as_array().unwrap() {
            for edit in help["edits"].as_array().unwrap() {
                let at = |key: &str| edit[key].as_u64().unwrap() as usize;
                let replacement = edit["replacement"].as_str().unwrap().to_owned();
                edits.push((at("start")..at("end"), replacement));
            }
        }
    }
    edits.sort_by_key(|(range, _)| std::cmp::Reverse(range.start));
    let mut fixed = source.to_owned();
    for (range, replacement) in edits {
        fixed.replace_range(range, &replacement);
    }
    assert_eq!(
        fixed,
        "\
fn twice(f: |&u32| -> u32, n: u32) -> u32 {
    let _spare = n;
    f(&n).wrapping_add(f(&n))
}
fn main() -> i32 {
    let k = 4u32; let limit = 9u32;
    let _a = twice([&k] |x| { let _kept = x; k }, limit); let _b = k;
    let _c = twice([limit] |x| { let _more = 1u32; x }, limit); let _d = 'é'; let _e = k;
    0i32
}
"
    );
}
