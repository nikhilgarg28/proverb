//! Differential tests through the manifest CLI. The default test run needs
//! rustc. The model-types job also runs the ignored tests after building reference.

#[path = "organization_cases/exposure.rs"]
mod exposure;
#[path = "organization_cases/migration.rs"]
mod migration;
#[path = "organization_cases/paths.rs"]
mod paths;
#[path = "organization_cases/shared.rs"]
mod shared;
#[path = "organization_cases/specs.rs"]
mod specs;

use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

/// Run every case, several at a time, and then fail with the labels of those
/// that failed. Each failure has already printed its own message.
fn every<T: Sync>(cases: &[T], label: impl Fn(&T) -> &str + Sync, run: impl Fn(usize, &T) + Sync) {
    let failed = proverb_resolve::in_parallel(cases.len(), 0, |i| {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(i, &cases[i])))
            .is_err()
            .then(|| label(&cases[i]))
    });
    let failed: Vec<_> = failed.into_iter().flatten().collect();
    assert!(failed.is_empty(), "failed: {failed:#?}");
}

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let started = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!(
            "proverb-organization-{}-{started}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            let _ = fs::remove_dir_all(&self.0);
        } else {
            eprintln!("kept differential fixture inputs in {}", self.0.display());
        }
    }
}

fn write(root: &Path, file: &str, source: impl AsRef<[u8]>) {
    let path = root.join(file);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, source).unwrap();
}

fn package(root: &Path, name: &str, deps: &str, source: &str) {
    write(
        root,
        "Proverb.toml",
        format!("[package]\nname = {name:?}\n{deps}"),
    );
    write(root, "src/lib.prvb", source);
}

fn run(command: &mut Command) -> Output {
    command
        .output()
        .unwrap_or_else(|error| panic!("could not run {command:?}: {error}"))
}

fn proverb(root: &Path, target: &[&str]) -> Output {
    run(Command::new(env!("CARGO_BIN_EXE_proverb"))
        .current_dir(root)
        .args(["typecheck", "--json", "--threads", "1"])
        .args(target))
}

fn rustc(root: &Path, name: &str, deps: &[(&str, &Path)]) -> Output {
    rustc_warning(root, name, deps, &[])
}

/// rustc with every warning off, or, when lints are named, with its
/// warnings on and those lints warned about: `-A warnings` silences even
/// the lints named after it.
fn rustc_warning(root: &Path, name: &str, deps: &[(&str, &Path)], lints: &[&str]) -> Output {
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let mut command = Command::new(rustc);
    command.current_dir(root).args([
        "--edition=2024",
        "--crate-type=lib",
        "--emit=metadata",
        "--error-format=json",
        "--crate-name",
        name,
    ]);
    if lints.is_empty() {
        command.args(["-A", "warnings"]);
    }
    for lint in lints {
        command.args(["-W", lint]);
    }
    for (name, path) in deps {
        let mut arg = std::ffi::OsString::from(format!("{name}="));
        arg.push(path);
        command.arg("--extern").arg(arg);
    }
    run(command.arg("src/lib.rs"))
}

/// Assert the exact error family, excluding rustc's uncoded abort summary
/// and warnings.
/// A crash, parser failure or error from another compiler stage is a failure.
fn check(label: &str, compiler: &str, output: &Output, expected: Option<&str>) {
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let stream = if compiler == "rustc" {
        &stderr
    } else {
        &stdout
    };
    let codes: Vec<_> = stream
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter_map(|diag| {
            if compiler == "rustc" {
                if diag["level"] != "error" {
                    return None;
                }
                let message = diag["message"].as_str().unwrap_or_default();
                if message.starts_with("aborting due to ") {
                    return None;
                }
                let code = diag["code"]["code"].as_str().unwrap_or_else(|| {
                    // rustc 1.97 reports a missing `#[path]` file as
                    // "couldn't read"; earlier releases as "couldn't find file"
                    if message.starts_with("couldn't find file ")
                        || (message.starts_with("couldn't read ")
                            && message.contains("No such file"))
                    {
                        "missing explicit module file"
                    } else {
                        message
                    }
                });
                Some(code.to_owned())
            } else if diag["severity"] == "warning" {
                None
            } else {
                diag["code"].as_str().map(str::to_owned)
            }
        })
        .collect();
    assert!(
        output.status.code() == Some(if expected.is_some() { 1 } else { 0 })
            && codes == expected.into_iter().collect::<Vec<_>>(),
        "{label}: {compiler} expected {expected:?}, got {:?}, status {}\n{stdout}\n{stderr}",
        codes,
        output.status,
    );
}

fn reference(queries: &[&Value], scratch: &Scratch) -> Vec<Value> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let reference = root.join("lean/.lake/build/bin/reference");
    assert!(
        reference.is_file(),
        "build it with `cd lean && lake build reference`"
    );
    let input = scratch.0.join("queries.json");
    let output = scratch.0.join("answers.json");
    fs::write(&input, serde_json::to_vec(queries).unwrap()).unwrap();
    let child = run(Command::new(reference).args([Path::new("organization"), &input, &output]));
    assert!(
        child.status.success(),
        "{}",
        String::from_utf8_lossy(&child.stderr)
    );
    let answers: Vec<Value> = serde_json::from_slice(&fs::read(output).unwrap()).unwrap();
    assert_eq!(answers.len(), queries.len());
    answers
}
