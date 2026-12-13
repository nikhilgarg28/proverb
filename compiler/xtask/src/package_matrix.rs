//! Compare the two checkers on complete manifest fixtures. Keep this
//! distinct from syntax coverage and from executing a fixture's scenario.
use crate::repo;
use proverb_testkit::package_fixture::materialize;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn matches_error(d: &Value, expected: &Value, root: &Path) -> bool {
    let Some(path) = d["file"].as_str() else {
        return false;
    };
    d["severity"] != "warning"
        && expected["path"]
            .as_str()
            .is_some_and(|p| root.join(p) == Path::new(path))
        && expected["contains"]
            .as_str()
            .is_some_and(|s| d["message"].as_str().is_some_and(|m| m.contains(s)))
}

#[derive(Clone, Copy, PartialEq)]
enum Input {
    Manifest,
    Executable,
    Loose,
    Tests,
}

fn check(
    compiler: &Path,
    root: &Path,
    case: &Value,
    input: Input,
    chapter13: bool,
) -> Result<Value> {
    let entry = case["entry"].as_str().ok_or("missing entry")?;
    let dir = materialize(root, entry, &serde_json::from_value(case["files"].clone())?)?;
    let mut cmd = Command::new(compiler);
    cmd.current_dir(&dir)
        .env("PROVERB_CACHE_DIR", root.join(".cache"));
    if input != Input::Tests {
        cmd.args(["check", "--json", "--threads", "1"]);
    }
    match input {
        Input::Tests => cmd.args(["test", "--no-run", "--offline", "--json", "-j", "1"]),
        Input::Loose => cmd.arg("--loose").arg(&dir),
        Input::Manifest => cmd.arg("--offline"),
        Input::Executable => cmd.args(["--offline", "--executable"]),
    };
    if chapter13 {
        cmd.arg("--chapter13");
    }
    let out = cmd.output()?;
    match out.status.code() {
        Some(0) => Ok(json!({"accepted": true})),
        Some(1) => {
            let mut codes = vec![];
            let mut matched = false;
            for line in std::str::from_utf8(&out.stdout)?.lines() {
                let d: Value = serde_json::from_str(line)?;
                if input == Input::Tests && d.get("event").is_some() {
                    continue;
                }
                if d["severity"] != "warning" {
                    codes.push(d["code"].as_str().ok_or("missing error code")?.to_owned());
                    matched |= matches_error(&d, &case["error"], root);
                }
            }
            if codes.is_empty() {
                return Err(format!(
                    "no error diagnostic: {}",
                    String::from_utf8_lossy(&out.stderr)
                )
                .into());
            }
            Ok(json!({"accepted": false, "codes": codes, "matched_error": matched}))
        }
        _ => Err(format!(
            "compiler exited with {}: {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        )
        .into()),
    }
}

pub fn run(root: &Path, compiler: &str, args: &[String]) -> Result<bool> {
    let loose = args.first().is_some_and(|a| a == "--loose");
    let tests = args.first().is_some_and(|a| a == "--test");
    let topic = match &args[usize::from(loose || tests)..] {
        [] => None,
        [prefix] if !prefix.starts_with('-') => Some(prefix.as_str()),
        _ => return Err("expected [--loose|--test] [prefix]".into()),
    };
    let compiler = fs::canonicalize(compiler)?;
    let fixtures = root.join("litmus-packages");
    let mut counts = BTreeMap::new();
    let mut checked = 0;
    let mut mismatches = 0;
    for path in repo::files(&fixtures, "json") {
        let name = path
            .strip_prefix(&fixtures)?
            .to_string_lossy()
            .replace('\\', "/");
        if topic.is_some_and(|t| !name.starts_with(t)) {
            continue;
        }
        let accept = name.ends_with(".accept.json");
        if !accept && !name.ends_with(".reject.json") {
            continue;
        }
        let case: Value = serde_json::from_slice(&fs::read(&path)?)?;
        if tests
            && !case["spec"].as_array().is_some_and(|spec| {
                spec.iter()
                    .any(|r| r.as_str().is_some_and(|id| id.starts_with("test.")))
            })
        {
            *counts.entry("no test rule").or_insert(0) += 1;
            continue;
        }
        let files = case["files"].as_object().ok_or("missing virtual files")?;
        let entry = case["entry"].as_str().ok_or("missing entry")?;
        if !files.contains_key(&format!("{entry}/Proverb.toml")) {
            *counts.entry("no entry manifest").or_insert(0) += 1;
            continue;
        }
        if files.iter().any(|(n, v)| {
            n.ends_with(".toml")
                && v.as_str()
                    .is_some_and(|s| s.contains("https://") || s.contains("http://"))
        }) {
            *counts.entry("external URL").or_insert(0) += 1;
            continue;
        }
        // These older fixtures put a single source beside the manifest.
        // Probe its language rules separately, without claiming the package
        // has a discoverable target or changing either file.
        let input = if loose {
            if files.len() != 2 || !files.contains_key(&format!("{entry}/main.prvb")) {
                *counts.entry("not a standalone main.prvb").or_insert(0) += 1;
                continue;
            }
            Input::Loose
        } else if tests {
            Input::Tests
        } else if name.starts_with("fn-entry/main-") {
            Input::Executable
        } else {
            Input::Manifest
        };
        // Start both commands with the original files, even if one of them
        // creates a lockfile, generated sources or a build directory.
        let tmp =
            std::env::temp_dir().join(format!("proverb-matrix-{}-{checked}", std::process::id()));
        fs::create_dir(&tmp)?;
        let tmp = Scratch(tmp.canonicalize()?);
        let observe = |mode, subdir| {
            check(&compiler, &tmp.0.join(subdir), &case, input, mode)
                .map_err(|e| format!("{name} ({subdir}): {e}"))
        };
        let current = observe(true, "chapter13")?;
        let legacy = observe(false, "legacy")?;
        checked += 1;
        if current["accepted"] != accept || !accept && current["matched_error"] != true {
            mismatches += 1;
        }
        println!(
            "{}",
            json!({"case": name, "expect_accept": accept, "executable": input == Input::Executable, "loose": loose, "test_build": tests,
            "chapter13": current, "legacy": legacy})
        );
    }
    if checked == 0 {
        return Err("no matching manifest fixtures".into());
    }
    eprintln!(
        "{checked} checked, {mismatches} Chapter 13 verdict or diagnostic mismatches, skipped {counts:?}"
    );
    Ok(mismatches == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_warning_or_a_different_package_cannot_satisfy_a_rejection() {
        let root = Path::new("case");
        let expected = json!({"path":"app/src/lib.prvb", "contains":"cannot prove"});
        let mut d = json!({"file":"case/app/src/lib.prvb","message":"cannot prove false","severity":"error"});
        assert!(matches_error(&d, &expected, root));
        d["severity"] = json!("warning");
        assert!(!matches_error(&d, &expected, root));
        d["severity"] = json!("error");
        d["file"] = json!("case/dep/app/src/lib.prvb");
        assert!(!matches_error(&d, &expected, root));
    }
}
