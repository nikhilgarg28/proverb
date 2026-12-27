//! Measure the first missing observation on each decided surface file.
//! This survey never updates the set that must pass in the source gate.
//! Only the module layout, source and reserved-name inventory are shared.
use crate::{reference, repo};
use proverb_resolve::{PackageSource, StdPrefix, parse_all, resolve_beside};
use proverb_types::{TypesPrefix, check_beside_prefix};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;
use std::{fs, path::Path};

fn libraries() -> Value {
    let packages = proverb_resolve::with_std(Vec::new());
    let packages = packages
        .iter()
        .map(|p| {
            let files = p
                .files
                .iter()
                .enumerate()
                .map(|(i, (physical, text))| {
                    let (path, block) = reference::module_path(p, i, physical);
                    json!({"path":path,"text":text,"block":block})
                })
                .collect::<Vec<_>>();
            json!({"name":p.name,"files":files})
        })
        .collect::<Vec<_>>();
    let planned = proverb_resolve::names::PLANNED
        .iter()
        .map(|(name, module, _)| (name, module))
        .collect::<Vec<_>>();
    json!({"packages":packages,"planned":planned})
}

pub(crate) struct Front {
    std: StdPrefix,
    types: TypesPrefix,
}

impl Front {
    pub(crate) fn new() -> Self {
        let std = StdPrefix::new(proverb_target::Target::host(), 1);
        let types = TypesPrefix::new(&std, 1);
        Self { std, types }
    }

    pub(crate) fn check(&self, text: &str) -> Value {
        let Self { std, types } = self;

        let sources = PackageSource::from_example(text);
        let parsed = parse_all(&sources, 1);
        let source = proverb_syntax::Source::new("main.prvb", text);
        let diagnostics = |stage: &str, diags: &[proverb_syntax::Diagnostic]| {
            let errors: Vec<_> = diags
                .iter()
                .filter(|d| !d.is_warning())
                .map(|d| (d.code.to_string(), source.line_col(d.primary.span.start).0))
                .collect();
            (!errors.is_empty()).then(|| json!({"stage":stage,"errors":errors}))
        };
        if let Some(answer) = diagnostics("lex", &proverb_syntax::lex::lex(text).diags)
            .or_else(|| diagnostics("parse", &parsed[0].diags))
        {
            return answer;
        }
        let r = resolve_beside(std, sources, parsed, 1);
        let fi = std.resolved().files.len();
        if let Some(answer) = diagnostics("resolve", &r.files[fi].diags) {
            return answer;
        }
        let checked = check_beside_prefix(types, &r, 1, true, std.target());
        diagnostics("types", &checked.files[fi].diags).unwrap_or_else(|| json!({"stage":"checked"}))
    }
}
pub(crate) type Errors = Vec<(String, usize)>;

pub(crate) fn expected(ex: &repo::Example) -> Result<Errors, String> {
    let mut errors = ex
        .errors
        .iter()
        .map(|note| {
            let code = note
                .code
                .clone()
                .ok_or_else(|| format!("{}: missing diagnostic code", ex.path))?;
            Ok((code, note.line))
        })
        .collect::<Result<Vec<_>, String>>()?;
    errors.sort();
    Ok(errors)
}

fn diagnostics(row: &Value) -> Option<Errors> {
    let mut errors: Errors = serde_json::from_value(row.get("errors")?.clone()).ok()?;
    errors.sort();
    Some(errors)
}

pub(crate) fn verify(want: &Errors, rust: &Value, lean: &Value) -> Result<(), String> {
    if !want.is_empty()
        && lean.get("gap").is_none()
        && matches!(
            rust["stage"].as_str(),
            Some("lex" | "parse" | "resolve" | "types")
        )
        && rust["stage"] == lean["stage"]
        && diagnostics(rust).as_ref() == Some(want)
        && diagnostics(lean).as_ref() == Some(want)
    {
        Ok(())
    } else {
        Err(format!("expected {want:?}, compiler {rust}, Lean {lean}"))
    }
}

/// Each worker parses and resolves the library sources once. Bound the
/// number of copies of the library on large machines.
pub(crate) fn observe(
    root: &Path,
    dir: &Path,
    inputs: &[(&str, &str)],
    library: bool,
) -> Result<BTreeMap<String, Value>, String> {
    if inputs.is_empty() {
        return Err("empty source comparison".into());
    }
    let lib = dir.join("libraries.json");
    let workers = if library {
        fs::write(&lib, libraries().to_string()).map_err(|e| e.to_string())?;
        std::thread::available_parallelism()
            .map_or(1, usize::from)
            .min(4)
            .min(inputs.len().div_ceil(40))
    } else {
        1
    };
    let batches = proverb_resolve::in_parallel(workers, workers, |i| {
        let requests: Vec<_> = inputs
            .iter()
            .skip(i)
            .step_by(workers)
            .map(|(name, source)| json!({"name":name,"source":source}))
            .collect();
        let path = dir.join(format!("requests-{i}.json"));
        fs::write(&path, json!(requests).to_string()).map_err(|e| e.to_string())?;
        let mut cmd = Command::new(root.join("lean/.lake/build/bin/source-run"));
        cmd.current_dir(root.join("lean"))
            .env("LEAN_ABORT_ON_PANIC", "1")
            .arg(path)
            .arg(crate::lean_erase::COMPARE_THRESHOLD.to_string());
        if library {
            cmd.arg(&lib);
        }
        let output = cmd
            .output()
            .map_err(|e| format!("build with lake build source-run: {e}"))?;
        if !output.status.success() {
            return Err(format!(
                "source-run failed ({}): {}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        String::from_utf8(output.stdout).map_err(|e| e.to_string())
    });
    let mut rows = BTreeMap::new();
    let mut pending: BTreeSet<_> = inputs.iter().map(|(name, _)| *name).collect();
    for batch in batches {
        for line in batch?.lines() {
            let row: Value = serde_json::from_str(line).map_err(|e| e.to_string())?;
            let name = row["name"].as_str().ok_or("missing source name")?;
            if !pending.remove(name) {
                return Err(format!("unexpected or duplicate source result for {name}"));
            }
            rows.insert(name.into(), row);
        }
    }
    if let Some(name) = pending.first() {
        return Err(format!("missing source result for {name}"));
    }
    Ok(rows)
}

/// One bucket per file. Attribute an earlier compiler error first, then
/// incomplete checks. A P03xx marker alone cannot tell how far we got.
fn boundary(want: &Errors, rust: &Value, lean: &Value) -> &'static str {
    if verify(want, rust, lean).is_ok() {
        return "agreed rejection";
    }
    if rust["stage"] != "checked" && diagnostics(rust).as_ref() != Some(want) {
        return if rust["stage"] == "resolve" {
            "compiler resolution differs from fixture"
        } else {
            "compiler diagnostics differ from fixture"
        };
    }
    if let Some(gap) = lean["gap"].as_str() {
        if gap != "partial typing" {
            return "Lean input or resolution gap";
        }
        let reasons = lean["reasons"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .collect::<Vec<_>>();
        if reasons
            .iter()
            .any(|r| r.starts_with("logical type-index identity"))
        {
            return "logical type-index identity";
        }
        if reasons
            .iter()
            .any(|r| r.starts_with("generic call requirements"))
        {
            return "generic call requirements";
        }
        return "other skipped type checks";
    }
    if rust["stage"] != "checked" || lean["stage"] != "checked" {
        return "front ends differ or unexpected Lean diagnostic";
    }
    match want.first().map(|(code, _)| code.as_str()) {
        None => "needs translation or run harness",
        Some("P0312") => "proof obligation (P0312)",
        Some(code) if code.starts_with("P03") => "other P03 diagnostic",
        Some(code) if code.starts_with("P02") => "P02 diagnostic absent from front ends",
        _ => "other diagnostic absent from front ends",
    }
}

fn survey(root: &Path, dir: &Path, only: Option<&str>) -> Result<(), String> {
    let manifest: Value = serde_json::from_str(
        &fs::read_to_string(root.join("lean/source.json")).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    let mut files = Vec::new();
    for ex in repo::examples(root) {
        if only.is_some_and(|f| !ex.path.contains(f)) {
            continue;
        }
        let side = match ex.outcome {
            Some(repo::Outcome::Accept) if !ex.runs.is_empty() => "accept",
            Some(repo::Outcome::Reject) => "reject",
            _ => continue,
        };
        let text = fs::read_to_string(root.join(&ex.path)).map_err(|e| e.to_string())?;
        let multi = text.lines().any(|l| l.starts_with("// file: "));
        files.push((ex, side, text, multi));
    }
    if files.is_empty() {
        return Err("no matching files".into());
    }
    let inputs = files
        .iter()
        .filter(|f| !f.3)
        .map(|(ex, _, text, _)| (ex.path.as_str(), text.as_str()))
        .collect::<Vec<_>>();
    let mut lean = if inputs.is_empty() {
        BTreeMap::new()
    } else {
        observe(root, dir, &inputs, true)?
    };
    let front = Front::new();
    let mut counts = BTreeMap::new();
    let mut results = BTreeMap::new();
    for (ex, side, text, multi) in files {
        let want = expected(&ex)?;
        let path = ex
            .path
            .strip_prefix("litmus/")
            .ok_or("invalid fixture path")?;
        let mut detail = json!({"rules":ex.spec, "expected_errors":want, "runs":ex.runs});
        let reason = if multi {
            "multiple source files"
        } else {
            let row = lean
                .remove(&ex.path)
                .ok_or_else(|| format!("missing {}", ex.path))?;
            let rust = front.check(&text);
            let reason = boundary(&want, &rust, &row);
            detail["compiler"] = rust;
            detail["lean"] = row;
            if reason == "needs translation or run harness"
                && manifest["litmus"].get(path).is_some()
            {
                "selected for separate execution gate"
            } else {
                reason
            }
        };
        detail["boundary"] = json!(reason);
        *counts.entry((side, reason)).or_insert(0usize) += 1;
        results.insert(ex.path, detail);
    }
    for ((side, why), count) in counts {
        println!("{side} {count:4}  {why}");
    }
    let report = dir.parent().unwrap().join(if only.is_some() {
        "source-census-selection.json"
    } else {
        "source-census.json"
    });
    fs::write(
        &report,
        serde_json::to_vec_pretty(&results).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    println!(
        "{} files surveyed in {}. Run lean-compare source to check selected executions.",
        results.len(),
        report.display()
    );
    Ok(())
}

pub fn run(root: &Path, only: Option<&str>) -> bool {
    let dir = root
        .join("compiler/target/lean-compare")
        .join(format!("survey-{}", std::process::id()));
    if let Err(e) = fs::create_dir_all(dir.parent().unwrap()).and_then(|_| fs::create_dir(&dir)) {
        eprintln!("error creating {}: {e}", dir.display());
        return false;
    }
    let result = survey(root, &dir, only);
    let _ = fs::remove_dir_all(dir);
    match result {
        Ok(()) => true,
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn agreement_requires_the_stage_and_all_diagnostic_locations() {
        let want = vec![("P0200".into(), 4), ("P0200".into(), 7)];
        let compiler = json!({"stage":"types","errors":want});
        let same = json!({"stage":"types","errors":[["P0200",7],["P0200",4]]});
        assert!(verify(&want, &compiler, &same).is_ok());
        for other in [
            json!({"stage":"resolve","errors":want}),
            json!({"stage":"types","errors":[["P0200",7],["P0200",7]]}),
            json!({"stage":"types","errors":[["P0200",4]]}),
            json!({"stage":"types","errors":want,"gap":"partial typing"}),
            json!({"stage":"checked"}),
        ] {
            assert!(verify(&want, &compiler, &other).is_err());
        }
        assert!(verify(&want, &compiler, &compiler).is_ok());
        assert!(
            verify(
                &want,
                &same,
                &json!({"stage":"types","errors":[["P0200",4],["P0200",7],["P0201",8]]})
            )
            .is_err()
        );
    }

    #[test]
    fn a_later_proof_obligation_does_not_hide_an_earlier_blocker() {
        let want = vec![("P0312".into(), 8)];
        let checked = json!({"stage":"checked"});
        assert_eq!(
            boundary(&want, &checked, &checked),
            "proof obligation (P0312)"
        );
        assert_eq!(
            boundary(
                &want,
                &checked,
                &json!({"gap":"partial typing","reasons":["generic call requirements ..."]})
            ),
            "generic call requirements"
        );
        assert_eq!(
            boundary(
                &want,
                &json!({"stage":"resolve","errors":[["P0103",4]]}),
                &checked
            ),
            "compiler resolution differs from fixture"
        );
    }
}
