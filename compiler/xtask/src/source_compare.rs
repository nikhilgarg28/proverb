//! Exercise both pipelines from the same source. Only test inputs go to Lean.
//! Compare name and type decisions before observing the two different Core
//! programs through the normal three erasures and six backend profiles.
use crate::{pipeline, reference, repo, runtime};
use proverb_core::chapter13 as c;
use proverb_resolve::{PackageSource, Resolved, parse_all, resolve_parsed};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::Command;

struct Case {
    source: String,
    want: String,
}

fn cases(root: &Path, manifest: &Value) -> Result<BTreeMap<String, Case>, String> {
    let mut out = BTreeMap::new();
    let mut paths: BTreeMap<String, String> =
        serde_json::from_value(manifest["litmus"].clone()).map_err(|e| e.to_string())?;
    // Before name lookup there is no library dependency. Include every
    // single-file rejection with one lexical or grammar error automatically.
    for ex in repo::examples(root) {
        if ex.outcome == Some(repo::Outcome::Reject)
            && ex.errors.len() == 1
            && ex.errors[0]
                .code
                .as_deref()
                .is_some_and(|c| c.starts_with("P00"))
            && !fs::read_to_string(root.join(&ex.path))
                .map_err(|e| e.to_string())?
                .lines()
                .any(|l| l.starts_with("// file: "))
        {
            paths.insert(
                ex.path.strip_prefix("litmus/").unwrap().to_owned(),
                "reject".into(),
            );
        }
    }
    for (path, result) in paths {
        let rel = format!("litmus/{path}");
        let source = fs::read_to_string(root.join(&rel)).map_err(|e| format!("{rel}: {e}"))?;
        let ex = repo::parse_example(&rel, &source);
        if source.lines().any(|line| line.starts_with("// file: ")) || ex.spec.is_empty() {
            return Err(format!("{rel}: expected a single module with a rule"));
        }
        match ex.outcome {
            Some(repo::Outcome::Accept) if result != "reject" && !ex.runs.is_empty() => {
                let returns: Vec<_> = result.split_whitespace().collect();
                if returns.len() != ex.runs.len() {
                    return Err(format!("{rel}: supply a result type per run"));
                }
                for (i, (run, result)) in ex.runs.iter().zip(returns).enumerate() {
                    let (call, value) = run
                        .rsplit_once("=>")
                        .ok_or_else(|| format!("{rel}: bad run line"))?;
                    out.insert(
                        format!("{rel} run {}", i + 1),
                        Case {
                            source: format!(
                                "{source}\nfn main() -> {result} {{ {} }}\n",
                                call.trim()
                            ),
                            want: format!("returns {}", value.trim()),
                        },
                    );
                }
            }
            Some(repo::Outcome::Reject) if result == "reject" && ex.errors.len() == 1 => {
                let want = ex.errors[0]
                    .code
                    .clone()
                    .ok_or_else(|| format!("{rel}: missing error code"))?;
                out.insert(rel, Case { source, want });
            }
            _ => {
                return Err(format!(
                    "{rel}: expected a decided run or a single rejection"
                ));
            }
        }
    }
    if out.is_empty() {
        return Err("missing source litmus cases".into());
    }
    // Below, at and above equality. Distinct returns expose inverted
    // branches. The expected result is independent of either elaborator.
    for (op, truth) in [
        ("<", [true, false, false]),
        ("<=", [true, true, false]),
        (">", [false, false, true]),
        (">=", [false, true, true]),
        ("==", [false, true, false]),
        ("!=", [true, false, true]),
    ] {
        for (x, yes) in [2, 3, 4].into_iter().zip(truth) {
            out.insert(format!("generated {x} {op} 3"), Case {
                source: format!("fn choose(x: u32) -> u32 {{ if x {op} 3 {{ 12 }} else {{ x }} }}\nfn main() -> u32 {{ choose({x}) }}\n"),
                want: format!("returns {}", if yes {12} else {x}),
            });
        }
    }
    for a in [false, true] {
        for b in [false, true] {
            out.insert(
                format!("generated {a} || {b}"),
                Case {
                    source: format!("fn main() -> bool {{ {a} || {b} }}\n"),
                    want: format!("returns {}", a || b),
                },
            );
        }
    }
    out.insert(
        "generated unclosed string".into(),
        Case {
            source: "fn main() { \"".into(),
            want: "P0002".into(),
        },
    );
    Ok(out)
}

fn reject(stage: &str, code: String, row: &Value, want: &str) -> Result<(), String> {
    if row["stage"] == stage && row["error"] == code && code == want {
        Ok(())
    } else {
        Err(format!(
            "compiler {stage} {code}, Lean {row}, expected {want}"
        ))
    }
}

// Match the Lean input. There are no implicit library files on either
// side. A program requiring std must be added with its library support.
fn resolve(sources: Vec<PackageSource>) -> Resolved {
    let trees = parse_all(&sources, 1);
    resolve_parsed(sources, trees, 1)
}

fn check_rejection(source: &str, row: &Value, want: &str) -> Result<(), String> {
    for (stage, diags) in [
        ("lex", proverb_syntax::lex::lex(source).diags),
        ("parse", proverb_syntax::parse(source).diags),
    ] {
        if let Some(d) = diags.iter().find(|d| !d.is_warning()) {
            return reject(stage, d.code.to_string(), row, want);
        }
    }
    let resolved = resolve(PackageSource::from_example(source));
    for file in &resolved.files {
        if let Some(d) = file.diags.iter().find(|d| !d.is_warning()) {
            return reject("resolve", d.code.to_string(), row, want);
        }
    }
    let checked = proverb_types::check_with_locals(&resolved, 1);
    for file in checked.files.iter() {
        if let Some(d) = file.diags.iter().find(|d| !d.is_warning()) {
            return reject("types", d.code.to_string(), row, want);
        }
    }
    Err(format!("compiler accepted, expected {want}"))
}

fn check(root: &Path) -> Result<bool, String> {
    let manifest: Value = serde_json::from_str(
        &fs::read_to_string(root.join("lean/source.json")).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    let cases = cases(root, &manifest)?;
    let dir = root
        .join("compiler/target/lean-compare")
        .join(format!("source-{}", std::process::id()));
    fs::create_dir_all(dir.parent().unwrap()).map_err(|e| e.to_string())?;
    fs::create_dir(&dir).map_err(|e| e.to_string())?;
    let result = compare_cases(root, &dir, cases, &manifest);
    fs::remove_dir_all(dir).map_err(|e| e.to_string())?;
    result
}

fn compare_cases(
    root: &Path,
    dir: &Path,
    cases: BTreeMap<String, Case>,
    manifest: &Value,
) -> Result<bool, String> {
    let requests: Vec<_> = cases
        .iter()
        .map(|(name, c)| json!({"name":name,"source":c.source}))
        .collect();
    let input = dir.join("requests.json");
    fs::write(&input, json!(requests).to_string()).map_err(|e| e.to_string())?;
    let output = Command::new(root.join("lean/.lake/build/bin/source-run"))
        .current_dir(root.join("lean"))
        .env("LEAN_ABORT_ON_PANIC", "1")
        .arg(input)
        .arg(crate::lean_erase::COMPARE_THRESHOLD.to_string())
        .output()
        .map_err(|e| format!("build with lake build source-run: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "source-run: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let mut rows = BTreeMap::new();
    for line in std::str::from_utf8(&output.stdout)
        .map_err(|e| e.to_string())?
        .lines()
    {
        let row: Value = serde_json::from_str(line).map_err(|e| e.to_string())?;
        let name = row["name"].as_str().ok_or("missing name")?.to_owned();
        if !cases.contains_key(&name) || rows.insert(name.clone(), row).is_some() {
            return Err(format!("unexpected or duplicate answer for {name}"));
        }
    }
    let st = &mut c::new_store();
    let prelude = fs::read_to_string(root.join("litmus-chapter13/prelude.json"))
        .map_err(|e| e.to_string())?;
    fs::write(dir.join("prelude.json"), &prelude).map_err(|e| e.to_string())?;
    let prelude =
        c::terms::with_store(st, || serde_json::from_str(&prelude)).map_err(|e| e.to_string())?;
    let mut observed = BTreeSet::new();
    let mut witnesses = BTreeMap::new();
    let mut accepted = String::new();
    let (mut names, mut types, mut runs, mut rejects) = (0, 0, 0, 0);
    for (name, case) in cases {
        let row = rows
            .remove(&name)
            .ok_or_else(|| format!("no Lean observation for {name}"))?;
        if case.want.starts_with('P') {
            check_rejection(&case.source, &row, &case.want).map_err(|e| format!("{name}: {e}"))?;
            witnesses.insert(name, json!({"stage":row["stage"], "error":case.want}));
            rejects += 1;
            continue;
        }
        if row["outcome"] != case.want {
            return Err(format!("{name}: Lean {row}, expected {}", case.want));
        }
        let steps: Vec<String> =
            serde_json::from_value(row["steps"].clone()).map_err(|e| e.to_string())?;
        witnesses.insert(name.clone(), json!({"steps":steps, "outcome":case.want}));
        observed.extend(steps);
        let r = resolve(PackageSource::from_example(&case.source));
        if r.errors() != 0 {
            return Err(format!("{name}: compiler rejected {}", r.render()));
        }
        let checked = proverb_types::check_with_locals(&r, 1);
        if checked.errors() != 0 {
            return Err(format!("{name}: compiler rejected {}", checked.render(&r)));
        }
        if let Some((_, d)) = proverb_types::typed_out::declaration_errors(&r, &checked)
            .into_iter()
            .next()
        {
            return Err(format!("{name}: typed trees: {}: {}", d.code, d.message));
        }
        let (n, t) =
            reference::source_facts(&r, &checked, &row).map_err(|e| format!("{name}: {e}"))?;
        names += n;
        types += t;
        let (p, _) = proverb_elab::from_source::chapter13_program(st, &r, &checked)
            .map_err(|e| format!("{name}: {}: {}", e.stage, e.why))?;
        let p = pipeline::check_and_erase(st, p, &prelude)
            .map_err(|(stage, why)| format!("{name}: {stage}: {why}"))?;
        let entry = pipeline::entry_of(&p)?;
        let fixture = pipeline::fixture(name, p, &entry);
        let file = dir.join(format!("{runs}.accept.json"));
        let text = c::terms::with_store(st, || serde_json::to_string(&fixture))
            .map_err(|e| e.to_string())?;
        fs::write(&file, text)
            .and_then(|_| fs::write(file.with_extension("expect"), case.want))
            .map_err(|e| e.to_string())?;
        accepted.push_str(&row.to_string());
        accepted.push('\n');
        runs += 1;
    }
    let expected: BTreeSet<_> = manifest["steps"]
        .as_object()
        .ok_or("missing steps")?
        .keys()
        .cloned()
        .collect();
    if observed != expected {
        return Err(format!(
            "unmapped or unexercised Lean steps: {:?}",
            observed.symmetric_difference(&expected).collect::<Vec<_>>()
        ));
    }
    println!(
        "from source: {runs} runs, {rejects} rejections by stage and code, {names} names, {types} type facts, {} translation steps witnessed",
        observed.len()
    );
    let ok = runtime::compare_runs(dir, accepted.as_bytes())?;
    if ok {
        let report = json!({"cases":witnesses, "runs":runs, "rejects":rejects, "names":names, "types":types});
        fs::write(
            dir.parent().unwrap().join("source-coverage.json"),
            report.to_string(),
        )
        .map_err(|e| e.to_string())?;
    }
    Ok(ok)
}

pub fn compare(root: &Path) -> bool {
    check(root).unwrap_or_else(|e| {
        eprintln!("error: {e}");
        false
    })
}
