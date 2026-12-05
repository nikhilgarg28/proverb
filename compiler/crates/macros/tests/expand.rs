//! Macro uses, expanded and then checked by every stage after: against
//! packages written for it in `tests/ui`.

use proverb_comptime::resolve;
use proverb_elab::{check_core, elaborate};
use proverb_resolve::PackageSource;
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
    let (out, codes, _) = run_saying(sources);
    (out, codes)
}

/// What a diagnostic says, without the source it shows.
fn says(d: &proverb_syntax::Diagnostic) -> String {
    let mut s = format!("{}\n{}\n", d.message, d.primary.text);
    for l in &d.secondary {
        s.push_str(&l.text);
        s.push('\n');
    }
    for n in &d.notes {
        s.push_str(n);
        s.push('\n');
    }
    s
}

/// `run`, and what every diagnostic says.
fn run_saying(sources: Vec<PackageSource>) -> (String, Vec<proverb_syntax::Code>, String) {
    let mut said = String::new();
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
    for f in &resolved.files {
        for d in &f.diags {
            said.push_str(&says(d));
        }
    }
    let rendered = resolved.render();
    // a message as it is shown, which may say more than it was made with
    for l in rendered.lines().filter(|l| l.starts_with("error[")) {
        said.push_str(l);
        said.push('\n');
    }
    out.push_str(&rendered);
    if resolved.errors() > 0 {
        return (out, codes, said);
    }
    let checked = check_with_locals(&resolved, 1);
    let rendered = checked.render(&resolved);
    // the notes a rendering adds, such as what a macro's requirement says
    // where generated code is shown, are said too; its source lines are not
    for l in rendered.lines() {
        // a message as it is shown, which may say more than it was made with
        if l.starts_with("error[") {
            said.push_str(l);
            said.push('\n');
        }
        if let Some(note) = l.trim_start().strip_prefix("= ") {
            said.push_str(note);
            said.push('\n');
        }
    }
    out.push_str(&rendered);
    codes.extend(
        checked
            .files
            .iter()
            .flat_map(|f| f.diags.iter().map(|d| d.code)),
    );
    for f in &checked.files {
        for d in &f.diags {
            said.push_str(&says(d));
        }
    }
    if checked.errors() > 0 {
        return (out, codes, said);
    }
    let elaborated = elaborate(&resolved, &checked, 0);
    out.push_str(&elaborated.render(&resolved));
    codes.extend(elaborated.diags.iter().map(|(_, d)| d.code));
    for (_, d) in &elaborated.diags {
        said.push_str(&says(d));
    }
    if !elaborated.diags.is_empty() {
        return (out, codes, said);
    }
    match check_core(&resolved, &elaborated) {
        Some((file, d)) => {
            let f = resolved.world.file(file);
            out.push_str(&proverb_syntax::render_text(&f.source(), &d));
            out.push('\n');
            said.push_str(&says(&d));
            codes.push(d.code);
        }
        None => out.push_str("the core checker accepts the program\n"),
    }
    (out, codes, said)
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

/// What the diagnostics say, as the package cases word reasons: without code quotes,
/// and "nothing named x is in scope" as "x is not in scope".
fn said(out: &str) -> String {
    let mut text = out.replace('`', "");
    while let Some(i) = text.find("nothing named ") {
        let rest = &text[i + "nothing named ".len()..];
        let Some(j) = rest.find(" is in scope") else {
            break;
        };
        let name = rest[..j].to_string();
        let end = i + "nothing named ".len() + j + " is in scope".len();
        text.replace_range(i..end, &format!("{name} is not in scope"));
    }
    // the cases say a type "does not implement" a trait it lacks
    text.replace(" does not satisfy ", " does not implement ")
}

/// The RFC's package cases, `litmus-packages/macros`, run through every
/// stage. Each case's state is recorded in `tests/litmus.txt`: `passes` (an
/// accepted case is accepted; a rejected one is rejected with its reason
/// in the messages, code quotes aside), `not yet` (a stage reports that it does not handle
/// something yet: P0400, or P0300 from elaboration), `fails`, or
/// `unparsed` (marked as syntax awaiting implementation). The test fails
/// when a state changes; run with `BLESS=1` to record a change.
#[test]
fn package_cases_as_recorded() {
    let dir = here().join("../../../litmus-packages/macros");
    let mut table = String::new();
    let mut counts = std::collections::BTreeMap::<&str, usize>::new();
    for path in sorted(&dir) {
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let Some(case) = name.strip_suffix(".json") else {
            continue;
        };
        let json: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        let entry = json["entry"].as_str().unwrap();
        let state = if json.get("unparsed").is_some() {
            "unparsed"
        } else {
            let files: Vec<(String, String)> = json["files"]
                .as_object()
                .unwrap()
                .iter()
                .filter_map(|(p, t)| {
                    let p = p.strip_prefix(&format!("{entry}/"))?;
                    p.ends_with(".prvb")
                        .then(|| (p.to_string(), t.as_str().unwrap().to_string()))
                })
                .collect();
            let (_, codes, out) = run_saying(vec![PackageSource {
                name: entry.into(),
                standard: false,
                shown_under: entry.into(),
                files,
            }]);
            let not_yet = codes
                .iter()
                .any(|c| *c == proverb_macros::codes::NOT_YET || c.0 == 300);
            let pass = if case.ends_with(".accept") {
                codes.is_empty()
            } else {
                // the cases' reasons are written without code quotes
                let want = json["error"]["contains"]
                    .as_str()
                    .unwrap_or("")
                    .replace('`', "");
                !codes.is_empty() && said(&out).contains(&want)
            };
            if pass {
                "passes"
            } else if not_yet {
                "not yet"
            } else {
                "fails"
            }
        };
        *counts.entry(state).or_default() += 1;
        table.push_str(&format!("{state:9} {case}\n"));
    }
    let summary: Vec<String> = counts.iter().map(|(s, n)| format!("{n} {s}")).collect();
    table.insert_str(0, &format!("# {}\n", summary.join(", ")));
    let mut wrong = Vec::new();
    recorded(&here().join("tests/litmus.txt"), &table, &mut wrong);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
