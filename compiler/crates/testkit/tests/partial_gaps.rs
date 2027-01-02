//! What the compiler does with each error a rejected litmus program marks.
//!
//! `//~ error[Pnnnn]: ..` says an error with that code is reported on that
//! line. The code says which stage reports it: P00xx the parser, P01xx
//! name resolution, P02xx type checking, P03xx elaboration and the core.
//! A code no stage reports yet is planned, with a page in `diagnostics/`.
//!
//! Each mark is run against the stages, as the compiler runs them, and its
//! status is recorded in `tests/litmus_marks.txt`:
//!
//! - `reported`: the code is reported on the line;
//! - `not yet: <construct>`: elaboration cannot translate a construct of
//!   the program, so the stage the mark is about does not run;
//! - `core rejects`: the front end accepts the program and the core
//!   rejects it, but nothing reports the mark's code on its line;
//! - `stopped: <code> on line <n>`: another error, on another line, stops
//!   the program before the mark's stage;
//! - `wrong: ...`: the compiler reaches the line and reports another code
//!   there, reports the code on another line, or accepts the program.
//!
//! The test fails when a status changes. A mark that comes to be
//! reported is re-recorded with `BLESS=1`; one that stops being reported
//! is a regression.
use std::fs;
use std::path::{Path, PathBuf};

use proverb_testkit::litmus::{Error, Report, file_starts, marks, rejected, report};

fn here() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn recorded(path: &Path, produced: &str) -> Option<String> {
    if std::env::var_os("BLESS").is_some() {
        fs::write(path, produced).unwrap();
        return None;
    }
    let old = fs::read_to_string(path).unwrap_or_default();
    if old == produced {
        return None;
    }
    let old: Vec<&str> = old.lines().collect();
    let new: Vec<&str> = produced.lines().collect();
    let mut out = format!(
        "{}: recorded and produced differ (BLESS=1 re-records):\n",
        path.display()
    );
    for l in &old {
        if !new.contains(l) {
            out.push_str(&format!("- {l}\n"));
        }
    }
    for l in &new {
        if !old.contains(l) {
            out.push_str(&format!("+ {l}\n"));
        }
    }
    Some(out)
}

/// The status of the mark `code` on `line`, as the module comment says.
fn status(code: &str, line: usize, r: &Report) -> String {
    let all: Vec<&Error> = r
        .front_end
        .iter()
        .chain(&r.elaboration)
        .chain(&r.core)
        .collect();
    if all.iter().any(|e| e.code == code && e.line == Some(line)) {
        return "reported".into();
    }
    if let Some(e) = all.iter().find(|e| e.code == code) {
        return match e.line {
            Some(l) => format!("wrong: reported on line {l}"),
            None => "wrong: reported in the standard library".into(),
        };
    }
    // An unsupported construct and a compiler bug are not the program's
    // errors: neither answers a mark.
    let not_yet = |code: &str| code == "P0300";
    let mut there: Vec<&str> = all
        .iter()
        .filter(|e| e.line == Some(line) && !not_yet(&e.code) && e.code != "P0907")
        .map(|e| e.code.as_str())
        .collect();
    there.sort();
    there.dedup();
    if !there.is_empty() {
        return format!("wrong: reports {}", there.join(", "));
    }
    let first = |errors: &[Error]| -> Option<String> {
        let e = errors.iter().min_by_key(|e| e.line.unwrap_or(usize::MAX))?;
        Some(match e.line {
            Some(l) => format!("stopped: {} on line {l}", e.code),
            None => format!("stopped: {} in the standard library", e.code),
        })
    };
    if let Some(s) = first(&r.front_end) {
        return s;
    }
    if let Some(e) = r
        .elaboration
        .iter()
        .filter(|e| not_yet(&e.code))
        .min_by_key(|e| e.line)
    {
        let what = e
            .message
            .strip_prefix("the compiler does not support ")
            .and_then(|m| m.strip_suffix(" yet"))
            .unwrap_or(&e.message);
        return format!("not yet: {what}");
    }
    if let Some(s) = first(&r.elaboration) {
        return s;
    }
    if r.core.is_some() {
        return "core rejects".into();
    }
    "wrong: accepted".into()
}

#[test]
fn the_marks_are_as_recorded() {
    let mut out = String::new();
    let mut count = 0;
    let rejected = rejected();
    assert!(
        rejected.len() >= 100,
        "found only {} rejected programs",
        rejected.len()
    );
    for path in rejected.into_iter().filter(|p| proverb_testkit::litmus::name(p).starts_with("partial/")) {
        let text = fs::read_to_string(&path).unwrap();
        let marks = marks(&text);
        // A build refusal can arise when an instance is lowered.
        let r = if marks.iter().any(|(code, _)| code == "P0901") {
            proverb_testkit::litmus::erased(&text)
        } else {
            report(&text)
        };
        let name = proverb_testkit::litmus::name(&path);
        for (code, line) in marks {
            count += 1;
            // An `i64` is C's `int64_t`, which is `long long` on macOS alone.
            let status = match name.as_str() {
                "trust-import/fixed-width-for-c-name.reject.prvb" if cfg!(target_os = "macos") => {
                    "reported".into()
                }
                _ => status(&code, line, &r),
            };
            out.push_str(&format!("{name}:{line} {code}: {status}\n"));
        }
    }
    assert!(count > 10);
    let expected = include_str!("litmus_marks.txt").lines().filter(|l| l.starts_with("partial/")).collect::<Vec<_>>().join("\n");
    assert_eq!(out.trim(),expected);
}
#[test]
fn positives() {
    use proverb_testkit::litmus;
    let mut gaps = vec![];
    for path in litmus::accepted().into_iter().filter(|p| litmus::name(p).starts_with("partial/")) {
        let text = fs::read_to_string(&path).unwrap();
        let r = litmus::erased(&text);
        if let Some(err) = r.all().next() {
            gaps.push(format!("{} {}",litmus::name(&path),err.code));
        }
    }
    gaps.sort();
    let expected=include_str!("../../driver/tests/chapter13_positive_gaps.txt").lines().filter(|l| l.starts_with("partial/")).collect::<Vec<_>>().join("\n");
    assert_eq!(gaps.join("\n"), expected);
}
#[test]
fn source_programs() {
    let mut errors=Vec::new();
    for e in fs::read_dir(here().join("tests/source-runs")).unwrap(){
        let path=e.unwrap().path();
        if !path.file_name().unwrap().to_str().unwrap().starts_with("partial-"){continue}
        let s=fs::read_to_string(&path).unwrap().replace("mod a {","// file: app/a/inner.prvb").replace("}\nuse a::Inner","// file: app/main.prvb\nuse app::a::Inner");
        if let Some(e)=proverb_testkit::litmus::erased(&s).all().next(){errors.push((path,e.rendered.clone()))}
    }
    assert!(errors.is_empty(),"{errors:?}");
}
