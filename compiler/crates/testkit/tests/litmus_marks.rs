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

use proverb_elab::{check_core, codes, elaborate};
use proverb_resolve::{PackageSource, resolve};
use proverb_syntax::{Diagnostic, Source};
use proverb_types::check_with_locals;

fn here() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn litmus_root() -> PathBuf {
    here().join("../../../litmus")
}

fn rejected() -> Vec<PathBuf> {
    let mut out = Vec::new();
    for topic in fs::read_dir(litmus_root()).unwrap() {
        let topic = topic.unwrap().path();
        if !topic.is_dir() {
            continue;
        }
        for file in fs::read_dir(&topic).unwrap() {
            let file = file.unwrap().path();
            if file.to_string_lossy().ends_with(".reject.prvb") {
                out.push(file);
            }
        }
    }
    out.sort();
    assert!(
        out.len() >= 100,
        "found only {} rejected programs",
        out.len()
    );
    out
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

/// Each coded mark: its code and the line of the program it is about.
fn marks(text: &str) -> Vec<(String, usize)> {
    let mut out = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let Some(at) = line.find("//~") else { continue };
        let rest = &line[at + 3..];
        let up = rest.chars().take_while(|c| *c == '^').count();
        let rest = rest[up..].trim_start();
        if let Some(code) = rest.strip_prefix("error[").and_then(|r| r.split_once(']')) {
            out.push((code.0.to_string(), i + 1 - up));
        }
    }
    out
}

/// Where each file of a program starts: the program's line just before its
/// first line. A program's text before its first `// file:` line is the
/// file `example/main.prvb`, as `PackageSource::from_example` makes it.
fn file_starts(text: &str) -> Vec<(String, usize)> {
    let mut out = vec![("example/main.prvb".to_string(), 0)];
    for (i, line) in text.lines().enumerate() {
        if let Some(path) = line.strip_prefix("// file: ") {
            let path = path.split(',').next().unwrap_or("").trim();
            let path = if path.contains('/') {
                path.to_string()
            } else {
                format!("example/{path}")
            };
            out.push((path, i + 1));
        }
    }
    out
}

/// An error a stage reports: its code, its line in the program (none in
/// the standard library), and its message.
struct Error {
    code: String,
    line: Option<usize>,
    message: String,
}

/// What the stages make of a program, run as the compiler runs them.
#[derive(Default)]
struct Report {
    /// The errors of resolution, which include the parser's, and of type
    /// checking.
    front_end: Vec<Error>,
    /// Elaboration's errors, if the front end accepts the program.
    elaboration: Vec<Error>,
    /// The core checker's error, if elaboration reports none.
    core: Option<Error>,
}

fn report(text: &str) -> Report {
    let starts = file_starts(text);
    let resolved = resolve(PackageSource::from_example(text));
    let error = |file: usize, d: &Diagnostic| {
        let f = &resolved.world.files[file];
        let line = starts
            .iter()
            .rev()
            .find(|(p, _)| *p == f.path)
            .map(|(_, start)| {
                start
                    + Source::new(&f.path, &f.text)
                        .line_col(d.primary.span.start)
                        .0
            });
        Error {
            code: d.code.to_string(),
            line,
            message: d.message.clone(),
        }
    };
    let mut out = Report::default();
    for (i, names) in resolved.files.iter().enumerate() {
        out.front_end
            .extend(names.diags.iter().map(|d| error(i, d)));
    }
    let checked = check_with_locals(&resolved, 1);
    for (i, types) in checked.files.iter().enumerate() {
        out.front_end
            .extend(types.diags.iter().map(|d| error(i, d)));
    }
    if resolved.errors() + checked.errors() > 0 {
        return out;
    }
    let elaborated = elaborate(&resolved, &checked, 1);
    out.elaboration = elaborated
        .diags
        .iter()
        .map(|(file, d)| error(file.0 as usize, d))
        .collect();
    if out.elaboration.is_empty() {
        out.core = check_core(&resolved, &elaborated).map(|(file, d)| error(file.0 as usize, &d));
    }
    out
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
    let not_yet = codes::NOT_YET.to_string();
    let core = codes::CORE_REJECTED.to_string();
    let mut there: Vec<&str> = all
        .iter()
        .filter(|e| e.line == Some(line) && e.code != not_yet && e.code != core)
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
        .filter(|e| e.code == not_yet)
        .min_by_key(|e| e.line)
    {
        let what = e
            .message
            .strip_prefix("the compiler cannot translate ")
            .and_then(|m| m.strip_suffix(" to the core yet"))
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
    for path in rejected() {
        let text = fs::read_to_string(&path).unwrap();
        let marks = marks(&text);
        let r = report(&text);
        let name = path
            .strip_prefix(litmus_root())
            .unwrap()
            .display()
            .to_string();
        for (code, line) in marks {
            count += 1;
            out.push_str(&format!(
                "{name}:{line} {code}: {}\n",
                status(&code, line, &r)
            ));
        }
    }
    assert!(count >= 100, "only {count} marks");
    if let Some(differ) = recorded(&here().join("tests/litmus_marks.txt"), &out) {
        panic!("{differ}");
    }
}

#[test]
fn a_mark_names_the_line_it_is_about() {
    let text = "fn f() {} //~ error[P0001]: here\n//~^ error[P0002]: above\n\n//~^^ error[P0003]: two up\n";
    assert_eq!(
        marks(text),
        vec![
            ("P0001".into(), 1),
            ("P0002".into(), 1),
            ("P0003".into(), 2)
        ]
    );
}

#[test]
fn a_line_is_counted_in_the_program_not_the_file() {
    let text = "//~ question: q\n// file: dep/a.prvb\npub fn one() {}\n// file: app/main.prvb\nfn two() {}\n";
    assert_eq!(
        file_starts(text),
        vec![
            ("example/main.prvb".into(), 0),
            ("dep/a.prvb".into(), 2),
            ("app/main.prvb".into(), 4)
        ]
    );
}

#[test]
fn a_status_names_what_stops_the_mark() {
    let at = |code: &str, line: usize| Error {
        code: code.into(),
        line: Some(line),
        message: "the compiler cannot translate generic functions to the core yet".into(),
    };
    let front = Report {
        front_end: vec![at("P0100", 3), at("P0200", 5)],
        ..Report::default()
    };
    assert_eq!(status("P0200", 5, &front), "reported");
    assert_eq!(status("P0200", 6, &front), "wrong: reported on line 5");
    assert_eq!(status("P0310", 5, &front), "wrong: reports P0200");
    assert_eq!(status("P0310", 7, &front), "stopped: P0100 on line 3");
    let elab = Report {
        elaboration: vec![at("P0300", 2)],
        ..Report::default()
    };
    assert_eq!(status("P0310", 7, &elab), "not yet: generic functions");
    let core = Report {
        core: Some(at("P0301", 7)),
        ..Report::default()
    };
    assert_eq!(status("P0311", 7, &core), "core rejects");
    assert_eq!(status("P0311", 7, &Report::default()), "wrong: accepted");
}
