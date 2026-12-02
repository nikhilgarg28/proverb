//! A rejected litmus program's error marks are what the compiler reports.
//!
//! `//~ error[Pnnnn]: ..` says an error with that code is reported on that
//! line. The code says which stage reports it: P00xx the parser, P01xx
//! name resolution, P02xx type checking, P03xx elaboration and the core.
//! Every such mark is checked here against the stages, run as the
//! compiler runs them. A mark with no code is not checked.
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use proverb_elab::{check_core, elaborate};
use proverb_resolve::{PackageSource, resolve};
use proverb_syntax::{Diagnostic, Source};
use proverb_types::check_with_locals;

fn litmus_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../litmus")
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

/// Every error the stages report, as a code and a line of the program.
fn reported(text: &str) -> BTreeSet<(String, usize)> {
    let starts = file_starts(text);
    let resolved = resolve(PackageSource::from_example(text));
    let mut found = BTreeSet::new();
    let mut note = |file: usize, d: &Diagnostic| {
        let f = &resolved.world.files[file];
        // the standard library's files are not the program's
        let Some((_, start)) = starts.iter().rev().find(|(p, _)| *p == f.path) else {
            return;
        };
        let (line, _) = Source::new(&f.path, &f.text).line_col(d.primary.span.start);
        found.insert((d.code.to_string(), start + line));
    };
    // resolution's errors include the parser's
    for (i, names) in resolved.files.iter().enumerate() {
        for d in &names.diags {
            note(i, d);
        }
    }
    let checked = check_with_locals(&resolved, 1);
    for (i, types) in checked.files.iter().enumerate() {
        for d in &types.diags {
            note(i, d);
        }
    }
    if resolved.errors() + checked.errors() == 0 {
        let elaborated = elaborate(&resolved, &checked, 1);
        for (file, d) in &elaborated.diags {
            note(file.0 as usize, d);
        }
        if elaborated.diags.is_empty()
            && let Some((file, d)) = check_core(&resolved, &elaborated)
        {
            note(file.0 as usize, &d);
        }
    }
    found
}

#[test]
fn every_coded_mark_is_reported_on_its_line() {
    let mut wrong = Vec::new();
    let mut checked = 0;
    for path in rejected() {
        let text = fs::read_to_string(&path).unwrap();
        let marks = marks(&text);
        if marks.is_empty() {
            continue;
        }
        checked += 1;
        let found = reported(&text);
        let name = path
            .strip_prefix(litmus_root())
            .unwrap()
            .display()
            .to_string();
        for (code, line) in marks {
            if !found.contains(&(code.clone(), line)) {
                let there: Vec<String> = found
                    .iter()
                    .filter(|(_, l)| *l == line)
                    .map(|(c, _)| c.clone())
                    .collect();
                let there = if there.is_empty() {
                    "nothing".to_string()
                } else {
                    there.join(", ")
                };
                wrong.push(format!(
                    "{name}:{line}: expected {code}, the compiler reports {there}"
                ));
            }
        }
    }
    assert!(checked >= 30, "only {checked} programs mark a coded error");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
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
