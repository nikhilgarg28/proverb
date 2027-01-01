//! `cargo xtask move-references [--write] [--say] PATH...`: the move to names
//! that are the borrow (`refs.value`). It finds in each program what will
//! change its meaning, and the text that means the same before and after.
//! `--write` puts that text in, if the program stays the same: the same core,
//! or the same errors. Without a path it goes over the examples and the test
//! programs (`PROGRAMS`), so a branch can run it again after it has joined
//! main. `--std` does this for `std/` and `foundation/` in
//! place of the paths. It goes with the old meaning.

use proverb_resolve::{PackageSource, Resolved, parse_all, resolve_beside};
use proverb_syntax::Span;
use proverb_types::readings::{Form, readings};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

/// The folders it goes over when none is named. Snapshots and what Lean's own
/// elaborator reads are not among them.
const PROGRAMS: [&str; 8] = [
    "litmus",
    "litmus-packages",
    "examples",
    "perf",
    "compiler/crates/elab/tests",
    "compiler/crates/testkit/tests/source-runs",
    "compiler/crates/testkit/tests/std-refusals",
    "compiler/crates/types/tests/typed",
];

/// These examples are about the spelling `x.*` itself.
const KEPT: &str = "litmus-packages/deref/";

/// What a program is: its core, or the errors that refuse it.
#[derive(PartialEq, Eq)]
enum Meaning {
    Core(String),
    /// each error's code, and the line it is at
    Errors(Vec<(String, u32)>),
}

/// What became of a program.
enum Outcome {
    /// nothing in it changes
    Kept,
    /// its names are not resolved, for this reason, so nothing was looked for
    Unread(String),
    SameCore,
    SameErrors,
}

/// A place in the text of the whole example.
struct Found {
    line: usize,
    source: String,
    form: Form,
    edits: Vec<(usize, usize, String)>,
    later: bool,
}

pub fn run(root: &Path, args: &[String]) -> bool {
    let write = args.iter().any(|a| a == "--write");
    let say = args.iter().any(|a| a == "--say");
    if args.iter().any(|a| a == "--std") {
        return library(root, write, say);
    }
    let mut files = Vec::new();
    let mut paths: Vec<&str> = (args.iter().map(String::as_str))
        .filter(|a| !a.starts_with("--"))
        .collect();
    let all = paths.is_empty();
    if all {
        paths.extend(PROGRAMS);
    }
    for named in paths {
        let path = root.join(named);
        if path.is_dir() {
            files.extend(crate::repo::files(&path, "prvb"));
            // elsewhere a `.json` may be no package
            if !all || named == "litmus-packages" {
                files.extend(crate::repo::files(&path, "json"));
            }
        } else {
            files.push(path);
        }
    }
    if all {
        files.retain(|f| !crate::repo::rel(root, f).starts_with(KEPT));
    }
    if files.is_empty() {
        eprintln!("error: name the programs, or folders of them");
        return false;
    }
    let results = proverb_resolve::in_parallel(files.len(), 0, |i| one(&files[i], write));
    let mut forms = BTreeMap::<Form, usize>::new();
    let (mut refused, mut left, mut later) = (0, 0, 0);
    let (mut core, mut errors, mut unread) = (0, 0, 0);
    for (path, result) in files.iter().zip(results) {
        let name = crate::repo::rel(root, path);
        let (found, outcome) = match result {
            Ok(result) => result,
            Err(why) => {
                refused += 1;
                println!("{name}: {why}");
                continue;
            }
        };
        for f in &found {
            *forms.entry(f.form).or_default() += 1;
            left += usize::from(f.edits.is_empty());
            later += usize::from(f.later);
            if say || f.edits.is_empty() {
                println!("{name}:{}: {}\n    {}", f.line, f.form.says(), f.source);
            }
        }
        match outcome {
            Outcome::Kept => {}
            Outcome::Unread(why) => {
                unread += 1;
                if say {
                    println!("{name}: not read: {why}");
                }
            }
            Outcome::SameCore => core += 1,
            Outcome::SameErrors => {
                errors += 1;
                if say {
                    println!("{name}: compared by its errors");
                }
            }
        }
    }
    for (form, n) in forms {
        println!("{n:6}  {form:?}");
    }
    let done = if write {
        "rewritten"
    } else {
        "would be rewritten"
    };
    println!(
        "{} programs: {core} {done} with the same core, {errors} with the same errors, \
         {refused} not; {unread} not read",
        files.len()
    );
    println!("{left} places need a person, {later} can only change with the meaning");
    refused == 0
}

/// The files of a package example, each with its path, as one text.
fn joined(files: &[(String, String)]) -> String {
    if let [(_, only)] = files {
        return only.clone();
    }
    let mut out = String::new();
    for (path, text) in files {
        // a package's files stand in `src`, and an example's at its top
        out.push_str(&format!(
            "{}{}\n{text}",
            HEADER,
            path.replacen("/src/", "/", 1)
        ));
        if !text.ends_with('\n') {
            out.push('\n');
        }
    }
    out
}

const HEADER: &str = "// file: ";

/// What is found in a program, and whether its new text means the same.
fn one(path: &Path, write: bool) -> Result<(Vec<Found>, Outcome), String> {
    let whole = fs::read_to_string(path).map_err(|e| e.to_string())?;
    if path.extension().is_none_or(|e| e != "json") {
        let (found, outcome, new) = program(&whole)?;
        if write && new != whole {
            fs::write(path, new).map_err(|e| e.to_string())?;
        }
        return Ok((found, outcome));
    }
    let example: serde_json::Value = serde_json::from_str(&whole).map_err(|e| e.to_string())?;
    let files: Vec<(String, String)> = (example["files"].as_object().into_iter().flatten())
        .filter(|(path, _)| path.ends_with(".prvb"))
        .map(|(path, text)| (path.clone(), text.as_str().unwrap_or_default().to_string()))
        .collect();
    if files.is_empty() {
        return Ok((Vec::new(), Outcome::Unread("it has no source".to_string())));
    }
    let text = joined(&files);
    let (found, outcome, new) = program(&text)?;
    if !write || new == text {
        return Ok((found, outcome));
    }
    let parts: Vec<String> = match &files[..] {
        [_] => vec![new],
        // each header is a line, and none of them is changed
        _ => (new.split(HEADER).skip(1))
            .map(|part| part.split_once('\n').map_or("", |(_, t)| t).to_string())
            .collect(),
    };
    if parts.len() != files.len() {
        return Err("its files cannot be told apart".to_string());
    }
    // only the text of each file changes, not how the example is written
    let mut out = whole;
    for ((_, old), mut new) in files.iter().zip(parts) {
        if !old.ends_with('\n') && new.ends_with('\n') {
            new.pop();
        }
        let quoted = |t: &str| serde_json::to_string(t).expect("a string is JSON");
        let (old, new) = (quoted(old), quoted(&new));
        if old != new {
            if out.matches(&old).count() != 1 {
                return Err("the text of a file is not found in the example".to_string());
            }
            out = out.replacen(&old, &new, 1);
        }
    }
    fs::write(path, out).map_err(|e| e.to_string())?;
    Ok((found, outcome))
}

/// What is found in the text of a program, and its new text.
fn program(text: &str) -> Result<(Vec<Found>, Outcome, String), String> {
    let found = match find(text) {
        Ok(found) => found,
        Err(why) => return Ok((Vec::new(), Outcome::Unread(why), text.to_string())),
    };
    let mut edits: Vec<_> = (found.iter().filter(|f| !f.later))
        .flat_map(|f| f.edits.iter().cloned())
        .collect();
    if edits.is_empty() {
        return Ok((found, Outcome::Kept, text.to_string()));
    }
    let new = apply(text, &mut edits);
    let (was, is) = (meaning(text), meaning(&new));
    if was != is {
        return Err(match (was, is) {
            (Meaning::Core(_), Meaning::Core(_)) => "another core".to_string(),
            (Meaning::Errors(a), Meaning::Errors(b)) => format!("other errors: {a:?}, now {b:?}"),
            (Meaning::Core(_), Meaning::Errors(b)) => format!("refused now: {b:?}"),
            (Meaning::Errors(a), Meaning::Core(_)) => format!("accepted now, and was not: {a:?}"),
        });
    }
    if find(&new)
        .unwrap_or_default()
        .iter()
        .any(|f| !f.later && !f.edits.is_empty())
    {
        return Err("the new text would change again".to_string());
    }
    let outcome = match is {
        Meaning::Core(_) => Outcome::SameCore,
        Meaning::Errors(_) => Outcome::SameErrors,
    };
    Ok((found, outcome, new))
}

fn apply(text: &str, edits: &mut Vec<(usize, usize, String)>) -> String {
    edits.sort();
    edits.dedup();
    let mut new = text.to_string();
    for (from, to, with) in edits.iter().rev() {
        new.replace_range(*from..*to, with);
    }
    new
}

fn resolved(text: &str) -> Resolved {
    let prefix = proverb_sysroot::prefix(proverb_target::Target::host());
    let sources = PackageSource::from_example(text);
    let parsed = parse_all(&sources, 1);
    resolve_beside(&prefix.resolved, sources, parsed, 1)
}

/// Or the first error, if the names of the program cannot be resolved.
fn find(text: &str) -> Result<Vec<Found>, String> {
    let target = proverb_target::Target::host();
    let resolved = resolved(text);
    if resolved.errors() > 0 {
        let first = (resolved.files.iter().flat_map(|f| &f.diags)).find(|d| !d.is_warning());
        return Err(first.map_or(String::new(), |d| format!("{} {}", d.code, d.message)));
    }
    let prefix = proverb_sysroot::prefix(target);
    let checked = proverb_types::check_beside_prefix(&prefix.types, &resolved, 1, true, target);
    let packages = PackageSource::from_example(text);
    let bodies: Vec<&str> = (packages.iter().flat_map(|p| &p.files))
        .map(|(_, body)| body.trim_end_matches('\n'))
        .collect();
    let mut out = Vec::new();
    for r in readings(&resolved, &checked) {
        let whole: &str = &resolved.world.file(r.file).text;
        // a file of the example stands in its text as it is, and what a
        // derive writes follows the file
        let Some(body) = bodies
            .iter()
            .find(|b| !b.is_empty() && whole.starts_with(**b))
        else {
            continue;
        };
        if r.span.end as usize > body.len() {
            continue;
        }
        let start = text.find(*body).expect("the file is part of the example");
        let at = |s: Span| (start + s.start as usize, start + s.end as usize);
        let from = at(r.span).0;
        let line = text[..from].matches('\n').count();
        out.push(Found {
            line: line + 1,
            source: text
                .lines()
                .nth(line)
                .unwrap_or_default()
                .trim()
                .to_string(),
            form: r.form,
            edits: (r.edits.into_iter().map(|(s, t)| (at(s).0, at(s).1, t))).collect(),
            later: r.later,
        });
    }
    Ok(out)
}

fn meaning(text: &str) -> Meaning {
    let target = proverb_target::Target::host();
    let resolved = resolved(text);
    let errors = |all: Vec<&Vec<proverb_syntax::Diagnostic>>| {
        let mut out = Vec::new();
        for (diags, file) in all.into_iter().zip(&resolved.world.files) {
            let source = file.source();
            for d in diags.iter().filter(|d| !d.is_warning()) {
                let line = source.line_col(source.shown(d.primary.span).start).0;
                out.push((d.code.to_string(), line as u32));
            }
        }
        Meaning::Errors(out)
    };
    if resolved.errors() > 0 {
        return errors(resolved.files.iter().map(|f| &f.diags).collect());
    }
    let prefix = proverb_sysroot::prefix(target);
    let checked = proverb_types::check_beside_prefix(&prefix.types, &resolved, 1, true, target);
    if checked.errors() > 0 {
        return errors(checked.files.iter().map(|f| &f.diags).collect());
    }
    match proverb_testkit::checked::core_text(text, target) {
        Ok(core) => Meaning::Core(core),
        Err(why) => Meaning::Errors(vec![(why, 0)]),
    }
}

/// The same for `std/` and `foundation/` of this checkout. What a derive
/// writes, and what `cargo xtask std` makes from a template, is only counted:
/// it changes where it is made. Whether the library stays the same is for
/// whoever writes it to compare.
fn library(root: &Path, write: bool, say: bool) -> bool {
    let target = proverb_target::Target::host();
    let resolved = match libraries(root, target) {
        Ok(resolved) if resolved.errors() == 0 => resolved,
        Ok(resolved) => {
            eprintln!("{}", resolved.render());
            return false;
        }
        Err(e) => {
            eprintln!("error: {e}");
            return false;
        }
    };
    let checked = proverb_types::check_for_target(&resolved, 0, true, target);
    if checked.errors() > 0 {
        eprintln!("{}", checked.render(&resolved));
        return false;
    }
    let mut all = BTreeMap::<u32, Vec<proverb_types::readings::Reading>>::new();
    for r in readings(&resolved, &checked) {
        all.entry(r.file.0).or_default().push(r);
    }
    // where each place is written, and its form
    let mut counts = BTreeMap::<(&str, Form), usize>::new();
    let (mut later, mut left, mut files) = (0, 0, 0);
    for (file, found) in all {
        let file = resolved.world.file(proverb_resolve::FileId(file));
        let text: &str = &file.text;
        // the file as it is written, before its closures were expanded
        let written = file.text.physical().unwrap_or(text);
        let places = [
            root.join(&file.path),
            root.join("foundation").join(&file.path),
        ];
        let path = (places.into_iter()).find_map(|p| {
            let on_disk = fs::read_to_string(&p).ok()?;
            (!on_disk.is_empty() && written.starts_with(&*on_disk)).then_some((p, on_disk))
        });
        let Some((path, on_disk)) = path else {
            eprintln!("error: {} is not as it is on the disk", file.path);
            return false;
        };
        let made = on_disk.starts_with("// Generated by");
        // where a place of the text that was checked is in the file
        let place = |span: Span| {
            let span = match file.text.map() {
                Some(map) => map.editable(span, written)?,
                None => span,
            };
            (span.end as usize <= on_disk.len()).then_some(span)
        };
        let mut edits = Vec::new();
        for r in found {
            let moved: Option<Vec<_>> = (r.edits.iter())
                .map(|(span, t)| Some((place(*span)?, t.clone())))
                .collect();
            let origin = match &moved {
                _ if made => "template",
                Some(_) => "written",
                None => "derived",
            };
            *counts.entry((origin, r.form)).or_default() += 1;
            if say {
                let (from, to) = (r.span.start as usize, r.span.end as usize);
                let start = text[..from].rfind('\n').map_or(0, |i| i + 1);
                let end = text[to..].find('\n').map_or(text.len(), |i| to + i);
                let line = text[..from].matches('\n').count() + 1;
                let source: String = text[start..end].trim().chars().take(160).collect();
                println!("{origin} {}:{line}: {:?}\n    {source}", file.path, r.form);
            }
            if origin == "written" {
                later += usize::from(r.later);
                left += usize::from(r.edits.is_empty());
                if !r.later {
                    edits.extend(
                        (moved.into_iter().flatten())
                            .map(|(s, t)| (s.start as usize, s.end as usize, t)),
                    );
                }
            }
        }
        if !edits.is_empty() {
            files += 1;
            if write && let Err(e) = fs::write(&path, apply(&on_disk, &mut edits)) {
                eprintln!("error: cannot write {}: {e}", path.display());
                return false;
            }
        }
    }
    for ((origin, form), n) in counts {
        println!("{n:6}  {origin} {form:?}");
    }
    println!(
        "{files} files; {left} places need a person, {later} can only change with the meaning"
    );
    true
}

/// `foundation` and `std` of this checkout.
fn libraries(root: &Path, target: proverb_target::Target) -> std::io::Result<Resolved> {
    let foundation = proverb_resolve::organized_foundation();
    let standard = proverb_resolve::organized_standard_at(&root.join("std"), target)?;
    Ok(proverb_resolve::resolve_organized(
        vec![foundation.source, standard.source],
        (foundation.parsed.into_iter())
            .chain(standard.parsed)
            .collect(),
        (foundation.modules.into_iter())
            .chain(standard.modules)
            .map(Some)
            .collect(),
        Vec::new(),
        0,
    ))
}
