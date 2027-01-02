//! Enumerate decided programs and collect the diagnostics for rejections.
//!
//! Shared by the test of litmus error marks (`tests/litmus_marks.rs`) and
//! by `cargo xtask messages`, which reads every rendered diagnostic for
//! words of the compiler's own vocabulary.

use std::fs;
use std::path::{Path, PathBuf};

use crate::checked::{Rejection, verify};
use proverb_elab::diagnostics;
use proverb_resolve::organization::standard_configuration;
use proverb_resolve::{PackageSource, parse_all, resolve_beside};
use proverb_syntax::configuration::select;
use proverb_syntax::{Diagnostic, render_text};
use proverb_target::Target;

/// Each coded mark: its code and the line of the program it is about.
pub fn marks(text: &str) -> Vec<(String, usize)> {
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

/// The `litmus/` directory of the repository.
pub fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus")
}

/// Every `*.reject.prvb` program under `litmus/`, in path order.
pub fn rejected() -> Vec<PathBuf> {
    programs(".reject.prvb")
}

/// Every `*.accept.prvb` program under `litmus/`, in path order.
pub fn accepted() -> Vec<PathBuf> {
    programs(".accept.prvb")
}

fn programs(suffix: &str) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for topic in fs::read_dir(root()).unwrap() {
        let topic = topic.unwrap().path();
        if !topic.is_dir() {
            continue;
        }
        for file in fs::read_dir(&topic).unwrap() {
            let file = file.unwrap().path();
            if file.to_string_lossy().ends_with(suffix) {
                out.push(file);
            }
        }
    }
    out.sort();
    out
}

/// A program's path relative to `litmus/`.
pub fn name(path: &Path) -> String {
    path.strip_prefix(root())
        .unwrap_or(path)
        .display()
        .to_string()
}

/// Where each file of a program starts: the program's line just before its
/// first line. A program's text before its first `// file:` line is the
/// file `example/main.prvb`, as `PackageSource::from_example` makes it.
pub fn file_starts(text: &str) -> Vec<(String, usize)> {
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
/// the standard library), its message, the text the compiler wrote for it
/// and the whole diagnostic as a programmer sees it.
pub struct Error {
    pub code: String,
    pub line: Option<usize>,
    pub message: String,
    /// The message, labels, notes and help, one a line: everything but the
    /// program's own text.
    pub prose: String,
    pub rendered: String,
}

/// What the compiler wrote in a diagnostic, without the source it shows.
pub fn prose(d: &Diagnostic) -> String {
    let mut out = vec![d.message.as_str(), d.primary.text.as_str()];
    out.extend(d.secondary.iter().map(|l| l.text.as_str()));
    out.extend(d.related.iter().map(|r| r.label.as_str()));
    out.extend(d.notes.iter().map(String::as_str));
    out.extend(d.help.iter().map(|h| h.text.as_str()));
    out.retain(|t| !t.is_empty());
    out.join("\n")
}

/// What the stages make of a program, run as the compiler runs them.
#[derive(Default)]
pub struct Report {
    /// The errors of resolution, which include the parser's, and of type
    /// checking.
    pub front_end: Vec<Error>,
    /// Elaboration's errors, if the front end accepts the program.
    pub elaboration: Vec<Error>,
    /// The core checker's error, if elaboration reports none.
    pub core: Option<Error>,
}

impl Report {
    /// Every error, in the order the stages report them.
    pub fn all(&self) -> impl Iterator<Item = &Error> {
        self.front_end
            .iter()
            .chain(&self.elaboration)
            .chain(&self.core)
    }
}

/// Stop after name and type checking for frontend-only examples.
pub fn front_end(text: &str) -> Vec<Error> {
    front_end_for_target(text, Target::host())
}

pub fn front_end_for_target(text: &str, target: Target) -> Vec<Error> {
    collect(text, target, true, false).front_end
}

pub fn report(text: &str) -> Report {
    report_for_target(text, Target::host())
}

pub fn report_for_target(text: &str, target: Target) -> Report {
    collect(text, target, false, false)
}

/// `report`, and a program the core accepts is also erased as `proverb
/// check` erases it in a dev build, every shareable generic instance
/// through its shared body. A construct erasure cannot lower yet is
/// reported as the driver reports it.
pub fn erased(text: &str) -> Report {
    collect(text, Target::host(), false, true)
}

fn collect(text: &str, target: Target, front_only: bool, erase: bool) -> Report {
    let starts = file_starts(text);
    let prefix = proverb_sysroot::prefix(target);
    let sources = PackageSource::from_example(text);
    // attributes are read before names, as `proverb check` does
    let configuration = standard_configuration(false);
    let parsed = parse_all(&sources, 1)
        .into_iter()
        .zip(sources.iter().flat_map(|p| &p.files))
        .map(|(parsed, (_, text))| select(parsed, text, &configuration))
        .collect();
    let resolved = resolve_beside(&prefix.resolved, sources, parsed, 1);
    let error = |file: usize, d: &Diagnostic| {
        let f = &resolved.world.files[file];
        let source = f.source();
        let line = starts
            .iter()
            .rev()
            .find(|(p, _)| *p == f.path)
            .map(|(_, start)| start + source.line_col(source.shown(d.primary.span).start).0);
        Error {
            code: d.code.to_string(),
            line,
            message: d.message.clone(),
            prose: prose(d),
            rendered: render_text(&source, d),
        }
    };
    // a warning rejects nothing, so it marks nothing (RFC 0050)
    let mut out = Report::default();
    for (i, names) in resolved.files.iter().enumerate() {
        out.front_end.extend(
            names
                .diags
                .iter()
                .filter(|d| !d.is_warning())
                .map(|d| error(i, d)),
        );
    }
    let checked = proverb_types::check_beside_prefix(&prefix.types, &resolved, 1, true, target);
    for (i, types) in checked.files.iter().enumerate() {
        out.front_end.extend(
            types
                .diags
                .iter()
                .filter(|d| !d.is_warning())
                .map(|d| error(i, d)),
        );
    }
    if front_only || resolved.errors() + checked.errors() > 0 {
        return out;
    }
    for (file, d) in proverb_types::typed_out::declaration_errors(&resolved, &checked) {
        out.elaboration.push(error(file.0 as usize, &d));
    }
    if !out.elaboration.is_empty() {
        return out;
    }
    let all = vec![true; resolved.world.files.len()];
    if let Err(problem) =
        proverb_elab::from_source::foreign_declarations(&resolved, &checked.sigs, &all, |_| {})
    {
        let (file, diagnostic) = *problem;
        out.elaboration.push(error(file.0 as usize, &diagnostic));
        return out;
    }
    let files = resolved.world.files.iter();
    let concerns: Vec<_> = files.map(proverb_c_headers::Concern::of).collect();
    let concerns: Vec<_> = concerns.iter().collect();
    // each import block against its header, as `proverb check` does it
    // (`trust.import.check`); these sources are not on disk, so a quoted
    // header is found only on the C compiler's include path
    let (headers, problems) =
        proverb_c_headers::probes(&resolved, &checked.sigs, target.c, &concerns);
    let problems = if problems.is_empty() {
        proverb_c_headers::check(&headers, |scratch, _| {
            Ok(proverb_c_headers::host_compiler(scratch, None))
        })
        .expect("the C header probe runs")
    } else {
        problems
    };
    if !problems.is_empty() {
        out.elaboration
            .extend(problems.iter().map(|(file, d)| error(*file, d)));
        return out;
    }
    let reported = |result: Result<(u32, Diagnostic), diagnostics::Failure>| match result {
        Ok((file, d)) => error(file as usize, &d),
        Err(failure) => Error {
            code: proverb_syntax::Code(failure.code).to_string(),
            line: None,
            prose: format!("{}\n{}", failure.message, failure.help),
            rendered: format!("{}\nhelp: {}", failure.message, failure.help),
            message: failure.message,
        },
    };
    let erasure = |checked: proverb_erase::chapter13::Checked13<'_>,
                   origins: &[proverb_elab::from_typed::FnOrigins]| {
        use proverb_erase::chapter13::{Erasure, Specialization};
        let e = Erasure::new(&checked, target, Specialization::AlwaysShare)
            .and_then(|e| e.collect(1))
            .err()?;
        let (code, help) = e.refusal().unwrap_or((
            proverb_elab::codes::NOT_YET.0,
            proverb_elab::codes::NOT_YET_HELP,
        ));
        // Use the statement path recorded by erasure, just as the
        // driver does for a refused instance (Metadata.report_chapter13).
        if let Some(f) = e
            .function
            .as_deref()
            .and_then(|n| origins.iter().find(|f| f.name == n))
        {
            let file = &resolved.world.files[f.file as usize];
            let node = f.origins.node_at(&e.path).unwrap_or(f.decl);
            let at = file.parsed.tree.node(node.0);
            let d = diagnostics::Failure::new(code, e.message, help).at(at, &file.text);
            return Some(error(f.file as usize, &d));
        }
        Some(Error {
            code: proverb_syntax::Code(code).to_string(),
            line: None,
            prose: format!("{}\n{help}", e.message),
            rendered: format!("{}\nhelp: {help}", e.message),
            message: e.message,
        })
    };
    match verify(&resolved, checked, target, 1, |checked, origins| {
        erase.then(|| erasure(checked, origins)).flatten()
    }) {
        Ok(None) => {}
        Ok(Some(error)) => out.elaboration.push(error),
        Err(Rejection::Instances(d)) => out.elaboration.push(reported(*d)),
        Err(Rejection::Elaboration(stop)) => {
            out.elaboration
                .push(reported(diagnostics::elaboration(&stop, &resolved)));
        }
        Err(Rejection::Core(e, origins)) => {
            out.core = Some(reported(diagnostics::rejection(&e, &origins, |file| {
                resolved.world.files.get(file as usize)
            })));
        }
    }
    out
}

/// A word of the compiler's own vocabulary that a message must not use,
/// from `diagnostics/banned-words.txt`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Banned {
    /// Matched as a whole word, ignoring case.
    Word(String),
    /// Matched anywhere, as written.
    Text(String),
    /// A dotted rule identifier with this first part, such as `core.`
    /// followed by more parts.
    RulePrefix(String),
    /// A sigil followed by a letter, digit or `_`: a name the compiler
    /// invents, such as `%3` or `$fact5`.
    Fresh(char),
}

/// Reads the list: one entry a line, `word:`, `text:`, `rule:` or `fresh:`
/// and the entry; `#` starts a comment.
pub fn banned_words(text: &str) -> Result<Vec<Banned>, String> {
    let mut out = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let line = line.split_once('#').map_or(line, |(l, _)| l).trim();
        if line.is_empty() {
            continue;
        }
        let (kind, entry) = line
            .split_once(':')
            .ok_or_else(|| format!("line {}: no `kind:`", i + 1))?;
        let entry = entry.trim().to_string();
        if entry.is_empty() {
            return Err(format!("line {}: empty entry", i + 1));
        }
        out.push(match kind.trim() {
            "word" => Banned::Word(entry),
            "text" => Banned::Text(entry),
            "rule" => Banned::RulePrefix(entry),
            "fresh" => {
                let mut cs = entry.chars();
                match (cs.next(), cs.next()) {
                    (Some(c), None) => Banned::Fresh(c),
                    _ => return Err(format!("line {}: a fresh sigil is one character", i + 1)),
                }
            }
            k => return Err(format!("line {}: unknown kind `{k}`", i + 1)),
        });
    }
    Ok(out)
}

fn word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// The entries of `banned` that `text` uses.
pub fn leaks<'b>(text: &str, banned: &'b [Banned]) -> Vec<&'b Banned> {
    banned
        .iter()
        .filter(|b| match b {
            Banned::Text(t) => text.contains(t.as_str()),
            Banned::Word(w) => {
                let lower = text.to_lowercase();
                let w = w.to_lowercase();
                lower.match_indices(&w).any(|(at, _)| {
                    let before = lower[..at].chars().next_back();
                    let after = lower[at + w.len()..].chars().next();
                    !before.is_some_and(word_char) && !after.is_some_and(word_char)
                })
            }
            Banned::Fresh(c) => text
                .match_indices(*c)
                .any(|(at, m)| text[at + m.len()..].starts_with(word_char)),
            Banned::RulePrefix(p) => text.match_indices(&format!("{p}.")).any(|(at, m)| {
                let before = text[..at].chars().next_back();
                let rest = &text[at + m.len()..];
                !before.is_some_and(|c| word_char(c) || c == '.')
                    && rest.starts_with(|c: char| c.is_ascii_lowercase())
            }),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_word_matches_whole_words_only() {
        let b = banned_words("word: core\ntext: %\nrule: fn # comment\nfresh: $\n").unwrap();
        let hit = |t: &str| leaks(t, &b).len();
        assert_eq!(hit("the Core rejected it"), 1);
        assert_eq!(hit("a score of three"), 0);
        assert_eq!(hit("cannot prove %3 = x"), 1);
        assert_eq!(hit("fn.erase.body: a loop"), 1);
        assert_eq!(hit("the fn. ends"), 0);
        assert_eq!(hit("std::fn.x"), 1);
        assert_eq!(hit("self.fn.call"), 0);
        assert_eq!(hit("cannot prove $1 > 0"), 1);
        assert_eq!(hit("costs $ x"), 0);
        assert_eq!(hit("cannot prove `$fact5`"), 1);
    }

    #[test]
    fn a_bad_line_is_an_error() {
        assert!(banned_words("core").is_err());
        assert!(banned_words("odd: x").is_err());
        assert!(banned_words("word:").is_err());
        assert!(banned_words("fresh: ab").is_err());
    }
}
