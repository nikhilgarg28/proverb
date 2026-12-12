//! Shared input and syntax observations for virtual package fixtures.

/// A fixture source can record an expected syntax rejection, await support,
/// or be required to parse before any semantic check can run.
pub enum SyntaxExpectation<'a> {
    Parses,
    Pending,
    Rejects(&'a str),
}

#[derive(Debug, PartialEq, Eq)]
pub enum SyntaxObservation {
    Parsed,
    Pending,
    RejectedAsExpected,
}

/// Check syntax only. A successful parse never decides a package verdict.
pub fn observe_syntax(
    source: &str,
    explicit_modules: bool,
    expectation: SyntaxExpectation<'_>,
) -> Result<SyntaxObservation, String> {
    let parsed = if explicit_modules {
        proverb_syntax::parse_module(source)
    } else {
        proverb_syntax::parse(source)
    };
    let diagnostic = parsed.diags.first().map(|d| d.message.as_str());
    match (expectation, diagnostic) {
        (SyntaxExpectation::Parses, None) => Ok(SyntaxObservation::Parsed),
        (SyntaxExpectation::Parses, Some(message)) => Err(format!("does not parse: {message}")),
        (SyntaxExpectation::Pending, Some(_)) => Ok(SyntaxObservation::Pending),
        (SyntaxExpectation::Pending, None) => Err("now parses; remove its unparsed entry".into()),
        (SyntaxExpectation::Rejects(_), None) => {
            Err("parses, and the case expects a syntax error".into())
        }
        (SyntaxExpectation::Rejects(expected), Some(message)) if !message.contains(expected) => {
            Err(format!(
                "the syntax error is `{message}`, not one containing `{expected}`"
            ))
        }
        (SyntaxExpectation::Rejects(_), Some(_)) => Ok(SyntaxObservation::RejectedAsExpected),
    }
}

use std::collections::BTreeMap;
use std::fs;
use std::io::{self, ErrorKind};
use std::path::{Component, Path, PathBuf};

/// Paths in the fixture format use portable, relative slash-separated components.
pub fn safe_path(path: &str) -> bool {
    !path.contains(['\\', ':', '\0'])
        && Path::new(path)
            .components()
            .all(|component| matches!(component, Component::Normal(_)))
        && path
            .split('/')
            .all(|part| !part.is_empty() && part != "." && part != "..")
}

/// Copy a virtual fixture tree into a new scratch directory and return its entry
/// directory. The caller owns scratch storage and may retain it on test failure.
pub fn materialize(
    destination: &Path,
    entry: &str,
    files: &BTreeMap<String, String>,
) -> io::Result<PathBuf> {
    let invalid = |message| io::Error::new(ErrorKind::InvalidInput, message);
    if !safe_path(entry) {
        return Err(invalid(format!("invalid fixture entry {entry:?}")));
    }
    let prefix = format!("{entry}/");
    if !files
        .keys()
        .any(|name| name.starts_with(&prefix) && name.ends_with(".prvb"))
    {
        return Err(invalid(format!("fixture entry {entry:?} has no source")));
    }
    for name in files.keys() {
        if !safe_path(name) || !name.contains('/') {
            return Err(invalid(format!("invalid virtual file {name:?}")));
        }
        for ancestor in Path::new(name).ancestors().skip(1) {
            if files.contains_key(ancestor.to_str().expect("fixture path is Unicode")) {
                return Err(invalid(format!(
                    "virtual file {name:?} has a file as its parent"
                )));
            }
        }
    }

    // Requiring a fresh directory also prevents writes through any existing
    // symlink in the fixture tree. The caller supplies the trusted scratch parent.
    fs::create_dir(destination)?;
    for (name, contents) in files {
        let path = destination.join(name);
        fs::create_dir_all(path.parent().expect("fixture file has a parent"))?;
        fs::write(path, contents)?;
    }
    Ok(destination.join(entry))
}

/// The fixtures `litmus-packages/pending.txt` lists: decided cases whose
/// verdict the compiler does not reach yet, each with the reason (the RFC
/// whose build will reach it). A line is `<topic>/<case>.json: <reason>`;
/// blank lines and lines starting with `#` are ignored. Every listed case
/// must exist and be decided (accept or reject), and be listed once.
pub fn pending(corpus: &Path) -> Result<BTreeMap<String, String>, String> {
    let path = corpus.join("pending.txt");
    let text = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = BTreeMap::new();
    for (i, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let at = |why: &str| format!("litmus-packages/pending.txt:{}: {why}", i + 1);
        let Some((name, reason)) = line.split_once(": ") else {
            return Err(at("expected `<topic>/<case>.json: <reason>`"));
        };
        if reason.trim().is_empty() {
            return Err(at("the reason is empty"));
        }
        if !safe_path(name) || !corpus.join(name).is_file() {
            return Err(at(&format!("`{name}` names no case")));
        }
        if !(name.ends_with(".accept.json") || name.ends_with(".reject.json")) {
            return Err(at(&format!("`{name}` is not a decided case")));
        }
        if out.insert(name.to_string(), reason.to_string()).is_some() {
            return Err(at(&format!("`{name}` is listed twice")));
        }
    }
    Ok(out)
}

/// Compare what a replay observed with the ledger. `observed` maps each
/// replayed case to `Ok(())` when the compiler gave its verdict and to the
/// miss otherwise. A pending case must still miss: once it meets its
/// verdict, the change that built it takes it off the list. Every other
/// case must meet its verdict.
pub fn reconcile(
    pending: &BTreeMap<String, String>,
    observed: &BTreeMap<String, Result<(), String>>,
) -> Vec<String> {
    observed
        .iter()
        .filter_map(
            |(name, result)| match (pending.contains_key(name), result) {
                (true, Ok(())) => Some(format!(
                    "{name}: meets its verdict now; take it off litmus-packages/pending.txt"
                )),
                (false, Err(miss)) => Some(format!("{name}: {miss}")),
                _ => None,
            },
        )
        .collect()
}
