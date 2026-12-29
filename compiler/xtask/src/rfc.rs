//! Numbered RFCs, rule provenance, and declarative package litmus cases.
//! These checks validate the design artifacts, not the proposed semantics.

use crate::{Report, repo};
use proverb_testkit::package_fixture::{SyntaxExpectation, observe_syntax, safe_path};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

pub const BASELINE: &str = "design/rfcs/legacy-rules.txt";
const TEMPLATE: &str = "design/rfcs/0000-template.md";
const SECTIONS: &[&str] = &[
    "Summary",
    "Motivation",
    "Design",
    "Rules",
    "Interactions",
    "Alternatives",
    "Prior art",
    "Unresolved questions",
];

#[derive(Debug)]
pub struct Rfc {
    pub path: String,
    pub number: String,
    pub title: String,
    pub status: String,
    pub rules: BTreeMap<String, Vec<String>>,
    /// `## Renamed rules`: each rule's previous identifier and its new one.
    pub renames: Vec<(String, String)>,
    /// `## Reworded rules`: rules whose text changes and whose meaning does not.
    pub reworded: BTreeSet<String>,
}

fn field<'a>(text: &'a str, key: &str) -> Option<&'a str> {
    let prefix = format!("- **{key}:** ");
    text.lines()
        .take_while(|l| !l.starts_with("## "))
        .find_map(|l| l.strip_prefix(&prefix))
        .map(str::trim)
}

fn number(path: &str) -> Option<&str> {
    let name = path.strip_prefix("design/rfcs/")?.strip_suffix(".md")?;
    let (n, slug) = name.split_once('-')?;
    (n.len() == 4 && n.bytes().all(|b| b.is_ascii_digit()) && crate::valid_name(slug)).then_some(n)
}

fn live(rfc: &Rfc) -> bool {
    matches!(rfc.status.as_str(), "draft" | "proposed" | "accepted")
}

fn historical(rfc: &Rfc) -> bool {
    matches!(rfc.status.as_str(), "accepted" | "superseded")
}

fn rows(path: &str, text: &str, report: &mut Report) -> BTreeMap<String, Vec<String>> {
    let mut out = BTreeMap::new();
    let mut section = false;
    let mut fence = false;
    for (i, line) in text.lines().enumerate() {
        if line.starts_with("```") {
            fence = !fence;
        }
        if fence {
            continue;
        }
        if line.starts_with("## ") {
            section = line == "## Rules";
        }
        if !section || !line.starts_with('|') {
            continue;
        }
        let cells: Vec<_> = line.trim_matches('|').split('|').map(str::trim).collect();
        if matches!(cells[0], "Rule") || cells[0].starts_with('-') {
            continue;
        }
        let at = format!("{path}:{}", i + 1);
        let id = cells[0].strip_prefix('`').and_then(|s| s.strip_suffix('`'));
        let Some(id) = id.filter(|id| repo::valid_rule_id(id)) else {
            report.error(&at, "a Rules row begins with a rule ID in backticks");
            continue;
        };
        let examples = cells
            .get(1)
            .map(|s| repo::rules_named(s))
            .unwrap_or_default();
        if out.insert(id.to_string(), examples).is_some() {
            report.error(&at, format!("duplicate Rules row for `{id}`"));
        }
    }
    out
}

/// The rule IDs in the cells of each row of a section's table.
fn id_rows(path: &str, text: &str, heading: &str, report: &mut Report) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    let mut section = false;
    let mut fence = false;
    for (i, line) in text.lines().enumerate() {
        if line.starts_with("```") {
            fence = !fence;
        }
        if fence {
            continue;
        }
        if line.starts_with("## ") {
            section = line.strip_prefix("## ") == Some(heading);
        }
        if !section || !line.starts_with('|') {
            continue;
        }
        let cells: Vec<_> = line.trim_matches('|').split('|').map(str::trim).collect();
        if !cells[0].starts_with('`') {
            // the header and the rule under it
            continue;
        }
        let ids: Vec<String> = cells
            .iter()
            .filter_map(|c| c.strip_prefix('`').and_then(|s| s.strip_suffix('`')))
            .filter(|id| repo::valid_rule_id(id))
            .map(str::to_string)
            .collect();
        if ids.len() != cells.len() {
            report.error(
                &format!("{path}:{}", i + 1),
                format!("a `{heading}` row holds rule IDs in backticks"),
            );
            continue;
        }
        out.push(ids);
    }
    out
}

/// Follow renames back to the IDs under which a rule was first recorded.
/// Several renames can appear together, in either order.
fn origins<'a>(id: &'a str, rfcs: &'a [Rfc]) -> BTreeSet<&'a str> {
    let mut ids = BTreeSet::from([id]);
    loop {
        let before = ids.len();
        for r in rfcs.iter().filter(|r| live(r) || historical(r)) {
            for (old, new) in &r.renames {
                if ids.contains(new.as_str()) {
                    ids.insert(old.as_str());
                }
            }
        }
        if ids.len() == before {
            return ids;
        }
    }
}

pub fn read(root: &Path, report: &mut Report) -> Vec<Rfc> {
    let mut out = Vec::new();
    let mut numbers = BTreeSet::new();
    let mut replacements = Vec::new();
    for path in repo::files(&root.join("design/rfcs"), "md") {
        let path = repo::rel(root, &path);
        if path == "design/rfcs/README.md" {
            continue;
        }
        let Some(n) = number(&path) else {
            report.error(&path, "expected design/rfcs/NNNN-slug.md");
            continue;
        };
        if !numbers.insert(n.to_string()) {
            report.error(&path, format!("duplicate RFC number {n}"));
        }
        let text = fs::read_to_string(root.join(&path)).unwrap_or_default();
        let title = text
            .lines()
            .next()
            .unwrap_or_default()
            .strip_prefix(&format!("# RFC {n}: "))
            .unwrap_or_default()
            .trim();
        if title.is_empty() {
            report.error(&path, format!("title must be `# RFC {n}: <title>`"));
        }
        let status = field(&text, "Status").unwrap_or_default();
        if !matches!(
            status,
            "draft" | "proposed" | "accepted" | "rejected" | "superseded"
        ) {
            report.error(
                &path,
                "Status must be draft, proposed, accepted, rejected or superseded",
            );
        }
        if n == "0000" {
            if path != TEMPLATE || status != "draft" {
                report.error(&path, "0000 is reserved for the draft template");
            }
            continue;
        }
        if matches!(status, "proposed" | "accepted") {
            for section in SECTIONS {
                if !text.lines().any(|l| l == format!("## {section}")) {
                    report.error(&path, format!("missing `## {section}`"));
                }
            }
            let issue = field(&text, "Issue").unwrap_or_default();
            if !issue.starts_with("issues/")
                || !issue.ends_with(".md")
                || !root.join(issue).is_file()
            {
                report.error(
                    &path,
                    "Issue must name an existing issues/<name>.md decision",
                );
            } else {
                let issue_text = fs::read_to_string(root.join(issue)).unwrap_or_default();
                if field(&issue_text, "Kind") != Some("decision") {
                    report.error(&path, "Issue must be a decision issue");
                }
            }
        }
        if status == "superseded" {
            replacements.push((
                path.clone(),
                n.to_string(),
                field(&text, "Superseded by")
                    .unwrap_or_default()
                    .to_string(),
            ));
        }
        if let Some(previous) = field(&text, "Supersedes").filter(|s| *s != "none") {
            replacements.push((path.clone(), n.to_string(), previous.to_string()));
        }
        out.push(Rfc {
            path: path.clone(),
            number: n.to_string(),
            title: title.to_string(),
            status: status.to_string(),
            rules: rows(&path, &text, report),
            renames: id_rows(&path, &text, "Renamed rules", report)
                .into_iter()
                .filter_map(|ids| match ids.as_slice() {
                    [old, new] if old != new => Some((old.clone(), new.clone())),
                    _ => {
                        report.error(&path, "a `Renamed rules` row is the old ID and the new one");
                        None
                    }
                })
                .collect(),
            reworded: id_rows(&path, &text, "Reworded rules", report)
                .into_iter()
                .flatten()
                .collect(),
        });
    }
    for (path, own, target) in replacements {
        let valid = target
            .strip_prefix("RFC ")
            .is_some_and(|n| n != own && n != "0000" && numbers.contains(n));
        if !valid {
            report.error(&path, format!("`{target}` must name another existing RFC"));
        }
    }
    out
}

pub fn authority(rfcs: &[Rfc], rule: &str) -> String {
    match rfcs
        .iter()
        .rev()
        .find(|r| (live(r) || historical(r)) && r.rules.contains_key(rule))
    {
        Some(r) => format!("RFC {} ({}) — {}", r.number, r.status, r.path),
        None => "legacy specification; existing decision issues still apply".into(),
    }
}

fn legacy_ids(root: &Path, report: &mut Report) -> BTreeSet<String> {
    let baseline = fs::read_to_string(root.join(BASELINE));
    if baseline.is_err() {
        report.error(BASELINE, "missing frozen legacy rule inventory");
    }
    let baseline = baseline.unwrap_or_default();
    let mut legacy = BTreeSet::new();
    for id in baseline
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
    {
        if !repo::valid_rule_id(id) || !legacy.insert(id.to_owned()) {
            report.error(BASELINE, format!("invalid or duplicate rule `{id}`"));
        }
    }
    legacy
}

/// A later proposal does not erase the previous authority. Rewording or
/// renaming a rule does not by itself settle an open legacy decision.
fn provenance(id: &str, legacy: &BTreeSet<String>, rfcs: &[Rfc]) -> serde_json::Value {
    let names = origins(id, rfcs);
    let mut rows = BTreeMap::new();
    for r in rfcs.iter().filter(|r| live(r) || historical(r)) {
        if names.iter().any(|name| r.rules.contains_key(*name)) {
            rows.insert(&r.number, &r.status);
        }
    }
    serde_json::json!({
        "names": names,
        "legacy": names.iter().any(|name| legacy.contains(*name)),
        "rfcs": rows,
    })
}

pub fn list_rules(root: &Path) -> bool {
    let mut report = Report::default();
    let rfcs = read(root, &mut report);
    let legacy = legacy_ids(root, &mut report);
    let mut rules = BTreeMap::new();
    for rule in repo::rules(root) {
        let origins = provenance(&rule.id, &legacy, &rfcs);
        if rules.insert(rule.id.clone(), origins).is_some() {
            report.error(&rule.file, format!("duplicate rule {}", rule.id));
        }
    }
    for e in &report.errors {
        eprintln!("error: {e}");
    }
    if report.errors.is_empty() {
        println!("{}", serde_json::json!(rules));
    }
    report.errors.is_empty()
}

pub fn list(root: &Path) -> bool {
    let mut report = Report::default();
    for r in read(root, &mut report) {
        println!("{}  {:10}  {}  ({})", r.number, r.status, r.title, r.path);
    }
    for e in &report.errors {
        eprintln!("error: {e}");
    }
    report.errors.is_empty()
}

#[derive(Debug)]
struct Example {
    path: String,
    spec: Vec<String>,
    rfc: Option<String>,
    outcome: Option<repo::Outcome>,
}

/// Cases describe a virtual multi-package tree. No files are materialized,
/// dependencies resolved, or acceptance verdicts run by this checker.
fn packages(root: &Path, report: &mut Report) -> Vec<Example> {
    let mut out = Vec::new();
    let mut unparsed_count = 0;
    for path in repo::files(&root.join("litmus-packages"), "json") {
        let path = repo::rel(root, &path);
        let text = fs::read_to_string(root.join(&path)).unwrap_or_default();
        let value = match serde_json::from_str::<serde_json::Value>(&text) {
            Ok(v) => v,
            Err(e) => {
                report.error(&path, format!("invalid package case: {e}"));
                continue;
            }
        };
        let Some(object) = value.as_object() else {
            report.error(&path, "a package case is a JSON object");
            continue;
        };
        for key in object.keys() {
            if ![
                "question", "spec", "rfc", "issue", "entry", "files", "error", "unparsed",
            ]
            .contains(&key.as_str())
            {
                report.error(&path, format!("unknown package-case field `{key}`"));
            }
        }
        let parts: Vec<_> = path.split('/').collect();
        let name = parts.last().copied().unwrap_or_default();
        let stem = name.strip_suffix(".json").unwrap_or_default();
        let (slug, verdict) = stem.rsplit_once('.').unwrap_or(("", ""));
        let outcome = match verdict {
            "accept" => Some(repo::Outcome::Accept),
            "reject" => Some(repo::Outcome::Reject),
            "open" => Some(repo::Outcome::Open),
            _ => None,
        };
        if parts.len() != 3
            || !crate::valid_name(parts[1])
            || !crate::valid_name(slug)
            || outcome.is_none()
        {
            report.error(
                &path,
                "expected litmus-packages/<topic>/<name>.<accept|reject|open>.json",
            );
        }
        let string = |key: &str| {
            value
                .get(key)
                .and_then(|v| v.as_str())
                .filter(|s| !s.trim().is_empty())
        };
        for key in ["question", "rfc", "entry"] {
            if string(key).is_none() {
                report.error(&path, format!("missing nonempty `{key}`"));
            }
        }
        let spec = value.get("spec").and_then(|v| v.as_array());
        if spec.is_none_or(|a| a.is_empty() || a.iter().any(|v| !v.is_string())) {
            report.error(&path, "spec is a nonempty array of rule IDs");
        }
        let Some(files) = value
            .get("files")
            .and_then(|v| v.as_object())
            .filter(|o| !o.is_empty())
        else {
            report.error(
                &path,
                "files must be a nonempty map of relative paths to text",
            );
            continue;
        };
        let explicit_modules = files.keys().any(|file| file.ends_with("/Proverb.toml"));
        let unparsed = value.get("unparsed").and_then(|v| v.as_object());
        if value.get("unparsed").is_some() && unparsed.is_none_or(|o| o.is_empty()) {
            report.error(&path, "unparsed must map source paths to nonempty reasons");
        }
        for (file, reason) in unparsed.into_iter().flatten() {
            if !files.contains_key(file)
                || !file.ends_with(".prvb")
                || reason.as_str().is_none_or(|s| s.trim().is_empty())
            {
                report.error(
                    &path,
                    "unparsed names a source file in files and explains its pending syntax",
                );
            }
        }
        // A rejection may be the parser's: `"stage": "syntax"` in its error.
        // Then the file the error names must fail to parse, with that error.
        let error = value.get("error");
        let stage = error.and_then(|e| e.get("stage"));
        let syntax = stage.and_then(|v| v.as_str()) == Some("syntax");
        if stage.is_some() && !syntax {
            report.error(&path, "error.stage, when given, is \"syntax\"");
        }
        let syntax_file = (syntax && outcome == Some(repo::Outcome::Reject))
            .then(|| error.and_then(|e| e.get("path")).and_then(|v| v.as_str()))
            .flatten();
        let expected = error
            .and_then(|e| e.get("contains"))
            .and_then(|v| v.as_str())
            .unwrap_or_default();
        for (file, contents) in files {
            if !safe_path(file) || file.split('/').count() < 2 || !contents.is_string() {
                report.error(&path, format!("invalid virtual file `{file}`"));
                continue;
            }
            if file.ends_with(".prvb") {
                let text = contents.as_str().unwrap();
                let expectation = if syntax_file == Some(file.as_str()) {
                    SyntaxExpectation::Rejects(expected)
                } else if unparsed.is_some_and(|o| o.contains_key(file)) {
                    unparsed_count += 1;
                    SyntaxExpectation::Pending
                } else {
                    SyntaxExpectation::Parses
                };
                if let Err(message) = observe_syntax(text, explicit_modules, expectation) {
                    report.error(&path, format!("{file}: {message}"));
                }
            }
        }
        let entry = string("entry").unwrap_or_default();
        if !safe_path(entry)
            || !files
                .keys()
                .any(|p| p.starts_with(&format!("{entry}/")) && p.ends_with(".prvb"))
        {
            report.error(
                &path,
                "entry names a package directory with Proverb source in files",
            );
        }
        if outcome == Some(repo::Outcome::Reject) {
            let file = error
                .and_then(|e| e.get("path"))
                .and_then(|v| v.as_str())
                .unwrap_or_default();
            let message = error
                .and_then(|e| e.get("contains"))
                .and_then(|v| v.as_str())
                .unwrap_or_default();
            if !files.contains_key(file) || message.trim().is_empty() {
                report.error(
                    &path,
                    "a rejected case needs error.path in files and nonempty error.contains",
                );
            }
        } else if value.get("error").is_some() {
            report.error(&path, "only a rejected case has error");
        }
        if outcome == Some(repo::Outcome::Open) {
            let issue = string("issue").unwrap_or_default();
            if !crate::valid_name(issue) || !root.join(format!("issues/{issue}.md")).is_file() {
                report.error(&path, "an open case names an existing decision issue");
            }
        }
        out.push(Example {
            path,
            spec: spec
                .into_iter()
                .flatten()
                .filter_map(|v| v.as_str().map(str::to_string))
                .collect(),
            rfc: string("rfc").map(str::to_string),
            outcome,
        });
    }
    if unparsed_count > 0 {
        report.warn(format!("{unparsed_count} RFC fixture sources have pending syntax; neither parsing nor semantic verdicts validated"));
    }
    out
}

pub fn package_note(root: &Path, path: &str) -> &'static str {
    let value = fs::read_to_string(root.join(path))
        .ok()
        .and_then(|s| serde_json::from_str::<serde_json::Value>(&s).ok());
    if value.as_ref().and_then(|v| v.get("unparsed")).is_some() {
        "paper RFC case; pending syntax, verdict not executed"
    } else if value
        .as_ref()
        .and_then(|v| v["files"].as_object())
        .is_some_and(|files| files.keys().any(|file| file.ends_with("/Proverb.toml")))
    {
        "manifest package case; this command checks syntax only"
    } else {
        "paper package case; verdict not executed"
    }
}

pub fn check(root: &Path, rules: &[repo::Rule], examples: &[repo::Example], report: &mut Report) {
    check_with_acceptance(root, rules, examples, report, &BTreeSet::new());
}

pub fn all_examples(root: &Path) -> Vec<repo::Example> {
    let mut out = repo::examples(root);
    for e in packages(root, &mut Report::default()) {
        let text = fs::read_to_string(root.join(&e.path)).unwrap_or_default();
        let value: serde_json::Value = serde_json::from_str(&text).unwrap_or_default();
        let mut example = repo::parse_example(&e.path, "");
        example.spec = e.spec;
        example.rfc = e.rfc;
        example.outcome = e.outcome;
        example.question = value["question"].as_str().map(str::to_string);
        // Package errors identify virtual files, not a line in this JSON wrapper.
        if let Some(message) = value["error"]["contains"].as_str() {
            example.errors.push(repo::ErrorNote {
                line: 0,
                code: None,
                text: message.to_string(),
            });
        }
        out.push(example);
    }
    out
}

fn check_with_acceptance(
    root: &Path,
    rules: &[repo::Rule],
    examples: &[repo::Example],
    report: &mut Report,
    newly_accepted: &BTreeSet<String>,
) {
    let rfcs = read(root, report);
    let mut all: Vec<_> = examples
        .iter()
        .map(|e| Example {
            path: e.path.clone(),
            spec: e.spec.clone(),
            rfc: e.rfc.clone(),
            outcome: e.outcome.clone(),
        })
        .collect();
    all.extend(packages(root, report));
    let legacy = legacy_ids(root, report);
    let ids: BTreeSet<_> = rules.iter().map(|r| r.id.as_str()).collect();
    for r in rfcs.iter().filter(|r| live(r)) {
        for (old, new) in &r.renames {
            if ids.contains(old.as_str()) {
                report.error(
                    &r.path,
                    format!("renamed rule `{old}` is still in the specification"),
                );
            }
            if !ids.contains(new.as_str()) {
                report.error(&r.path, format!("Renamed rules names missing rule `{new}`"));
            }
        }
        for id in &r.reworded {
            if !ids.contains(id.as_str()) {
                report.error(&r.path, format!("Reworded rules names missing rule `{id}`"));
            }
        }
    }
    for rule in rules {
        if !origins(&rule.id, &rfcs)
            .iter()
            .any(|id| legacy.contains(*id))
            && !rfcs
                .iter()
                .any(|r| (live(r) || historical(r)) && r.rules.contains_key(&rule.id))
        {
            report.error(
                &rule.file,
                format!("rule `{}` has no live RFC Rules row", rule.id),
            );
        }
    }
    for e in &all {
        for id in &e.spec {
            if !ids.contains(id.as_str()) {
                report.error(&e.path, format!("unknown rule `{id}`"));
            }
        }
        if let Some(n) = &e.rfc {
            match rfcs.iter().find(|r| &r.number == n) {
                Some(r) if live(r) || historical(r) => {
                    if !r.rules.values().any(|paths| paths.contains(&e.path)) {
                        report.error(&e.path, format!("RFC {n} does not list this example"));
                    }
                }
                _ => report.error(&e.path, format!("RFC {n} does not exist or is inactive")),
            }
        }
    }
    for r in rfcs.iter().filter(|r| live(r)) {
        for (id, paths) in &r.rules {
            // Accepted records are immutable history: later RFCs can retire their rules/examples.
            if r.status == "accepted" && !newly_accepted.contains(&r.path) {
                continue;
            }
            if !ids.contains(id.as_str()) {
                report.error(&r.path, format!("Rules names missing rule `{id}`"));
            }
            if paths.is_empty() {
                report.error(&r.path, format!("`{id}` has no examples in Rules"));
            }
            let mut accept = false;
            let mut reject = false;
            for path in paths {
                match all.iter().find(|e| &e.path == path) {
                    Some(e) => {
                        if !e.spec.contains(id) {
                            report.error(&r.path, format!("{path} does not cite `{id}`"));
                        }
                        if e.rfc.is_none() && !legacy.contains(id.as_str()) {
                            report.error(
                                &r.path,
                                format!("{path} must identify its introducing RFC"),
                            );
                        }
                        accept |= e.outcome == Some(repo::Outcome::Accept);
                        reject |= e.outcome == Some(repo::Outcome::Reject);
                    }
                    None => report.error(&r.path, format!("missing litmus example `{path}`")),
                }
            }
            if !accept || !reject {
                report.warn(format!(
                    "{}: `{id}` needs examples on both sides, or a rationale in the RFC",
                    r.path
                ));
            }
        }
    }
}

/// Full rule regions catch changes in the examples/formulas following a paragraph too.
fn regions(text: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut current: Option<String> = None;
    let mut fence = false;
    for line in text.lines() {
        if line.starts_with("```") {
            fence = !fence;
        }
        if !fence && let Some(id) = line.strip_prefix("r[").and_then(|s| s.strip_suffix(']')) {
            current = Some(id.to_string());
            out.insert(id.to_string(), String::new());
        } else if let Some(id) = &current {
            out.get_mut(id).unwrap().push_str(line);
            out.get_mut(id).unwrap().push('\n');
        }
    }
    for text in out.values_mut() {
        *text = text.trim().to_string();
    }
    out
}

fn immutable_body(text: &str) -> String {
    text.lines()
        .filter(|l| !l.starts_with("- **Status:** ") && !l.starts_with("- **Superseded by:** "))
        .collect::<Vec<_>>()
        .join("\n")
}

pub fn pr_check(
    root: &Path,
    changed: &[(char, String)],
    old: &impl Fn(&str) -> Option<String>,
    errors: &mut Vec<String>,
    expectations: &mut Vec<String>,
) {
    if let Some(baseline) = old(BASELINE)
        && fs::read_to_string(root.join(BASELINE)).ok().as_deref() != Some(baseline.as_str())
    {
        errors.push(format!(
            "{BASELINE}: the legacy inventory is frozen; new rules require an RFC"
        ));
    }
    let rfcs = read(root, &mut Report::default());
    let newly_accepted = rfcs
        .iter()
        .filter(|r| {
            r.status == "accepted"
                && changed.iter().any(|(_, p)| p == &r.path)
                && old(&r.path).as_deref().and_then(|t| field(t, "Status")) != Some("accepted")
        })
        .map(|r| r.path.clone())
        .collect();
    let mut acceptance = Report::default();
    check_with_acceptance(
        root,
        &repo::rules(root),
        &repo::examples(root),
        &mut acceptance,
        &newly_accepted,
    );
    errors.extend(acceptance.errors);
    let claims: BTreeSet<_> = rfcs
        .iter()
        .filter(|r| {
            (matches!(r.status.as_str(), "draft" | "proposed") || newly_accepted.contains(&r.path))
                && changed.iter().any(|(_, p)| p == &r.path)
        })
        .flat_map(|r| {
            r.rules
                .keys()
                .chain(r.renames.iter().map(|(_, new)| new))
                .chain(&r.reworded)
                .cloned()
        })
        .collect();
    for (_, path) in changed {
        let before = old(path);
        let after = fs::read_to_string(root.join(path)).unwrap_or_default();
        if path.starts_with("spec/") && path.ends_with(".md") {
            let previous = regions(before.as_deref().unwrap_or_default());
            for (id, body) in regions(&after) {
                if previous.get(&id) != Some(&body) && !claims.contains(&id) {
                    errors.push(format!("{path}: added/changed rule `{id}` must be listed by an RFC changed in this PR"));
                }
            }
        }
        if path.starts_with("design/rfcs/")
            && let Some(before) = before.as_deref()
            && matches!(
                field(before, "Status"),
                Some("accepted" | "rejected" | "superseded")
            )
        {
            let was = field(before, "Status");
            let now = field(&after, "Status");
            if immutable_body(before) != immutable_body(&after)
                || !(was == now || was == Some("accepted") && now == Some("superseded"))
                || (was != Some("accepted") || now != Some("superseded"))
                    && field(before, "Superseded by") != field(&after, "Superseded by")
            {
                errors.push(format!(
                    "{path}: a decided RFC is immutable; write a new RFC"
                ));
            }
        }
        if path.starts_with("litmus-packages/")
            && path.ends_with(".json")
            && (path.ends_with(".accept.json") || path.ends_with(".reject.json"))
            && let Some(before) = before
        {
            let meaning = |s: &str| {
                serde_json::from_str::<serde_json::Value>(s)
                    .ok()
                    .map(|mut v| {
                        if let Some(o) = v.as_object_mut() {
                            for k in ["question", "spec", "rfc", "issue"] {
                                o.remove(k);
                            }
                        }
                        v
                    })
            };
            if meaning(&before) != meaning(&after) {
                expectations.push(format!("{path}: a package example's files, entry, syntax validation or expected error changed or was removed"));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicUsize, Ordering};
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    struct Fixture(PathBuf);
    impl Fixture {
        fn new() -> Self {
            let root = std::env::temp_dir().join(format!(
                "proverb-rfc-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir_all(&root).unwrap();
            Self(root)
        }
        fn put(&self, p: &str, text: &str) {
            let p = self.0.join(p);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, text).unwrap();
        }
        fn check(&self) -> Report {
            let mut r = Report::default();
            check(
                &self.0,
                &repo::rules(&self.0),
                &repo::examples(&self.0),
                &mut r,
            );
            r
        }
    }
    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    fn draft() -> &'static str {
        "# RFC 0001: Test\n\n- **Status:** draft\n\n## Rules\n\n| Rule | Examples |\n|---|---|\n| `a.b` | `litmus/a/yes.accept.prvb`, `litmus/a/no.reject.prvb` |\n"
    }
    fn complete() -> Fixture {
        let f = Fixture::new();
        f.put(BASELINE, "# frozen\n");
        f.put("spec/a.md", "r[a.b]\nA rule.\n");
        f.put("design/rfcs/0001-test.md", draft());
        f.put("litmus/a/yes.accept.prvb", "//~ spec: a.b\n//~ rfc: 0001\n");
        f.put("litmus/a/no.reject.prvb", "//~ spec: a.b\n//~ rfc: 0001\n");
        f
    }
    #[test]
    fn provenance_keeps_pending_changes_separate_and_inherits_renames() {
        let f = complete();
        let mut report = Report::default();
        let mut records = read(&f.0, &mut report);
        assert!(report.errors.is_empty());
        let legacy = BTreeSet::from(["old.id".to_owned()]);
        let r = &mut records[0];
        r.renames = vec![
            ("mid.id".into(), "a.b".into()),
            ("old.id".into(), "mid.id".into()),
        ];
        let mut previous = read(&f.0, &mut report).remove(0);
        previous.status = "accepted".into();
        previous.number = "0002".into();
        previous.rules = BTreeMap::from([("old.id".into(), vec![])]);
        records.push(previous);
        assert_eq!(
            provenance("a.b", &legacy, &records),
            serde_json::json!({
                "legacy": true, "names": ["a.b", "mid.id", "old.id"],
                "rfcs": {"0001": "draft", "0002": "accepted"}
            })
        );
        records[0].status = "rejected".into();
        assert_eq!(
            provenance("a.b", &legacy, &records),
            serde_json::json!({
                "legacy": false, "names": ["a.b"], "rfcs": {}
            })
        );
    }
    #[test]
    fn validates_provenance_and_both_directions_of_example_links() {
        let f = complete();
        assert!(f.check().errors.is_empty());
        f.put("litmus/a/no.reject.prvb", "//~ spec: a.c\n//~ rfc: 0002\n");
        let r = f.check();
        assert!(r.errors.iter().any(|e| e.contains("unknown rule `a.c`")));
        assert!(
            r.errors
                .iter()
                .any(|e| e.contains("RFC 0002 does not exist"))
        );
        assert!(r.errors.iter().any(|e| e.contains("does not cite `a.b`")));
        f.put("spec/a.md", "r[a.b]\nA rule.\n\nr[a.c]\nUnowned.\n");
        assert!(
            f.check()
                .errors
                .iter()
                .any(|e| e.contains("has no live RFC"))
        );
    }
    #[test]
    fn old_rules_are_grandfathered_and_rejected_rfcs_cannot_authorize_new_rules() {
        let f = complete();
        f.put(
            "design/rfcs/0001-test.md",
            &draft().replace("draft", "rejected"),
        );
        assert!(
            f.check()
                .errors
                .iter()
                .any(|e| e.contains("has no live RFC"))
        );
        f.put(BASELINE, "a.b\n");
        assert!(
            !f.check()
                .errors
                .iter()
                .any(|e| e.contains("has no live RFC"))
        );
    }
    fn case(source: &str, error: &str) -> String {
        format!(
            r#"{{"question":"q","spec":["a.b"],"rfc":"0001","entry":"app","files":{{"app/main.prvb":{}}},"error":{error}}}"#,
            serde_json::Value::String(source.to_string())
        )
    }
    const CHAINED: &str = "fn f(a: u32, b: u32, c: u32) -> bool { a < b > c }\n";
    const FINE: &str = "fn f() {}\n";

    #[test]
    fn a_syntax_rejection_must_fail_to_parse_with_its_error() {
        let at = "litmus-packages/a/no.reject.json";
        let about = |r: &Report| {
            r.errors
                .iter()
                .filter(|e| e.contains("app/main.prvb"))
                .count()
        };

        let f = complete();
        f.put(
            at,
            &case(
                CHAINED,
                r#"{"path":"app/main.prvb","contains":"one chain","stage":"syntax"}"#,
            ),
        );
        assert_eq!(about(&f.check()), 0, "{:?}", f.check().errors);

        f.put(
            at,
            &case(
                CHAINED,
                r#"{"path":"app/main.prvb","contains":"no such message","stage":"syntax"}"#,
            ),
        );
        assert!(
            f.check()
                .errors
                .iter()
                .any(|e| e.contains("not one containing"))
        );

        f.put(
            at,
            &case(
                FINE,
                r#"{"path":"app/main.prvb","contains":"one chain","stage":"syntax"}"#,
            ),
        );
        assert!(
            f.check()
                .errors
                .iter()
                .any(|e| e.contains("expects a syntax error"))
        );

        // Without the mark, a source that does not parse is still an error.
        f.put(
            at,
            &case(
                CHAINED,
                r#"{"path":"app/main.prvb","contains":"one chain"}"#,
            ),
        );
        assert!(
            f.check()
                .errors
                .iter()
                .any(|e| e.contains("does not parse"))
        );

        f.put(
            at,
            &case(
                FINE,
                r#"{"path":"app/main.prvb","contains":"x","stage":"types"}"#,
            ),
        );
        assert!(f.check().errors.iter().any(|e| e.contains("error.stage")));
    }

    #[test]
    fn checks_number_status_sections_and_supersession() {
        let f = complete();
        f.put(
            "design/rfcs/0001-other.md",
            "# RFC 0002: Wrong\n- **Status:** maybe\n",
        );
        f.put(
            "design/rfcs/0002-old.md",
            "# RFC 0002: Old\n- **Status:** superseded\n- **Superseded by:** RFC 0002\n",
        );
        let r = f.check();
        for expected in [
            "duplicate RFC",
            "title must",
            "Status must",
            "another existing RFC",
        ] {
            assert!(
                r.errors.iter().any(|e| e.contains(expected)),
                "{expected}: {:?}",
                r.errors
            );
        }
        f.put(
            "design/rfcs/0001-test.md",
            &draft().replace("draft", "proposed"),
        );
        assert!(
            f.check()
                .errors
                .iter()
                .any(|e| e.contains("missing `## Design`"))
        );
    }
    #[test]
    fn new_rule_and_changed_old_rule_require_this_prs_rfc() {
        let f = complete();
        let old = |_: &str| Some("r[a.b]\nOld.\n".into());
        let mut errors = vec![];
        let mut exp = vec![];
        pr_check(
            &f.0,
            &[('M', "spec/a.md".into())],
            &|p| if p == BASELINE { None } else { old(p) },
            &mut errors,
            &mut exp,
        );
        assert!(errors.iter().any(|e| e.contains("added/changed rule")));
        errors.clear();
        pr_check(
            &f.0,
            &[
                ('M', "spec/a.md".into()),
                ('A', "design/rfcs/0001-test.md".into()),
            ],
            &|_| None,
            &mut errors,
            &mut exp,
        );
        assert!(errors.is_empty());
    }
    #[test]
    fn an_rfc_renames_and_rewords_grandfathered_rules() {
        let f = complete();
        f.put(BASELINE, "a.old\na.same\n");
        f.put(
            "spec/a.md",
            "r[a.b]\nA rule.\n\nr[a.new]\nRenamed.\n\nr[a.same]\nNew words.\n",
        );
        // Without the RFC's tables the renamed rule has no authority.
        assert!(
            f.check()
                .errors
                .iter()
                .any(|e| e.contains("`a.new` has no live RFC"))
        );
        let renaming = format!(
            "{}\n## Renamed rules\n\n| Before | After |\n|---|---|\n| `a.old` | `a.new` |\n\n## Reworded rules\n\n| Rule |\n|---|\n| `a.same` |\n",
            draft()
        );
        f.put("design/rfcs/0001-test.md", &renaming);
        assert!(f.check().errors.is_empty(), "{:?}", f.check().errors);
        let old = "r[a.b]\nA rule.\n\nr[a.old]\nRenamed.\n\nr[a.same]\nOld words.\n";
        let run = |changed: &[(char, String)]| {
            let (mut errors, mut exp) = (vec![], vec![]);
            pr_check(
                &f.0,
                changed,
                &|p| (p == "spec/a.md").then(|| old.to_string()),
                &mut errors,
                &mut exp,
            );
            errors
        };
        assert!(
            run(&[
                ('M', "spec/a.md".into()),
                ('A', "design/rfcs/0001-test.md".into())
            ])
            .is_empty()
        );
        // The tables authorize only a pull request that changes the RFC.
        let unclaimed = run(&[('M', "spec/a.md".into())]);
        assert!(unclaimed.iter().any(|e| e.contains("`a.new`")));
        assert!(unclaimed.iter().any(|e| e.contains("`a.same`")));
        // The old identifier may not remain beside the new one.
        f.put(
            "spec/a.md",
            "r[a.b]\nA rule.\n\nr[a.new]\nRenamed.\n\nr[a.old]\nKept.\n\nr[a.same]\nNew words.\n",
        );
        assert!(
            f.check()
                .errors
                .iter()
                .any(|e| e.contains("`a.old` is still in the specification"))
        );
        f.put(
            "design/rfcs/0001-test.md",
            &renaming.replace("| `a.same` |", "| `a.gone` |"),
        );
        assert!(
            f.check()
                .errors
                .iter()
                .any(|e| e.contains("missing rule `a.gone`"))
        );
    }
    #[test]
    fn frozen_baseline_and_accepted_records_cannot_be_rewritten() {
        let f = complete();
        let old_rfc = draft().replace("draft", "accepted");
        let old = |p: &str| match p {
            BASELINE => Some("a.b\n".into()),
            "design/rfcs/0001-test.md" => Some(old_rfc.clone()),
            _ => None,
        };
        let mut errors = vec![];
        pr_check(
            &f.0,
            &[('M', "design/rfcs/0001-test.md".into())],
            &old,
            &mut errors,
            &mut vec![],
        );
        assert!(errors.iter().any(|e| e.contains("inventory is frozen")));
        assert!(
            errors
                .iter()
                .any(|e| e.contains("decided RFC is immutable"))
        );
    }
    #[test]
    fn regions_ignore_fenced_markers_but_include_following_code() {
        let rules = regions("r[a.b]\nA.\n\n```\nr[not.a-rule]\n```\n\nr[a.c]\nC.\n");
        assert_eq!(rules.len(), 2);
        assert!(rules["a.b"].contains("not.a-rule"));
    }
    #[test]
    fn package_case_validation_rejects_unsafe_paths_and_missing_error_locations() {
        let f = Fixture::new();
        let mut case = serde_json::json!({"question":"Can it?", "spec":["a.b"], "rfc":"0001", "entry":"app", "files":{"app/main.prvb":"fn f() {}"}, "error":{"path":"app/main.prvb", "contains":"private dependency"}});
        let path = "litmus-packages/a/no.reject.json";
        f.put(path, &case.to_string());
        let mut r = Report::default();
        assert_eq!(packages(&f.0, &mut r).len(), 1);
        assert!(r.errors.is_empty(), "{:?}", r.errors);
        case["files"]["../escape"] = "x".into();
        case["error"]["path"] = "missing".into();
        f.put(path, &case.to_string());
        let mut r = Report::default();
        packages(&f.0, &mut r);
        assert!(r.errors.iter().any(|e| e.contains("invalid virtual file")));
        assert!(r.errors.iter().any(|e| e.contains("error.path")));
    }
    #[test]
    fn pending_syntax_is_explicit_reported_and_removed_once_parseable() {
        let f = Fixture::new();
        let path = "litmus-packages/a/yes.accept.json";
        let mut case = serde_json::json!({"question":"Can it?", "spec":["a.b"], "rfc":"0001", "entry":"app", "files":{"app/main.prvb":"fn f() { do { let x = 1u32; x } while true; }"}});
        f.put(path, &case.to_string());
        let mut r = Report::default();
        packages(&f.0, &mut r);
        assert!(r.errors.iter().any(|e| e.contains("does not parse")));
        case["unparsed"] = serde_json::json!({"app/main.prvb":"do-while grammar pending"});
        f.put(path, &case.to_string());
        let mut r = Report::default();
        packages(&f.0, &mut r);
        assert!(r.errors.is_empty(), "{:?}", r.errors);
        assert!(
            r.warnings
                .iter()
                .any(|w| w.contains("1 RFC fixture sources"))
        );
        assert!(package_note(&f.0, path).contains("pending syntax"));
        case["files"]["app/main.prvb"] = "fn f() {}".into();
        f.put(path, &case.to_string());
        let mut r = Report::default();
        packages(&f.0, &mut r);
        assert!(r.errors.iter().any(|e| e.contains("now parses")));
        case["unparsed"] = serde_json::json!({"missing.prvb":"", "app/main.prvb":false});
        f.put(path, &case.to_string());
        let mut r = Report::default();
        packages(&f.0, &mut r);
        assert!(
            r.errors
                .iter()
                .any(|e| e.contains("explains its pending syntax"))
        );
    }
    #[test]
    fn package_expectations_are_guarded_but_question_edits_are_not() {
        let f = Fixture::new();
        let path = "litmus-packages/a/no.reject.json";
        let old = "{\"question\":\"Before\",\"files\":{\"app/a.prvb\":\"fn a() {}\"}}";
        f.put(path, &old.replace("Before", "After"));
        let mut exp = vec![];
        let at_base = |p: &str| (p == path).then(|| old.to_string());
        pr_check(&f.0, &[('M', path.into())], &at_base, &mut vec![], &mut exp);
        assert!(exp.is_empty());
        let mut syntax: serde_json::Value = serde_json::from_str(old).unwrap();
        syntax["unparsed"] = serde_json::json!({"app/a.prvb":"pending"});
        f.put(path, &syntax.to_string());
        pr_check(&f.0, &[('M', path.into())], &at_base, &mut vec![], &mut exp);
        assert_eq!(exp.len(), 1);
        exp.clear();
        f.put(path, &old.replace("fn a", "fn b"));
        pr_check(&f.0, &[('M', path.into())], &at_base, &mut vec![], &mut exp);
        assert_eq!(exp.len(), 1);
    }

    #[test]
    fn supersession_preserves_introduction_and_allows_reusing_examples() {
        let f = complete();
        f.put(
            "design/rfcs/0001-test.md",
            &draft().replace(
                "- **Status:** draft",
                "- **Status:** superseded\n- **Superseded by:** RFC 0002",
            ),
        );
        f.put(
            "design/rfcs/0002-revision.md",
            &draft().replace("RFC 0001: Test", "RFC 0002: Revision"),
        );
        let report = f.check();
        assert!(report.errors.is_empty(), "{:?}", report.errors);
        assert!(authority(&read(&f.0, &mut Report::default()), "a.b").contains("RFC 0002"));
    }

    #[test]
    fn acceptance_validates_references_even_though_history_may_keep_retired_examples() {
        let f = complete();
        let path = "design/rfcs/0001-test.md";
        let mut accepted = draft().replace(
            "- **Status:** draft",
            "- **Status:** accepted\n- **Issue:** issues/test.md",
        );
        for section in SECTIONS.iter().filter(|s| **s != "Rules") {
            accepted.push_str(&format!("\n## {section}\n\nText.\n"));
        }
        f.put(
            "issues/test.md",
            "# Decision\n- **Kind:** decision\n- **Status:** open\n",
        );
        f.put(path, &accepted);
        fs::remove_file(f.0.join("litmus/a/no.reject.prvb")).unwrap();
        assert!(f.check().errors.is_empty()); // a historical record can retain this reference
        let mut errors = vec![];
        pr_check(
            &f.0,
            &[('M', path.into())],
            &|p| (p == path).then(|| draft().into()),
            &mut errors,
            &mut vec![],
        );
        assert!(
            errors.iter().any(|e| e.contains("missing litmus example")),
            "{errors:?}"
        );
    }

    #[test]
    fn existing_supersession_target_is_frozen() {
        let f = complete();
        let path = "design/rfcs/0001-test.md";
        let before = draft().replace(
            "- **Status:** draft",
            "- **Status:** superseded\n- **Superseded by:** RFC 0002",
        );
        f.put(path, &before.replace("by:** RFC 0002", "by:** RFC 0003"));
        let mut errors = vec![];
        pr_check(
            &f.0,
            &[('M', path.into())],
            &|p| (p == path).then(|| before.clone()),
            &mut errors,
            &mut vec![],
        );
        assert!(
            errors
                .iter()
                .any(|e| e.contains("decided RFC is immutable"))
        );
    }

    #[test]
    fn package_cases_are_available_to_context_and_coverage() {
        let f = Fixture::new();
        f.put("litmus-packages/a/yes.accept.json", &serde_json::json!({"question":"Can it?", "spec":["a.b"], "rfc":"0001", "entry":"app", "files":{"app/main.prvb":"fn f() {}"}}).to_string());
        let examples = all_examples(&f.0);
        assert_eq!(examples.len(), 1);
        assert_eq!(examples[0].spec, ["a.b"]);
        assert_eq!(examples[0].outcome, Some(repo::Outcome::Accept));
    }

    #[test]
    fn editing_accepted_metadata_does_not_authorize_a_new_rule_revision() {
        let f = complete();
        let path = "design/rfcs/0001-test.md";
        let before = draft().replace("draft", "accepted");
        f.put(
            path,
            &before.replace("Status:** accepted", "Status:** accepted "),
        );
        let mut errors = vec![];
        pr_check(
            &f.0,
            &[('M', path.into()), ('M', "spec/a.md".into())],
            &|p| match p {
                "design/rfcs/0001-test.md" => Some(before.clone()),
                "spec/a.md" => Some("r[a.b]\nOld rule.\n".into()),
                _ => None,
            },
            &mut errors,
            &mut vec![],
        );
        assert!(
            errors
                .iter()
                .any(|e| e.contains("added/changed rule `a.b`")),
            "{errors:?}"
        );
    }
}
