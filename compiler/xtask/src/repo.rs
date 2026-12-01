//! What the repository contains: rules, litmus examples, issues.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

/// The repository root: the nearest ancestor that holds `AGENTS.md` and `spec/`.
pub fn root() -> PathBuf {
    let mut dir = std::env::current_dir().expect("current directory");
    loop {
        if dir.join("AGENTS.md").is_file() && dir.join("spec").is_dir() {
            return dir;
        }
        if !dir.pop() {
            panic!("not inside the Proverb repository");
        }
    }
}

pub fn files(dir: &Path, ext: &str) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let Ok(entries) = fs::read_dir(dir) else {
        return out;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            out.extend(files(&path, ext));
        } else if path.extension().is_some_and(|e| e == ext) {
            out.push(path);
        }
    }
    out.sort();
    out
}

pub fn rel(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .display()
        .to_string()
}

#[derive(Debug, Clone)]
pub struct Rule {
    pub id: String,
    pub file: String,
    pub line: usize,
    pub text: String,
}

pub fn valid_rule_id(id: &str) -> bool {
    let parts: Vec<&str> = id.split('.').collect();
    parts.len() >= 2
        && parts.iter().all(|p| {
            !p.is_empty()
                && !p.starts_with('-')
                && !p.ends_with('-')
                && p.chars()
                    .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-')
        })
}

/// Every `r[id]` marker under `spec/`, with the paragraph that follows it.
pub fn rules(root: &Path) -> Vec<Rule> {
    let mut out = Vec::new();
    for path in files(&root.join("spec"), "md") {
        let text = fs::read_to_string(&path).unwrap_or_default();
        let lines: Vec<&str> = text.lines().collect();
        let mut in_fence = false;
        for (i, line) in lines.iter().enumerate() {
            if line.starts_with("```") {
                in_fence = !in_fence;
            }
            if in_fence {
                continue;
            }
            if let Some(id) = line.strip_prefix("r[").and_then(|s| s.strip_suffix(']')) {
                // The rule's text is the block after the marker: a paragraph, or a
                // fenced block when the rule is written as an inference rule.
                let rest: Vec<&str> = lines[i + 1..]
                    .iter()
                    .skip_while(|l| l.trim().is_empty())
                    .copied()
                    .collect();
                let body: Vec<&str> = if rest.first().is_some_and(|l| l.starts_with("```")) {
                    let end = rest
                        .iter()
                        .skip(1)
                        .position(|l| l.starts_with("```"))
                        .map_or(rest.len(), |n| n + 2);
                    rest[..end].to_vec()
                } else {
                    rest.iter()
                        .take_while(|l| !l.trim().is_empty())
                        .copied()
                        .collect()
                };
                out.push(Rule {
                    id: id.to_string(),
                    file: rel(root, &path),
                    line: i + 1,
                    text: body.join("\n"),
                });
            }
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Accept,
    Reject,
    Open,
}

#[derive(Debug, Clone)]
pub struct ErrorNote {
    pub line: usize,
    pub code: Option<String>,
    pub text: String,
}

#[derive(Debug, Clone)]
pub struct Example {
    pub path: String,
    pub topic: String,
    pub name: String,
    pub outcome: Option<Outcome>,
    pub question: Option<String>,
    pub spec: Vec<String>,
    pub issue: Option<String>,
    pub rfc: Option<String>,
    pub errors: Vec<ErrorNote>,
    pub runs: Vec<String>,
    pub if_run: Vec<String>,
    /// the program with comments and blank space removed: what an expectation change compares
    pub code: String,
    pub problems: Vec<String>,
}

/// Parse one example from its path (relative to the root) and its text.
pub fn parse_example(path: &str, text: &str) -> Example {
    let p = Path::new(path);
    let topic = p
        .parent()
        .and_then(|d| d.file_name())
        .map(|s| s.to_string_lossy().to_string())
        .unwrap_or_default();
    let file = p
        .file_name()
        .map(|s| s.to_string_lossy().to_string())
        .unwrap_or_default();
    let mut parts = file.rsplitn(3, '.');
    let (_ext, outcome, name) = (parts.next(), parts.next(), parts.next());
    let mut ex = Example {
        path: path.to_string(),
        topic,
        name: name.unwrap_or_default().to_string(),
        outcome: match outcome {
            Some("accept") => Some(Outcome::Accept),
            Some("reject") => Some(Outcome::Reject),
            Some("open") => Some(Outcome::Open),
            _ => None,
        },
        question: None,
        spec: Vec::new(),
        issue: None,
        rfc: None,
        errors: Vec::new(),
        runs: Vec::new(),
        if_run: Vec::new(),
        code: String::new(),
        problems: Vec::new(),
    };
    for (i, line) in text.lines().enumerate() {
        let (code, comment) = match line.find("//") {
            Some(at) => (&line[..at], Some(&line[at..])),
            None => (line, None),
        };
        ex.code.extend(code.split_whitespace());
        let Some(note) = comment.and_then(|c| c.strip_prefix("//~")) else {
            continue;
        };
        let ups = note.chars().take_while(|c| *c == '^').count();
        let note = note[ups..].trim();
        let target = (i + 1).saturating_sub(ups);
        if let Some(q) = note.strip_prefix("question:") {
            ex.question = Some(q.trim().to_string());
        } else if let Some(s) = note.strip_prefix("spec:") {
            ex.spec.extend(
                s.split(',')
                    .map(|x| x.trim().to_string())
                    .filter(|x| !x.is_empty()),
            );
        } else if let Some(s) = note.strip_prefix("issue:") {
            ex.issue = Some(s.trim().to_string());
        } else if let Some(s) = note.strip_prefix("rfc:") {
            ex.rfc = Some(s.trim().to_string());
        } else if let Some(s) = note.strip_prefix("run:") {
            ex.runs.push(s.trim().to_string());
        } else if let Some(s) = note.strip_prefix("if-run:") {
            ex.if_run.push(s.trim().to_string());
        } else if let Some(s) = note.strip_prefix("error") {
            let (code, text) = if let Some(rest) = s.strip_prefix('[') {
                match rest.split_once("]:") {
                    Some((c, t)) => (Some(c.to_string()), t.trim().to_string()),
                    None => {
                        ex.problems
                            .push(format!("line {}: malformed error annotation", i + 1));
                        continue;
                    }
                }
            } else if let Some(t) = s.strip_prefix(':') {
                (None, t.trim().to_string())
            } else {
                ex.problems
                    .push(format!("line {}: malformed error annotation", i + 1));
                continue;
            };
            ex.errors.push(ErrorNote {
                line: target,
                code,
                text,
            });
        } else {
            ex.problems
                .push(format!("line {}: unknown annotation `//~ {}`", i + 1, note));
        }
    }
    ex
}

pub fn examples(root: &Path) -> Vec<Example> {
    files(&root.join("litmus"), "prvb")
        .iter()
        .map(|p| parse_example(&rel(root, p), &fs::read_to_string(p).unwrap_or_default()))
        .collect()
}

#[derive(Debug, Clone)]
pub struct Issue {
    pub name: String,
    pub title: String,
    pub fields: BTreeMap<String, String>,
    pub has_log: bool,
}

pub fn parse_issue(name: &str, text: &str) -> Issue {
    let mut fields = BTreeMap::new();
    let mut title = String::new();
    for line in text.lines() {
        if title.is_empty() {
            if let Some(t) = line.strip_prefix("# ") {
                title = t.to_string();
            }
            continue;
        }
        if line.starts_with("## ") {
            break;
        }
        if let Some(rest) = line.strip_prefix("- **")
            && let Some((key, value)) = rest.split_once(":**")
        {
            fields.insert(key.to_string(), value.trim().to_string());
        }
    }
    let last_section = text.lines().rfind(|l| l.starts_with("## ")).unwrap_or("");
    Issue {
        name: name.to_string(),
        title,
        fields,
        has_log: last_section == "## Log",
    }
}

pub fn issues(root: &Path) -> Vec<Issue> {
    files(&root.join("issues"), "md")
        .iter()
        .filter(|p| p.file_name().is_some_and(|n| n != "README.md"))
        .map(|p| {
            let name = p.file_stem().unwrap().to_string_lossy().to_string();
            parse_issue(&name, &fs::read_to_string(p).unwrap_or_default())
        })
        .collect()
}

/// The identifiers between backticks in a `Rules` line.
pub fn rules_named(field: &str) -> Vec<String> {
    field
        .split('`')
        .skip(1)
        .step_by(2)
        .map(|s| s.to_string())
        .collect()
}

/// `lean/RULES.tsv`: where the model stands on each rule.
pub fn model_status(root: &Path) -> BTreeMap<String, (String, String)> {
    let mut out = BTreeMap::new();
    let text = fs::read_to_string(root.join("lean/RULES.tsv")).unwrap_or_default();
    for line in text
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
    {
        let mut cols = line.split('\t');
        if let (Some(id), Some(status)) = (cols.next(), cols.next()) {
            out.insert(
                id.to_string(),
                (status.to_string(), cols.next().unwrap_or("").to_string()),
            );
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_example_is_read_from_its_name_and_annotations() {
        let text = "//~ question: Is it rejected?\n//~ spec: a.b, c.d\n\nfn f() {\n    g(x) //~ error[P0001]: moved\n    //~^^ error: second\n}\n//~ if-run: frees twice\n";
        let ex = parse_example("litmus/topic/some-name.reject.prvb", text);
        assert_eq!(ex.topic, "topic");
        assert_eq!(ex.name, "some-name");
        assert_eq!(ex.outcome, Some(Outcome::Reject));
        assert_eq!(ex.spec, vec!["a.b", "c.d"]);
        assert_eq!(ex.errors.len(), 2);
        assert_eq!(
            (ex.errors[0].line, ex.errors[0].code.as_deref()),
            (5, Some("P0001"))
        );
        assert_eq!((ex.errors[1].line, ex.errors[1].code.as_deref()), (4, None));
        assert_eq!(ex.if_run, vec!["frees twice"]);
        assert!(ex.problems.is_empty());
    }

    #[test]
    fn comments_and_spacing_are_not_part_of_the_program() {
        let a = parse_example("litmus/t/n.accept.prvb", "fn f() { g(x) } // why\n");
        let b = parse_example(
            "litmus/t/n.accept.prvb",
            "fn f() {\n    g(x)\n}\n// another remark\n",
        );
        let c = parse_example("litmus/t/n.accept.prvb", "fn f() { g(y) }\n");
        assert_eq!(a.code, b.code);
        assert_ne!(a.code, c.code);
    }

    #[test]
    fn an_unknown_annotation_and_a_bad_outcome_are_reported() {
        let ex = parse_example("litmus/t/n.maybe.prvb", "//~ quest: what\n");
        assert_eq!(ex.outcome, None);
        assert_eq!(ex.problems.len(), 1);
    }

    #[test]
    fn an_issue_header_is_read() {
        let text = "# Title here\n\n- **Kind:** decision\n- **Status:** open\n- **Rules:** `a.b`, `c.d-e`\n\n## Question\n\n- **Kind:** not a header\n\n## Log\n\n### 2026-01-01, x\n";
        let issue = parse_issue("some-issue", text);
        assert_eq!(issue.title, "Title here");
        assert_eq!(issue.fields["Kind"], "decision");
        assert_eq!(rules_named(&issue.fields["Rules"]), vec!["a.b", "c.d-e"]);
        assert!(issue.has_log);
        assert!(!parse_issue("x", "# T\n\n## Log\n\n## After\n").has_log);
    }

    #[test]
    fn rule_identifiers() {
        assert!(valid_rule_id("ops.using.token"));
        assert!(valid_rule_id("perm.rules.validate-two"));
        assert!(!valid_rule_id("ops"));
        assert!(!valid_rule_id("Ops.using"));
        assert!(!valid_rule_id("ops..using"));
    }
}
